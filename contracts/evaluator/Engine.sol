// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {AbiScanner} from "./AbiScanner.sol";
import {Call} from "./operators/Call.sol";
import {Slice} from "./operators/Slice.sol";
import {WithinAllowance} from "./operators/WithinAllowance.sol";
import {WithinRatio} from "./operators/WithinRatio.sol";
import {Location} from "./pointers/Location.sol";
import {Operand} from "./pointers/Operand.sol";
import {Rule} from "./pointers/Rule.sol";

import "./EvaluatorTypes.sol";

/**
 * @title Engine - Evaluates a `Condition` against calldata.
 *
 * @dev   Runs in two stages:
 *          1. `AbiScanner.scan` validates canonical ABI encoding and maps each
 *             shape's calldata location.
 *          2. Walks the rule tree recursively against those locations and the
 *             running allowance consumptions.
 *
 *        Assumes a well-formed `Condition` (`Integrity`, `Packer`).
 */
library Engine {
    /**
     * @notice Evaluates the rule tree against `data` under `ctx`.
     * @param  data    Calldata to inspect.
     * @param  rules   Pointer to the first entry in the packed rule table.
     * @param  ctx     Evaluation context prepared by `Unpacker`.
     * @return status  `Status.Ok` if the condition passes, otherwise the failure status.
     * @return next    Updated consumptions on pass, unchanged on failure.
     */
    function evaluate(
        bytes calldata data,
        Rule rules,
        Context memory ctx
    ) internal view returns (Status status, Consumption[] memory) {
        if (!AbiScanner.scan(data, ctx.shapes, ctx.captures.locations)) {
            return (Status.Malformed, ctx.consumptions);
        }

        status = _walk(rules, ctx);
        return (status, ctx.consumptions);
    }

    /**
     * @dev Walks the rule subtree rooted at `rule`.
     *      On failure, `ctx.consumptions` remains unchanged.
     */
    function _walk(
        Rule rule,
        Context memory ctx
    ) private view returns (Status) {
        Operator operator = rule.operator();

        if (operator == Operator.And || operator == Operator.Or) {
            return _logical(rule, operator == Operator.And, ctx);
        }

        if (operator == Operator.Some || operator == Operator.Every) {
            return _iterate(rule, operator == Operator.Every, ctx);
        }

        if (operator == Operator.Slice) {
            return _slice(rule, ctx);
        }

        if (operator == Operator.Call) {
            return _call(rule, ctx);
        }

        (Operand operands, uint256 operandCount) = rule.operands(ctx.operands);

        if (operator == Operator.WithinAllowance) {
            return WithinAllowance.evaluate(operands, operandCount, ctx);
        }

        if (operator == Operator.Bitmask) {
            return _bitmask(operands, ctx.captures);
        }

        if (operator == Operator.WithinRatio) {
            return WithinRatio.evaluate(operands, operandCount, ctx.captures);
        }

        return _compare(operator, operands, ctx.captures);
    }

    /**
     * @dev Evaluates `And` or `Or` over `rule`'s children.
     *
     *      `And` threads consumptions through its children, rolling them back
     *      on failure and reporting the first failing child. `Or` passes on
     *      the first passing child with its updates, or reports `OrViolation`.
     */
    function _logical(
        Rule rule,
        bool all,
        Context memory ctx
    ) private view returns (Status status) {
        (Rule child, uint256 count) = rule.children();
        Consumption[] memory consumptions = ctx.consumptions;

        for (uint256 i; i < count; ++i) {
            status = _walk(child, ctx);
            if (all && status != Status.Ok) {
                ctx.consumptions = consumptions;
                return status;
            }
            if (!all && status == Status.Ok) {
                return Status.Ok;
            }

            child = child.next();
        }
        return all ? Status.Ok : Status.OrViolation;
    }

    /**
     * @dev Evaluates `Some` or `Every` over the Arrays in `operands`.
     *
     *      With one Array, behaves like `Array.some` / `Array.every`.
     *      With more than one, behaves like `Zip.some` / `Zip.every`.
     *
     *      `Every` passes on empty Arrays, threads consumptions across
     *      elements, and rolls them back on the first failure. `Some` passes
     *      on the first match with its updates, or reports `SomeViolation`.
     */
    function _iterate(
        Rule rule,
        bool every,
        Context memory ctx
    ) private view returns (Status status) {
        Location locations = ctx.captures.locations;
        (Operand first, uint256 count) = rule.operands(ctx.operands);

        /*
         * Every Array must have a stored location and share the same length
         */
        (bool found, uint256 length) = locations
            .atIndex(first.indexOrOffset())
            .asLength();
        if (!found) return Status.Malformed;

        Operand o = first.next();
        for (uint256 i = 1; i < count; ++i) {
            uint256 elementCount;
            (found, elementCount) = locations
                .atIndex(o.indexOrOffset())
                .asLength();
            if (!found) return Status.Malformed;
            if (elementCount != length) return Status.ArrayLengthMismatch;
            o = o.next();
        }

        Rule child = rule.firstChild();
        Consumption[] memory consumptions = ctx.consumptions;
        for (uint256 index; index < length; ++index) {
            o = first;
            for (uint256 i; i < count; ++i) {
                uint256 arrayIndex = o.indexOrOffset();
                AbiScanner.scanArrayElement(
                    ctx.shapes.atIndex(arrayIndex),
                    locations.atIndex(arrayIndex),
                    index
                );
                o = o.next();
            }

            status = _walk(child, ctx);
            if (every && status != Status.Ok) {
                ctx.consumptions = consumptions;
                return status;
            }
            if (!every && status == Status.Ok) {
                return Status.Ok;
            }
        }
        return every ? Status.Ok : Status.SomeViolation;
    }

    /// @dev Staticcalls the target, evaluates the child with its return data
    ///      in scope, and reverts `returnData` afterwards.
    function _call(
        Rule rule,
        Context memory ctx
    ) private view returns (Status) {
        (Operand operands, uint256 operandCount) = rule.operands(ctx.operands);
        Captures memory captures = ctx.captures;
        (Status status, bytes32[] memory next) = Call.evaluate(
            operands,
            operandCount,
            captures
        );
        if (status != Status.Ok) return status;

        bytes32[] memory prev = captures.returnData;
        captures.returnData = next;
        status = _walk(rule.firstChild(), ctx);
        captures.returnData = prev;
        return status;
    }

    /**
     * @dev Evaluates the child against the slice, then restores the previous
     *      location whether the child passed or failed.
     */
    function _slice(
        Rule rule,
        Context memory ctx
    ) private view returns (Status) {
        (Operand operands, uint256 operandCount) = rule.operands(ctx.operands);
        (Status status, Location loc, bytes32 next) = Slice.evaluate(
            operands,
            operandCount,
            ctx.captures
        );
        if (status != Status.Ok) return status;

        bytes32 prev = loc.mload();
        loc.mstore(next);
        status = _walk(rule.firstChild(), ctx);
        loc.mstore(prev);
        return status;
    }

    /**
     * @dev Evaluates `Bitmask` over `[value, mask, expected]`: checks that
     *      `(value & mask) == expected` across all bytes. All three operands
     *      must share the same non-zero byte length; otherwise `Malformed`.
     */
    function _bitmask(
        Operand operands,
        Captures memory captures
    ) private pure returns (Status) {
        (Operand value, Operand mask, Operand expected) = operands.triple();
        (bool vOk, bytes memory v) = value.asBytes(captures);
        (bool mOk, bytes memory m) = mask.asBytes(captures);
        (bool eOk, bytes memory e) = expected.asBytes(captures);
        if (!vOk || !mOk || !eOk) return Status.Malformed;

        if (v.length == 0 || m.length != v.length || e.length != v.length) {
            return Status.Malformed;
        }

        /*
         * Compare 32 bytes at a time. The last read starts 32 bytes before
         * the payload ends, so any overlap has already passed the check.
         * For payloads shorter than 32 bytes, the read extends into the
         * length prefix. All three lengths match, so (x & x) == x.
         */
        uint256 length = v.length;
        for (uint256 end = 32; ; end += 32) {
            if (end > length) end = length;

            bytes32 valueWord;
            bytes32 maskWord;
            bytes32 expectedWord;
            assembly {
                valueWord := mload(add(v, end))
                maskWord := mload(add(m, end))
                expectedWord := mload(add(e, end))
            }

            if ((valueWord & maskWord) != expectedWord) {
                return Status.BitmaskViolation;
            }
            if (end == length) break;
        }
        return Status.Ok;
    }

    /**
     * @dev Compares `[left, right]` for equality, inequality, or ordering.
     *
     *      Fails as `Malformed` if either operand cannot be read.
     *
     *      Assumes both operands share one `Interpretation`, and `Raw` only
     *      under `Equal` or `NotEqual` (`Integrity`).
     */
    function _compare(
        Operator operator,
        Operand operands,
        Captures memory captures
    ) private pure returns (Status) {
        (Operand left, Operand right) = operands.pair();

        /*
         * Operands are just bytes. `Interpretation` says how to compare them:
         *
         *   Raw   as they are: same `keccak256`
         *   Uint  as an unsigned integer
         *   Int   as a signed integer
         *
         * A `Uint` or `Int` operand is 1..32 bytes, widened to a full word:
         *
         *   Uint  zero-padded on the left       (`SHR`)
         *   Int   sign-extended from its MSB    (`SAR`)
         */
        Interpretation i = left.interpretation();
        if (i == Interpretation.Raw) {
            (bool xOk, bytes memory x) = left.asBytes(captures);
            (bool yOk, bytes memory y) = right.asBytes(captures);
            if (!xOk || !yOk) return Status.Malformed;

            return _equality(operator, keccak256(x) == keccak256(y));
        }

        (bool aOk, bytes32 a) = left.asWord(captures);
        (bool bOk, bytes32 b) = right.asWord(captures);
        if (!aOk || !bOk) return Status.Malformed;

        if (operator == Operator.Equal || operator == Operator.NotEqual) {
            return _equality(operator, a == b);
        }

        bool signed = i == Interpretation.Int;
        if (operator == Operator.GreaterThan) {
            return
                (signed ? int256(uint256(a)) > int256(uint256(b)) : a > b)
                    ? Status.Ok
                    : Status.NotGreaterThan;
        }
        return
            (signed ? int256(uint256(a)) < int256(uint256(b)) : a < b)
                ? Status.Ok
                : Status.NotLessThan;
    }

    function _equality(
        Operator operator,
        bool equal
    ) private pure returns (Status) {
        if (operator == Operator.NotEqual) {
            return equal ? Status.Equal : Status.Ok;
        }
        return equal ? Status.Ok : Status.NotEqual;
    }
}
