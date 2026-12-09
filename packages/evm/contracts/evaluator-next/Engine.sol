// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../IEvaluator.sol";
import {AbiScanner} from "./AbiScanner.sol";
import {OperandValue} from "./OperandValue.sol";
import {Arithmetic} from "./operators/Arithmetic.sol";
import {Call} from "./operators/Call.sol";
import {Price} from "./operators/Price.sol";
import {Slice} from "./operators/Slice.sol";
import {WithinAllowance} from "./operators/WithinAllowance.sol";
import {WithinRatio} from "./operators/WithinRatio.sol";
import {Location} from "./packed/Location.sol";
import {Operand} from "./packed/Operand.sol";
import {Rule} from "./packed/Rule.sol";

import "./EvaluatorTypes.sol";

/**
 * @title Engine
 * @notice Evaluates a `Condition` against calldata.
 *
 * @dev Runs in two stages:
 *        1. `AbiScanner.scan` validates canonical ABI encoding and maps each
 *           shape's calldata location.
 *        2. Walks the rule tree recursively against those locations and the
 *           running allowance consumptions.
 *
 *      Assumes a well-formed `Condition` (`Integrity`, `Packer`).
 */
library Engine {
    /**
     * @notice Evaluates `rootRule` against `data` under `ctx`.
     * @param data     Calldata to inspect.
     * @param rootRule Root of the packed rule tree prepared by `Unpacker`.
     * @param ctx      Evaluation context prepared by `Unpacker`.
     * @return status  `Status.Ok` if the condition passes, otherwise the failure status.
     * @return next    Updated consumptions on pass, unspecified on failure.
     */
    function evaluate(
        bytes calldata data,
        Rule rootRule,
        Context memory ctx
    ) internal view returns (Status status, Consumption[] memory) {
        if (!AbiScanner.scan(data, ctx.rootShape, ctx.captures.locations)) {
            return (Status.Malformed, ctx.consumptions);
        }

        status = _evaluate(rootRule, ctx);
        return (status, ctx.consumptions);
    }

    function _evaluate(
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

        if (operator >= Operator.Add) {
            return _bind(rule, operator, ctx);
        }

        (Operand operands, ) = rule.operands(ctx.operands);

        if (operator == Operator.WithinAllowance) {
            return WithinAllowance.evaluate(operands, ctx);
        }

        if (operator == Operator.Bitmask) {
            return _bitmask(operands, ctx.captures);
        }

        if (operator == Operator.WithinRatio) {
            return WithinRatio.evaluate(operands, ctx.captures);
        }

        return _compare(operator, operands, ctx.captures);
    }

    /**
     * @dev Evaluates `And` or `Or` over `rule`'s children.
     *
     *      `And` threads consumptions through its children and reports the
     *      first failing child. `Or` evaluates each child from the incoming
     *      consumptions, passes on the first passing child with its updates,
     *      or reports `OrViolation`.
     */
    function _logical(
        Rule rule,
        bool all,
        Context memory ctx
    ) private view returns (Status status) {
        (Rule child, uint256 count) = rule.children();
        Consumption[] memory consumptions = ctx.consumptions;

        for (uint256 i; i < count; ++i) {
            if (!all) ctx.consumptions = consumptions;
            status = _evaluate(child, ctx);
            if ((status == Status.Ok) != all) return status;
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
     *      elements, and reports the first failure. `Some` evaluates each
     *      element from the incoming consumptions, passes on the first match
     *      with its updates, or reports `SomeViolation`.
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
                    ctx.rootShape.atIndex(arrayIndex),
                    locations.atIndex(arrayIndex),
                    index
                );
                o = o.next();
            }

            if (!every) ctx.consumptions = consumptions;
            status = _evaluate(child, ctx);
            // Every stops at the first failure, Some at the first pass
            if ((status == Status.Ok) != every) return status;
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
        (Status status, bytes32[] memory next) = Call.execute(
            operands,
            operandCount,
            captures
        );
        if (status != Status.Ok) return status;

        bytes32[] memory prev = captures.returnData;
        captures.returnData = next;
        status = _evaluate(rule.firstChild(), ctx);
        captures.returnData = prev;
        return status;
    }

    /**
     * @dev Computes the value of an `Add`, `Sub`, `Mul`, `DivUp`, `Abs`,
     *      or `Price` rule, evaluates the child with it in scope as the next
     *      `Local`, and takes it out of scope afterwards.
     */
    function _bind(
        Rule rule,
        Operator operator,
        Context memory ctx
    ) private view returns (Status status) {
        (Operand operands, ) = rule.operands(ctx.operands);
        Captures memory captures = ctx.captures;

        bytes32 value;
        if (operator == Operator.Price) {
            (status, value) = Price.read(operands, captures);
        } else {
            (status, value) = Arithmetic.compute(operator, operands, captures);
        }
        if (status != Status.Ok) return status;

        bytes32[] memory prev = captures.locals;
        captures.locals = _append(prev, value);
        status = _evaluate(rule.firstChild(), ctx);
        captures.locals = prev;
    }

    /// @dev Copy of `list` with `value` appended. `list` is left as it is,
    ///      so the rules outside the child keep reading the shorter one.
    function _append(
        bytes32[] memory list,
        bytes32 value
    ) private pure returns (bytes32[] memory copy) {
        assembly {
            let length := mload(list)
            // Length word and elements
            let size := shl(5, add(length, 1))
            copy := mload(0x40)
            mstore(0x40, add(copy, add(size, 0x20)))
            mcopy(copy, list, size)
            mstore(copy, add(length, 1))
            mstore(add(copy, size), value)
        }
    }

    /**
     * @dev Narrows a shape's location via `Slice.narrow`, evaluates the child
     *      rule against it, and restores the previous location afterwards.
     */
    function _slice(
        Rule rule,
        Context memory ctx
    ) private view returns (Status) {
        (Operand operands, uint256 operandCount) = rule.operands(ctx.operands);
        (Status status, Location loc, bytes32 next) = Slice.narrow(
            operands,
            operandCount,
            ctx.captures
        );
        if (status != Status.Ok) return status;

        bytes32 prev = loc.mload();
        loc.mstore(next);
        status = _evaluate(rule.firstChild(), ctx);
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
        (bool vOk, bytes memory v) = OperandValue.asBytes(value, captures);
        (bool mOk, bytes memory m) = OperandValue.asBytes(mask, captures);
        (bool eOk, bytes memory e) = OperandValue.asBytes(expected, captures);
        if (!vOk || !mOk || !eOk) return Status.Malformed;

        if (v.length == 0 || m.length != v.length || e.length != v.length) {
            return Status.Malformed;
        }
        for (uint256 i; i < v.length; ++i) {
            if (v[i] & m[i] != e[i]) return Status.BitmaskViolation;
        }
        return Status.Ok;
    }

    /**
     * @dev Evaluates `Equal`, `GreaterThan`, or `LessThan` over
     *      `[left, right]`.
     *
     *      Fails as `Malformed` if either operand cannot be read
     *      (`OperandValue`).
     *
     *      Assumes both operands share one `Interpretation`, and `Raw` only
     *      under `Equal` (`Integrity`).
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
            (bool xOk, bytes memory x) = OperandValue.asBytes(left, captures);
            (bool yOk, bytes memory y) = OperandValue.asBytes(right, captures);
            if (!xOk || !yOk) return Status.Malformed;

            return keccak256(x) == keccak256(y) ? Status.Ok : Status.NotEqual;
        }

        (bool aOk, bytes32 a) = OperandValue.asWord(left, captures);
        (bool bOk, bytes32 b) = OperandValue.asWord(right, captures);
        if (!aOk || !bOk) return Status.Malformed;

        if (operator == Operator.Equal) {
            return a == b ? Status.Ok : Status.NotEqual;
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
}
