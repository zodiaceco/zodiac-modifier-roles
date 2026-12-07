// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../IEvaluator.sol";
import {AbiScanner} from "./AbiScanner.sol";
import {OperandValue} from "./OperandValue.sol";
import {Shape} from "./Shape.sol";
import {Call} from "./operators/Call.sol";
import {Slice} from "./operators/Slice.sol";
import {WithinAllowance} from "./operators/WithinAllowance.sol";
import {WithinRatio} from "./operators/WithinRatio.sol";

import "./EvaluatorTypes.sol";

/**
 * @title Engine
 * @notice Evaluates a `Condition` against calldata.
 *
 * @dev Runs in two stages over `condition.shapes`:
 *      1. `AbiScanner.scan` validates canonical ABI layout and packs calldata
 *         pointers into `condition.shapes` in place.
 *      2. Walks `condition.rule` recursively against `Context`.
 *
 *      Assumes a well-formed `Condition` (`Integrity`).
 */
library Engine {
    /**
     * @notice Evaluates `condition` against `data` and running `consumptions`.
     * @param core         Roles Core contract exposing `accruedAllowance`.
     * @param data         Calldata to inspect.
     * @param condition    Shapes describing `data` and rule to check on
     *                     them. Pointers are packed into `condition.shapes`.
     * @param consumptions Allowances consumed so far (copy-on-write).
     * @return status      `Status.Ok` if the condition passes, otherwise the failure status.
     * @return next        Updated consumptions on pass, unspecified on failure.
     */
    function evaluate(
        address core,
        bytes calldata data,
        Condition memory condition,
        Consumption[] memory consumptions
    ) internal view returns (Status status, Consumption[] memory) {
        if (!AbiScanner.scan(data, condition.shapes)) {
            return (Status.Malformed, consumptions);
        }

        Context memory ctx = Context(
            core,
            consumptions,
            Captures(condition.shapes, new bytes32[](0))
        );
        status = _evaluate(condition.rule, ctx);
        return (status, ctx.consumptions);
    }

    function _evaluate(
        Rule memory rule,
        Context memory ctx
    ) private view returns (Status) {
        Operator operator = rule.operator;

        if (operator == Operator.And || operator == Operator.Or) {
            return _logical(rule, ctx);
        }

        if (operator == Operator.Some || operator == Operator.Every) {
            return _iterate(rule, ctx);
        }

        if (operator == Operator.Slice) {
            return _slice(rule, ctx);
        }

        if (operator == Operator.Call) {
            return _call(rule, ctx);
        }

        if (operator == Operator.WithinAllowance) {
            return WithinAllowance.evaluate(rule, ctx);
        }

        if (operator == Operator.Bitmask) {
            return _bitmask(rule, ctx.captures);
        }

        if (operator == Operator.WithinRatio) {
            return WithinRatio.evaluate(rule, ctx.captures);
        }

        return _compare(rule, ctx.captures);
    }

    /**
     * @dev Evaluates `And` or `Or` over `rule.children`.
     *
     *      `And` threads consumptions through its children and reports the
     *      first failing child. `Or` evaluates each child from the incoming
     *      consumptions, passes on the first passing child with its updates,
     *      or reports `OrViolation`.
     */
    function _logical(
        Rule memory rule,
        Context memory ctx
    ) private view returns (Status status) {
        bool all = rule.operator == Operator.And;
        Rule[] memory children = rule.children;
        Consumption[] memory consumptions = ctx.consumptions;

        for (uint256 i; i < children.length; ++i) {
            if (!all) ctx.consumptions = consumptions;
            status = _evaluate(children[i], ctx);
            if ((status == Status.Ok) != all) return status;
        }
        return all ? Status.Ok : Status.OrViolation;
    }

    /**
     * @dev Evaluates `Some` or `Every` over the Arrays in `rule.operands`.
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
        Rule memory rule,
        Context memory ctx
    ) private view returns (Status status) {
        bytes32[] memory shapes = ctx.captures.shapes;
        Operand[] memory operands = rule.operands;
        uint256 count = operands.length;

        /*
         * Every Array must have a pointer and share the same length
         */
        uint256 length;
        for (uint256 i; i < count; ++i) {
            (bool found, , , uint256 arrayElementCount) = Shape
                .unpackArrayPointer(shapes[operands[i].index]);
            if (!found) return Status.Malformed;

            if (i > 0 && arrayElementCount != length) {
                return Status.ArrayLengthMismatch;
            }
            length = arrayElementCount;
        }

        bool every = rule.operator == Operator.Every;
        Rule memory child = rule.children[0];
        Consumption[] memory consumptions = ctx.consumptions;
        for (uint256 index; index < length; ++index) {
            for (uint256 i; i < count; ++i) {
                AbiScanner.scanArrayElement(shapes, operands[i].index, index);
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
        Rule memory rule,
        Context memory ctx
    ) private view returns (Status) {
        Captures memory captures = ctx.captures;
        (Status status, bytes32[] memory next) = Call.execute(rule, captures);
        if (status != Status.Ok) return status;

        bytes32[] memory prev = captures.returnData;
        captures.returnData = next;
        status = _evaluate(rule.children[0], ctx);
        captures.returnData = prev;
        return status;
    }

    /**
     * @dev Narrows a shape's pointer via `Slice.narrow`, evaluates the child
     *      rule against it, and puts the previous shape back.
     */
    function _slice(
        Rule memory rule,
        Context memory ctx
    ) private view returns (Status) {
        Captures memory captures = ctx.captures;
        (Status status, uint256 index, bytes32 prev, bytes32 next) = Slice
            .narrow(rule, captures);
        if (status != Status.Ok) return status;

        captures.shapes[index] = next;
        status = _evaluate(rule.children[0], ctx);
        captures.shapes[index] = prev;
        return status;
    }

    /**
     * @dev Evaluates `Bitmask` over `[value, mask, expected]`: checks that
     *      `(value & mask) == expected` across all bytes. All three operands
     *      must share the same non-zero byte length; otherwise `Malformed`.
     */
    function _bitmask(
        Rule memory rule,
        Captures memory captures
    ) private pure returns (Status) {
        Operand[] memory ops = rule.operands;
        (bool vOk, bytes memory v) = OperandValue.asBytes(ops[0], captures);
        (bool mOk, bytes memory m) = OperandValue.asBytes(ops[1], captures);
        (bool eOk, bytes memory e) = OperandValue.asBytes(ops[2], captures);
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
     * @dev Evaluates `Equal`, `GreaterThan` or `LessThan` between
     *      `rule.operands[0]` and `rule.operands[1]`.
     *
     *      Fails as `Malformed` on a shape without a pointer, or on a `Uint`/`Int`
     *      operand outside 1..32 bytes.
     *
     *      Assumes both operands share one `Interpretation`, and `Raw` only
     *      under `Equal` (`Integrity`).
     */
    function _compare(
        Rule memory rule,
        Captures memory captures
    ) private pure returns (Status) {
        Operator operator = rule.operator;
        Operand memory left = rule.operands[0];
        Operand memory right = rule.operands[1];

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
         *
         * The comparison then becomes:
         *
         *                 Raw     Uint    Int
         *   Equal         hash    EQ      EQ
         *   GreaterThan   -       GT      SGT
         *   LessThan      -       LT      SLT
         */
        if (left.i == Interpretation.Raw) {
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

        /*
         * TODO: are operand integrity constrained to be the same? maybe we should be able to compare int to uint. should that be supported
         *
         */

        bool signed = left.i == Interpretation.Int;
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
