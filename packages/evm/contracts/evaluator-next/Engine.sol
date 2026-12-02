// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Consumption} from "../IEvaluator.sol";
import {AbiScanner} from "./AbiScanner.sol";
import {OperandValue} from "./OperandValue.sol";
import {Spans} from "./Spans.sol";
import {Call} from "./operators/Call.sol";
import {Slice} from "./operators/Slice.sol";
import {WithinAllowance} from "./operators/WithinAllowance.sol";
import {WithinRatio} from "./operators/WithinRatio.sol";

import "./EvaluatorTypes.sol";

/**
 * @title Engine
 * @notice Evaluates a `Condition` (shape + rule) against calldata.
 *
 * @dev Scans calldata via `AbiScanner.scan`, then walks `rule` over the
 *      captured spans. Assumes a well-formed condition.
 */
library Engine {
    /**
     * @notice Evaluates `condition` against `data` and running `consumptions`.
     * @param core         Roles Core contract exposing `accruedAllowance`.
     * @param data         Calldata to inspect.
     * @param condition    Shape describing `data` and rule to check on its
     *                     captures.
     * @param maxCaptureId Highest capture ID declared in `condition.shape`.
     * @param consumptions Allowances consumed so far (copy-on-write).
     * @return status      `Status.Ok` if the condition passes, otherwise the failure status.
     * @return next        Updated consumptions on pass, unspecified on failure.
     */
    function evaluate(
        address core,
        bytes calldata data,
        Condition memory condition,
        uint256 maxCaptureId,
        Consumption[] memory consumptions
    ) internal view returns (Status status, Consumption[] memory) {
        (Captures memory captures, bool ok) = AbiScanner.scan(
            data,
            condition.shape,
            maxCaptureId
        );
        if (!ok) return (Status.Malformed, consumptions);

        Context memory ctx = Context(core, consumptions);
        status = _evaluate(condition.rule, captures, ctx);
        return (status, ctx.consumptions);
    }

    /// @dev Recursively evaluates a rule against captured spans.
    function _evaluate(
        Rule memory rule,
        Captures memory captures,
        Context memory ctx
    ) private view returns (Status) {
        Operator operator = rule.operator;

        if (operator == Operator.And || operator == Operator.Or) {
            return _logical(rule, captures, ctx);
        }

        if (operator == Operator.Some || operator == Operator.Every) {
            return _iterate(rule, captures, ctx);
        }

        if (operator == Operator.Slice) {
            return _slice(rule, captures, ctx);
        }

        if (operator == Operator.Call) {
            return _call(rule, captures, ctx);
        }

        if (operator == Operator.WithinAllowance) {
            return WithinAllowance.evaluate(rule, captures, ctx);
        }

        if (operator == Operator.Bitmask) {
            return _bitmask(rule, captures);
        }

        if (operator == Operator.WithinRatio) {
            return WithinRatio.evaluate(rule, captures);
        }

        return _compare(rule, captures);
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
        Captures memory captures,
        Context memory ctx
    ) private view returns (Status status) {
        bool all = rule.operator == Operator.And;
        Rule[] memory children = rule.children;
        Consumption[] memory consumptions = ctx.consumptions;

        for (uint256 i; i < children.length; ++i) {
            if (!all) ctx.consumptions = consumptions;
            status = _evaluate(children[i], captures, ctx);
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
        Captures memory captures,
        Context memory ctx
    ) private view returns (Status status) {
        Operand[] memory operands = rule.operands;
        uint256 count = operands.length;

        /*
         * Every Array must be captured and share the same length
         */
        uint256 length;
        for (uint256 i; i < count; ++i) {
            Span span = captures.spans[operands[i].captureId];
            if (Span.unwrap(span) == 0) return Status.Malformed;

            (, , uint256 arrayElementCount) = Spans.unpack(span);
            if (i > 0 && arrayElementCount != length) {
                return Status.ArrayLengthMismatch;
            }
            length = arrayElementCount;
        }

        /*
         * Scan element `index` of each Array and evaluate the child
         */
        bool every = rule.operator == Operator.Every;
        Rule memory child = rule.children[0];
        Consumption[] memory consumptions = ctx.consumptions;
        for (uint256 index; index < length; ++index) {
            for (uint256 i; i < count; ++i) {
                AbiScanner.scanElement(captures, operands[i].captureId, index);
            }

            if (!every) ctx.consumptions = consumptions;
            status = _evaluate(child, captures, ctx);
            // Every stops at the first failure, Some at the first pass
            if ((status == Status.Ok) != every) return status;
        }
        return every ? Status.Ok : Status.SomeViolation;
    }

    /**
     * @dev Staticcalls a target contract via `Call.execute` and evaluates its
     *      child rule with the call's return words in its own scope.
     */
    function _call(
        Rule memory rule,
        Captures memory captures,
        Context memory ctx
    ) private view returns (Status) {
        (Status status, bytes32[] memory result) = Call.execute(rule, captures);
        if (status != Status.Ok) return status;

        return
            _evaluate(
                rule.children[0],
                Captures(captures.spans, captures.shapes, result),
                ctx
            );
    }

    /**
     * @dev Narrows a capture span via `Slice.narrow`, evaluates the child
     *      rule against it, and puts the previous span back.
     */
    function _slice(
        Rule memory rule,
        Captures memory captures,
        Context memory ctx
    ) private view returns (Status) {
        (Status status, uint256 id, Span prev, Span next) = Slice.narrow(
            rule,
            captures
        );
        if (status != Status.Ok) return status;

        captures.spans[id] = next;
        status = _evaluate(rule.children[0], captures, ctx);
        captures.spans[id] = prev;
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
        (bytes memory v, bool vOk) = OperandValue.asBytes(ops[0], captures);
        (bytes memory m, bool mOk) = OperandValue.asBytes(ops[1], captures);
        (bytes memory e, bool eOk) = OperandValue.asBytes(ops[2], captures);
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
     *      Fails as `Malformed` on a zero capture, or on a `Uint`/`Int`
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
            (bytes memory x, bool xOk) = OperandValue.asBytes(left, captures);
            (bytes memory y, bool yOk) = OperandValue.asBytes(right, captures);
            if (!xOk || !yOk) return Status.Malformed;

            return keccak256(x) == keccak256(y) ? Status.Ok : Status.NotEqual;
        }

        (bytes32 a, bool aOk) = OperandValue.asWord(left, captures);
        (bytes32 b, bool bOk) = OperandValue.asWord(right, captures);
        if (!aOk || !bOk) return Status.Malformed;

        if (operator == Operator.Equal) {
            return a == b ? Status.Ok : Status.NotEqual;
        }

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
