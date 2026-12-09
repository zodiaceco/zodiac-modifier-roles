// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Interpretation, Operator, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Operand} from "../packed/Operand.sol";

/**
 * @title Arithmetic
 * @notice Computes the value an `Add`, `Sub`, `Mul`, `DivUp`, or `Abs`
 *         rule binds for its child.
 *
 * @dev Operand layout:
 *
 *      [ a, b ]     Add      a + b
 *                   Sub      a - b
 *                   Mul      a × b
 *                   DivUp    ⌈a / b⌉
 *
 *      [ value ]    Abs      |value|
 *
 *      Every operand is unsigned, except those of `Sub` (each `Uint` or
 *      `Int`) and of `Abs` (`Int`).
 *
 *      Only `DivUp` loses precision, and it rounds up. Nothing wraps and
 *      nothing reverts: a result that does not fit fails as
 *      `ValueOutOfRange`, and a zero divisor as `DivisionByZero`.
 */
library Arithmetic {
    function compute(
        Operator operator,
        Operand operands,
        Captures memory captures
    ) internal pure returns (Status, bytes32) {
        if (operator == Operator.Abs) {
            (bool ok, int256 value) = OperandValue.asInt(operands, captures);
            if (!ok) return (Status.Malformed, 0);

            // Negated as a uint256, so that `type(int256).min` fits
            uint256 magnitude = uint256(value);
            unchecked {
                if (value < 0) magnitude = 0 - magnitude;
            }
            return (Status.Ok, bytes32(magnitude));
        }

        (Operand left, Operand right) = operands.pair();
        if (operator == Operator.Sub) return _sub(left, right, captures);

        (bool aOk, uint256 a) = OperandValue.asUint(left, captures);
        (bool bOk, uint256 b) = OperandValue.asUint(right, captures);
        if (!aOk || !bOk) return (Status.Malformed, 0);

        uint256 result;
        unchecked {
            if (operator == Operator.Add) {
                result = a + b;
                if (result < a) return (Status.ValueOutOfRange, 0);
            } else if (operator == Operator.Mul) {
                result = a * b;
                if (a != 0 && result / a != b) {
                    return (Status.ValueOutOfRange, 0);
                }
            } else {
                // DivUp
                if (b == 0) return (Status.DivisionByZero, 0);
                result = a / b + (a % b == 0 ? 0 : 1);
            }
        }
        return (Status.Ok, bytes32(result));
    }

    /**
     * @dev `a - b`, where each operand is `Uint` or `Int`.
     *
     *      The result is signed when both are `Int`, and unsigned otherwise:
     *
     *        Uint - Uint, Uint - Int, Int - Uint    0 .. 2²⁵⁶ - 1
     *        Int - Int                              -2²⁵⁵ .. 2²⁵⁵ - 1
     *
     *      Fails as `ValueOutOfRange` outside that range, so an unsigned
     *      result below zero is reported and never wraps.
     */
    function _sub(
        Operand left,
        Operand right,
        Captures memory captures
    ) private pure returns (Status, bytes32) {
        (bool aOk, bool aNegative, uint256 a) = _signAndMagnitude(
            left,
            captures
        );
        (bool bOk, bool bNegative, uint256 b) = _signAndMagnitude(
            right,
            captures
        );
        if (!aOk || !bOk) return (Status.Malformed, 0);

        // a - b = a + (-b)
        bNegative = !bNegative;

        bool negative;
        uint256 magnitude;
        unchecked {
            if (aNegative == bNegative) {
                // Same sign: the magnitudes add up
                magnitude = a + b;
                if (magnitude < a) return (Status.ValueOutOfRange, 0);
                negative = aNegative;
            } else if (a >= b) {
                (negative, magnitude) = (aNegative, a - b);
            } else {
                (negative, magnitude) = (bNegative, b - a);
            }
        }

        // Largest magnitude the result type holds on that side of zero
        uint256 limit;
        if (
            left.interpretation() == Interpretation.Int &&
            right.interpretation() == Interpretation.Int
        ) {
            limit = negative ? 1 << 255 : (1 << 255) - 1;
        } else {
            limit = negative ? 0 : type(uint256).max;
        }
        if (magnitude > limit) return (Status.ValueOutOfRange, 0);

        unchecked {
            return (Status.Ok, bytes32(negative ? 0 - magnitude : magnitude));
        }
    }

    /// @dev Reads a `Uint` or `Int` operand as a sign and a magnitude.
    function _signAndMagnitude(
        Operand operand,
        Captures memory captures
    ) private pure returns (bool ok, bool negative, uint256 magnitude) {
        bytes32 word;
        (ok, word) = OperandValue.asWord(operand, captures);

        magnitude = uint256(word);
        negative =
            operand.interpretation() == Interpretation.Int &&
            int256(magnitude) < 0;
        unchecked {
            if (negative) magnitude = 0 - magnitude;
        }
    }
}
