// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Location} from "../packed/Location.sol";
import {Operand} from "../packed/Operand.sol";

/**
 * @title Slice
 * @notice Computes a narrowed `Location` word for a target shape over
 *         [start, end).
 *
 * @dev Does not mutate `captures`; returns the target slot and next word.
 *
 *      Operand layout:
 *      [ shape, start ]  or  [ shape, start, end ]
 *        └──── 2 ───┘          └────── 3 ──────┘
 *
 *      The target shape is a `Word`, `Buffer`, or `Array`. Bounds are
 *      inclusive start and optional exclusive end (defaults to the current
 *      length):
 *        - `Buffer`: start byte, end byte
 *        - `Array` : start element, end element
 *
 *      Negative `Int` indices count back from the length (-1 is the last
 *      item). Out-of-bounds or inverted ranges return `Malformed`, never clamp.
 */
library Slice {
    function narrow(
        Operand operands,
        uint256 operandCount,
        Captures memory captures
    ) internal pure returns (Status, Location loc, bytes32 next) {
        loc = captures.locations.atIndex(operands.indexOrOffset());

        (bool found, uint256 length) = loc.asLength();
        if (!found) return (Status.Malformed, loc, 0);

        (bool ok, uint256 start, uint256 end) = _bounds(
            operands.next(),
            operandCount == 3,
            length,
            captures
        );
        if (!ok) return (Status.Malformed, loc, 0);

        return (Status.Ok, loc, loc.slice(start, end));
    }

    /// @dev Resolves `[start, end)` against `length` (counting negative `Int`
    ///      indices from the end) and checks `0 <= start <= end <= length`.
    function _bounds(
        Operand bounds,
        bool hasEnd,
        uint256 length,
        Captures memory captures
    ) private pure returns (bool, uint256, uint256) {
        (Operand startOperand, Operand endOperand) = bounds.pair();

        // Start index (inclusive)
        (bool startOk, int256 startIndex) = OperandValue.asInt(
            startOperand,
            captures
        );
        if (!startOk) return (false, 0, 0);
        // negative counts back from `length`
        if (startIndex < 0) startIndex += int256(length);

        // End index (exclusive)
        (bool endOk, int256 endIndex) = hasEnd
            ? OperandValue.asInt(endOperand, captures)
            : (true, int256(length));
        if (!endOk) return (false, 0, 0);
        // negative counts back from `length`
        if (endIndex < 0) endIndex += int256(length);

        // bounds check
        bool ok =
            startIndex >= 0 &&
                endIndex <= int256(length) &&
                startIndex <= endIndex;
        return (ok, uint256(startIndex), uint256(endIndex));
    }
}
