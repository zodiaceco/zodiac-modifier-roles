// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Location, LocationLib} from "../packed/Location.sol";
import {Operand} from "../packed/Operand.sol";

/**
 * @title Slice
 * @notice Narrows a shape's location to `[start, end)` for the child rule.
 *
 * @dev Operand layout:
 *      [ shape, start ]  or  [ shape, start, end ]
 *        └──── 2 ───┘          └────── 3 ──────┘
 */
library Slice {
    /**
     * @dev Resolves the target shape's `Location` slot and packs the next
     *      narrowed location word without mutating `captures`.
     *
     *      Bounds are byte indices for `Word`/`Buffer` and element indices
     *      for `Array`. `start` is inclusive and `end` is exclusive
     *      (defaults to current length when omitted).
     *
     *      Negative `Int` indices count backward from the end (`-1` is the
     *      last item). Out-of-bounds or inverted ranges fail with `Malformed`
     *      rather than clamping.
     */
    function narrow(
        Operand operands,
        uint256 operandCount,
        Captures memory captures
    ) internal pure returns (Status, Location loc, bytes32 next) {
        loc = captures.locations.atIndex(operands.indexOrOffset());

        (
            bool isArray,
            bytes calldata data,
            uint256 startElement,
            uint256 length
        ) = loc.asArray();

        if (!isArray) {
            bool found;
            (found, data) = loc.asCalldata();
            if (!found) return (Status.Malformed, loc, 0);
            length = data.length;
        }

        (bool ok, uint256 start, uint256 end) = _bounds(
            operands.next(),
            operandCount == 3,
            length,
            captures
        );
        if (!ok) return (Status.Malformed, loc, 0);

        next =
            isArray
                ? LocationLib.packArray(data, startElement + start, end - start)
                : LocationLib.pack(data[start:end]);
        return (Status.Ok, loc, next);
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
