// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Encoding, Operand, Rule, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Shape} from "../Shape.sol";

/**
 * @title Slice
 * @notice Cuts a shape down to the range `[start, end)` for the child
 *         rule: byte index for Word/Buffer, element index for Array.
 *
 * @dev Operand layout:
 *
 *      [ shape, start ]        up to the end
 *      [ shape, start, end ]   `end` not included
 *
 *      An `Int` index may be negative, counting from the end: -1 is the
 *      last one. A `Uint` index is never negative.
 */
library Slice {
    /**
     * @dev Returns the `index` of the shape to slice, the shape as it is
     *      (`prev`), and the same shape with its pointer narrowed (`next`).
     *      `captures` is not modified.
     *
     *      `Malformed` if the shape has no pointer, or an index is unreadable
     *      or out of bounds.
     */
    function narrow(
        Rule memory rule,
        Captures memory captures
    )
        internal
        pure
        returns (Status, uint256 index, bytes32 prev, bytes32 next)
    {
        index = rule.operands[0].index;
        prev = captures.shapes[index];
        (
            bool ok,
            bytes calldata data,
            uint256 arrayBaseIndex,
            uint256 arrayElementCount
        ) = Shape.unpackArrayPointer(prev);
        if (!ok) return (Status.Malformed, index, prev, next);

        bool isArray = Encoding(uint8(uint256(prev) >> 224) & 0x0f) ==
            Encoding.Array;

        uint256 startIndex;
        uint256 endIndex;
        (ok, startIndex, endIndex) = _bounds(
            rule.operands,
            isArray ? arrayElementCount : data.length,
            captures
        );
        if (!ok) return (Status.Malformed, index, prev, next);

        next = isArray
            ? Shape.packArrayPointer(
                prev,
                data,
                arrayBaseIndex + startIndex,
                endIndex - startIndex
            )
            : Shape.packPointer(prev, data[startIndex:endIndex]);
        return (Status.Ok, index, prev, next);
    }

    /**
     * @dev Given `length` (byte length or element count), resolves `startIndex`
     *      and optional `endIndex` from the slice operands, checks both are in
     *      bounds against calldata, and returns the bounds.
     */
    function _bounds(
        Operand[] memory operands,
        uint256 length,
        Captures memory captures
    ) private pure returns (bool, uint256, uint256) {
        // Start index (inclusive)
        (bool startOk, int256 startIndex) = OperandValue.asInt(
            operands[1],
            captures
        );
        if (!startOk) return (false, 0, 0);
        // negative counts back from `length`
        if (startIndex < 0) startIndex += int256(length);

        // End index (exclusive)
        (bool endOk, int256 endIndex) = operands.length == 3
            ? OperandValue.asInt(operands[2], captures)
            : (true, int256(length));
        if (!endOk) return (false, 0, 0);
        // negative counts back from `length`
        if (endIndex < 0) endIndex += int256(length);

        // bounds check
        bool ok = startIndex >= 0 &&
            endIndex <= int256(length) &&
            startIndex <= endIndex;
        return (ok, uint256(startIndex), uint256(endIndex));
    }
}
