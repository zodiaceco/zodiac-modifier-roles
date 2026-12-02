// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Captures, Encoding, Operand, Rule, Span, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Spans} from "../Spans.sol";

/**
 * @title Slice
 * @notice Cuts a capture down to the range `[start, end)` for the child
 *         rule: byte index for Word/Buffer, element index for Array.
 *
 * @dev Operand layout:
 *
 *      [ capture, start ]        up to the end
 *      [ capture, start, end ]   `end` not included
 *
 *      Negative indexes count from the end: -1 is the last one.
 */
library Slice {
    /**
     * @dev Returns the capture's `id`, its current span `prev`, and the
     *      sliced span `next`. `captures` is not modified.
     *
     *      `Malformed` if the capture is not set, or an index is unreadable
     *      or out of bounds.
     */
    function narrow(
        Rule memory rule,
        Captures memory captures
    ) internal pure returns (Status, uint256 id, Span prev, Span next) {
        id = rule.operands[0].captureId;
        prev = captures.spans[id];
        if (Span.unwrap(prev) == 0) return (Status.Malformed, id, prev, next);

        bool isArray = captures.shapes[id].encoding == Encoding.Array;
        (
            bytes calldata data,
            uint256 arrayBaseIndex,
            uint256 arrayElementCount
        ) = Spans.unpack(prev);

        (uint256 startIndex, uint256 endIndex, bool ok) = _bounds(
            rule.operands,
            isArray ? arrayElementCount : data.length,
            captures
        );
        if (!ok) return (Status.Malformed, id, prev, next);

        next = isArray
            ? Spans.packArray(
                data,
                arrayBaseIndex + startIndex,
                endIndex - startIndex
            )
            : Spans.pack(data[startIndex:endIndex]);
        return (Status.Ok, id, prev, next);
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
    ) private pure returns (uint256, uint256, bool) {
        // Start index (inclusive)
        (int256 startIndex, bool startOk) = OperandValue.asInt(
            operands[1],
            captures
        );
        if (!startOk) return (0, 0, false);
        // negative counts back from `length`
        if (startIndex < 0) startIndex += int256(length);

        // End index (exclusive)
        (int256 endIndex, bool endOk) = operands.length == 3
            ? OperandValue.asInt(operands[2], captures)
            : (int256(length), true);
        if (!endOk) return (0, 0, false);
        // negative counts back from `length`
        if (endIndex < 0) endIndex += int256(length);

        // bounds check
        bool ok = startIndex >= 0 &&
            endIndex <= int256(length) &&
            startIndex <= endIndex;
        return (uint256(startIndex), uint256(endIndex), ok);
    }
}
