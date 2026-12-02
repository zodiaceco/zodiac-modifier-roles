// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Span} from "./EvaluatorTypes.sol";

/**
 * @title Spans
 * @notice Packs and unpacks `Span` values into a single `uint256`.
 */
library Spans {
    /*
     * Four slots
     *
     *           64                    64                  64              64
     * ┌────────────────────┬───────────────────────┬───────────────┬──────────────┐
     * │  arrayStartIndex   │   arrayElementCount   │  dataOffset   │  dataLength  │
     * └────────────────────┴───────────────────────┴───────────────┴──────────────┘
     * ◄─────────── Array only (0 otherwise) ───────►◄───── Calldata pointer ──────►
     *
     * - `arrayStartIndex`   Start element index of the active array slice (`0`
     *                       or in bounds of the underlying calldata array).
     * - `arrayElementCount` Element count of the active array slice (bounds-
     *                       checked against calldata:
     *                       `arrayStartIndex + arrayElementCount <= total`).
     * - `dataOffset`        Calldata byte offset (always `> 0` for valid
     *                       calldata params, so `Span(0)` means "not captured").
     * - `dataLength`        Calldata byte length, bounds-checked against
     *                       `msg.data`.
     */

    /// @dev Packs a calldata pointer (`dataOffset`, `dataLength`) with upper 128 bits zero.
    function pack(bytes calldata data) internal pure returns (Span result) {
        assembly {
            result := or(shl(64, data.offset), data.length)
        }
    }

    /// @dev Packs an Array's calldata pointer and bounds-checked
    ///      `[arrayStartIndex, arrayStartIndex + arrayElementCount)` slice.
    function packArray(
        bytes calldata data,
        uint256 arrayStartIndex,
        uint256 arrayElementCount
    ) internal pure returns (Span result) {
        assembly {
            result := or(
                or(shl(64, data.offset), data.length),
                or(shl(192, arrayStartIndex), shl(128, arrayElementCount))
            )
        }
    }

    /// @dev Unpacks all four slots of a `Span` (`arrayStartIndex` and
    ///      `arrayElementCount` are 0 for non-Arrays).
    function unpack(
        Span span
    )
        internal
        pure
        returns (
            bytes calldata data,
            uint256 arrayStartIndex,
            uint256 arrayElementCount
        )
    {
        assembly {
            data.offset := and(shr(64, span), 0xffffffffffffffff)
            data.length := and(span, 0xffffffffffffffff)
        }
        arrayStartIndex = uint64(Span.unwrap(span) >> 192);
        arrayElementCount = uint64(Span.unwrap(span) >> 128);
    }
}
