// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Encoding} from "./EvaluatorTypes.sol";

/**
 * @title Shape
 * @notice Packs and unpacks a shape: one `bytes32` holding both what the
 *         shape is and where it sits in calldata.
 */
library Shape {
    /*
     * One word per shape, in the breadth-first order of the packed condition
     * (root at index 0, the children of a shape next to each other):
     *
     *     8         8           16            16           16         192
     * ┌────────┬──────────┬──────────────┬────────────┬────────────┬─────────┐
     * │ unused │ encoding │ leadingBytes │ childCount │ firstChild │ pointer │
     * └────────┴──────────┴──────────────┴────────────┴────────────┴─────────┘
     * ◄─────────────────────── `Unpacker` ────────────────────────►
     *
     * A rule reads a shape by its index (`Operand.index`).
     *
     * These four fields are read in place, with a shift and a cast, wherever
     * they are needed (a function call for each one costs gas on every shape
     * visited):
     *
     *     encoding      Encoding(uint8(uint256(shape) >> 240))
     *     leadingBytes  uint16(uint256(shape) >> 224)
     *     childCount    uint16(uint256(shape) >> 208)
     *     firstChild    uint16(uint256(shape) >> 192)
     *
     * - `encoding`      `Encoding` of the shape.
     * - `leadingBytes`  Bytes ahead of a normal `Buffer`'s `Tuple` or `Word`.
     * - `childCount`    Number of children.
     * - `firstChild`    Index of the first child, the others follow it.
     * - `pointer`       Where the shape sits in calldata. Zero until
     *                   `AbiScanner` packs it.
     *
     * The pointer has four slots:
     *
     *           48                    48                  48              48
     * ┌────────────────────┬───────────────────────┬───────────────┬──────────────┐
     * │  arrayStartIndex   │   arrayElementCount   │  dataOffset   │  dataLength  │
     * └────────────────────┴───────────────────────┴───────────────┴──────────────┘
     * ◄─────────── Array only (0 otherwise) ───────►
     *
     * - `arrayStartIndex`   Start element index of the active array slice (`0`
     *                       or in bounds of the underlying calldata array).
     * - `arrayElementCount` Element count of the active array slice (bounds-
     *                       checked against calldata:
     *                       `arrayStartIndex + arrayElementCount <= total`).
     * - `dataOffset`        Calldata byte offset (always `> 0` for valid
     *                       calldata params, so a zero pointer means the
     *                       shape was not found).
     * - `dataLength`        Calldata byte length, bounds-checked against
     *                       `msg.data`.
     *
     * Every slot is bounded by the size of `msg.data`, far below 48 bits.
     */

    uint256 private constant POINTER_MASK = (1 << 192) - 1;
    uint256 private constant SLOT_MASK = 0xffffffffffff;

    /// @dev Returns `shape` pointing at `data`, with the Array slots zero.
    function packPointer(
        bytes32 shape,
        bytes calldata data
    ) internal pure returns (bytes32) {
        uint256 pointer;
        assembly {
            pointer := or(shl(48, data.offset), data.length)
        }
        return bytes32((uint256(shape) & ~POINTER_MASK) | pointer);
    }

    /// @dev Returns `shape` pointing at the Array in `data` and at its
    ///      bounds-checked `[arrayStartIndex, arrayStartIndex + arrayElementCount)`
    ///      slice.
    function packArrayPointer(
        bytes32 shape,
        bytes calldata data,
        uint256 arrayStartIndex,
        uint256 arrayElementCount
    ) internal pure returns (bytes32) {
        uint256 pointer;
        assembly {
            pointer := or(
                or(shl(48, data.offset), data.length),
                or(shl(144, arrayStartIndex), shl(96, arrayElementCount))
            )
        }
        return bytes32((uint256(shape) & ~POINTER_MASK) | pointer);
    }

    /// @dev Unpacks the calldata `shape` points at. `found` is false if the
    ///      shape has no pointer.
    function unpackPointer(
        bytes32 shape
    ) internal pure returns (bool found, bytes calldata data) {
        found = uint256(shape) & POINTER_MASK != 0;
        assembly {
            data.length := and(shape, SLOT_MASK)
            data.offset := and(shr(48, shape), SLOT_MASK)
        }
    }

    /// @dev Unpacks all four slots of the pointer (`arrayStartIndex` and
    ///      `arrayElementCount` are 0 for non-Arrays). `found` is false if
    ///      the shape has no pointer.
    function unpackArrayPointer(
        bytes32 shape
    )
        internal
        pure
        returns (
            bool found,
            bytes calldata data,
            uint256 arrayStartIndex,
            uint256 arrayElementCount
        )
    {
        found = uint256(shape) & POINTER_MASK != 0;
        assembly {
            data.length := and(shape, SLOT_MASK)
            data.offset := and(shr(48, shape), SLOT_MASK)
            arrayElementCount := and(shr(96, shape), SLOT_MASK)
            arrayStartIndex := and(shr(144, shape), SLOT_MASK)
        }
    }

    /// @dev Returns `shape` pointing nowhere.
    function clearPointer(bytes32 shape) internal pure returns (bytes32) {
        return bytes32(uint256(shape) & ~POINTER_MASK);
    }

    /// @dev Returns the inline byte size of shape `index` in its parent's
    ///      head, or 0 if dynamic (non-zero only for a `Word` or a static
    ///      `Tuple`).
    function inlineSize(
        bytes32[] memory shapes,
        uint256 index
    ) internal pure returns (uint256 result) {
        bytes32 shape = shapes[index];
        Encoding enc = Encoding(uint8(uint256(shape) >> 240));
        if (enc == Encoding.Word) return 32;
        if (enc != Encoding.Tuple) return 0;

        uint256 field = uint16(uint256(shape) >> 192);
        for (
            uint256 end = field + uint16(uint256(shape) >> 208);
            field < end;
            ++field
        ) {
            uint256 size = inlineSize(shapes, field);
            if (size == 0) return 0;
            result += size;
        }
    }
}
