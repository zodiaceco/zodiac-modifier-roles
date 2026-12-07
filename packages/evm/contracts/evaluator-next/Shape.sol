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
     * Each shape is a `bytes32` word containing two parts:
     *
     *            64 bits                             192 bits
     * ┌───────────────────────────┬──────────────────────────────────────────┐
     * │      tree (`Unpacker`)    │           pointer (`AbiScanner`)         │
     * └───────────────────────────┴──────────────────────────────────────────┘
     *
     * Tree part:
     * Flat BFS tree node, children sit contiguously starting at `firstChild`.
     *
     *     8         8           16            16           16
     * ┌────────┬──────────┬──────────────┬────────────┬────────────┐
     * │ unused │ encoding │ leadingBytes │ childCount │ firstChild │
     * └────────┴──────────┴──────────────┴────────────┴────────────┘
     *
     * Pointer part:
     * Where the shape sits in calldata, written by `AbiScanner`.
     *
     *           48                    48                  48              48
     * ┌────────────────────┬───────────────────────┬───────────────┬──────────────┐
     * │  arrayStartIndex   │   arrayElementCount   │  dataOffset   │  dataLength  │
     * └────────────────────┴───────────────────────┴───────────────┴──────────────┘
     * ◄───────────── 0 when not Array ─────────────►◄───── calldata location ─────►
     */

    uint256 private constant POINTER_MASK = (1 << 192) - 1;
    uint256 private constant MASK_48 = (1 << 48) - 1;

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

    function unpackPointer(
        bytes32 shape
    ) internal pure returns (bool found, bytes calldata data) {
        found = uint256(shape) & POINTER_MASK != 0;
        assembly {
            data.length := and(shape, MASK_48)
            data.offset := and(shr(48, shape), MASK_48)
        }
    }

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
            data.length := and(shape, MASK_48)
            data.offset := and(shr(48, shape), MASK_48)
            arrayElementCount := and(shr(96, shape), MASK_48)
            arrayStartIndex := and(shr(144, shape), MASK_48)
        }
    }

    /**
     * @dev Unpacks the length from `shape`, taking any active `Slice` into
     *      account:
     *      - `Array`: element count.
     *      - `Buffer`: byte length.
     *
     *      `found` is false if the shape has no pointer to calldata stored.
     */
    function unpackLength(
        bytes32 shape
    ) internal pure returns (bool found, uint256 length) {
        found = uint256(shape) & POINTER_MASK != 0;
        bool isArray = Encoding(uint8(uint256(shape) >> 240)) == Encoding.Array;
        length = uint48(uint256(shape) >> (isArray ? 96 : 0));
    }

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
