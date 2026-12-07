// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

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
     *            96 bits                             160 bits
     * ┌───────────────────────────┬──────────────────────────────────────────┐
     * │      tree (`Unpacker`)    │           pointer (`AbiScanner`)         │
     * └───────────────────────────┴──────────────────────────────────────────┘
     *
     * Tree part:
     * Flat BFS tree node, children sit contiguously starting at `firstChild`.
     *
     *     24      4        4          16           16          16          16
     * ┌────────┬───────┬──────────┬──────────────┬───────────┬────────────┬────────────┐
     * │ unused │ flags │ encoding │ leadingBytes │ headWords │ childCount │ firstChild │
     * └────────┴───────┴──────────┴──────────────┴───────────┴────────────┴────────────┘
     *
     * Pointer part:
     * Where the shape sits in calldata, written by `AbiScanner`.
     *
     *           40                    40                  40              40
     * ┌────────────────────┬───────────────────────┬───────────────┬──────────────┐
     * │  arrayStartIndex   │   arrayElementCount   │  dataOffset   │  dataLength  │
     * └────────────────────┴───────────────────────┴───────────────┴──────────────┘
     * ◄───────────── 0 when not Array ─────────────►◄───── calldata location ─────►
     *
     * Every slot is bounded by the size of `msg.data`, far below 40 bits.
     *
     * Fields (read in place with a shift and mask/cast):
     *   encoding      Encoding(uint8(uint256(shape) >> 224) & 0x0f)
     *   leadingBytes  uint16(uint256(shape) >> 208)
     *   headWords     uint16(uint256(shape) >> 192)
     *   childCount    uint16(uint256(shape) >> 176)
     *   firstChild    uint16(uint256(shape) >> 160)
     *
     * Flags (bits [231..228]):
     *   IS_INLINE         1 << 228  Word, or Tuple with only inline children
     *   CAPTURED          1 << 229  targeted by a Calldata or Length operand
     *   SUBTREE_CAPTURED  1 << 230  this shape or any descendant has CAPTURED
     *
     * headWords (width in 32-byte words of the shape's own ABI head):
     *   Word    1   the word itself
     *   Buffer  1   the length word (when ABI-encoded as `bytes`)
     *   Array   1   the element-count word
     *   Tuple   N   sum of its fields' head slots (inline field: its `headWords`;
     *               dynamic field: 1 for its offset)
     *
     * For inline shapes (`IS_INLINE`), `headWords` is also the shape's full
     * size in its parent's head (and its stride in an `Array`). Dynamic shapes
     * always take 1 word (an offset) in their parent's head regardless of their
     * own `headWords`.
     */

    uint256 internal constant IS_INLINE = 1 << 228;
    uint256 internal constant CAPTURED = 1 << 229;
    uint256 internal constant SUBTREE_CAPTURED = 1 << 230;

    uint256 private constant POINTER_MASK = (1 << 160) - 1;
    uint256 private constant MASK_40 = (1 << 40) - 1;

    /// @dev Byte size of `shape` in its parent's head when encoded inline, or
    ///      0 if dynamic.
    function inlineSize(bytes32 shape) internal pure returns (uint256) {
        return
            uint256(shape) & IS_INLINE != 0
                ? uint256(uint16(uint256(shape) >> 192)) << 5
                : 0;
    }

    function packPointer(
        bytes32 shape,
        bytes calldata data
    ) internal pure returns (bytes32) {
        uint256 pointer;
        assembly {
            pointer := or(shl(40, data.offset), data.length)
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
                or(shl(40, data.offset), data.length),
                or(shl(120, arrayStartIndex), shl(80, arrayElementCount))
            )
        }
        return bytes32((uint256(shape) & ~POINTER_MASK) | pointer);
    }

    function unpackPointer(
        bytes32 shape
    ) internal pure returns (bool found, bytes calldata data) {
        found = uint256(shape) & POINTER_MASK != 0;
        assembly {
            data.length := and(shape, MASK_40)
            data.offset := and(shr(40, shape), MASK_40)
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
            data.length := and(shape, MASK_40)
            data.offset := and(shr(40, shape), MASK_40)
            arrayElementCount := and(shr(80, shape), MASK_40)
            arrayStartIndex := and(shr(120, shape), MASK_40)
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
        bool isArray = Encoding(uint8(uint256(shape) >> 224) & 0x0f) ==
            Encoding.Array;
        length = uint40(uint256(shape) >> (isArray ? 80 : 0));
    }

    function clearPointer(bytes32 shape) internal pure returns (bytes32) {
        return bytes32(uint256(shape) & ~POINTER_MASK);
    }
}
