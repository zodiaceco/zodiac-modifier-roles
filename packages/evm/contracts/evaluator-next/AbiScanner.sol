// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding} from "./EvaluatorTypes.sol";
import {Shape} from "./Shape.sol";

/**
 * @title AbiScanner
 * @notice Validates canonical ABI encoding of calldata against `shapes` and
 *         packs each shape's calldata pointer into its word in place.
 *
 * @dev Canonical rules: all nodes in bounds, tails contiguous and in field
 *      order, zero-padded `bytes` tails, and no trailing bytes past a normal
 *      `Buffer`'s child. Opaque `Buffer`s are unchecked.
 *
 *      Mismatches never revert: inside a variant `Buffer`, a failing branch
 *      has its subtree cleared and siblings still run; outside any variant,
 *      `scan` returns `false` and pointers are unspecified. Assumes
 *      well-formed `shapes` (`Integrity`).
 */
library AbiScanner {
    /// @notice Validates `data` against `shapes` and packs calldata pointers
    ///         into `shapes` in place. Returns `false` if `data` is malformed.
    function scan(
        bytes calldata data,
        bytes32[] memory shapes
    ) internal pure returns (bool) {
        return _buffer(data, shapes, 0);
    }

    /// @notice Points the element subtree of `Array` `shapes[arrayIndex]` at
    ///         element `elementIndex` (offset from the active slice start).
    /// @dev All elements of an `Array` share the same slots in `shapes`, so
    ///      each iteration overrides the previous element's pointers.
    function scanArrayElement(
        bytes32[] memory shapes,
        uint256 arrayIndex,
        uint256 elementIndex
    ) internal pure {
        bytes32 shape = shapes[arrayIndex];
        (, bytes calldata region, uint256 arrayStartIndex, ) = Shape
            .unpackArrayPointer(shape);
        bytes calldata body = region[32:];
        uint256 child = uint16(uint256(shape) >> 160);
        uint256 size = Shape.inlineSize(shapes[child]);
        elementIndex += arrayStartIndex;

        uint256 start = size > 0
            ? elementIndex * size
            : uint256(bytes32(body[elementIndex * 32:]));
        _walk(body[start:], shapes, child);
    }

    // ABI decoders: `region` starts at `shapes[index]` (and may run past it).
    // Return consumed canonical byte length (>= 32), or 0 on mismatch.

    function _walk(
        bytes calldata region,
        bytes32[] memory shapes,
        uint256 index
    ) private pure returns (uint256) {
        Encoding encoding = Encoding(
            uint8(uint256(shapes[index]) >> 224) & 0x0f
        );
        if (encoding == Encoding.Word) return _word(region, shapes, index);
        if (encoding == Encoding.Buffer) return _bytes(region, shapes, index);
        if (encoding == Encoding.Tuple) return _tuple(region, shapes, index);
        return _array(region, shapes, index);
    }

    function _word(
        bytes calldata region,
        bytes32[] memory shapes,
        uint256 index
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;

        shapes[index] = Shape.packPointer(shapes[index], region[:32]);
        return 32;
    }

    // ABI `bytes` (`| length (32B) | data | zero-padding |`) wrapping a nested Buffer.
    function _bytes(
        bytes calldata region,
        bytes32[] memory shapes,
        uint256 index
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;
        uint256 length = uint256(bytes32(region));
        bytes calldata body = region[32:];
        // Bounds check before rounding prevents `length + 31` overflow
        if (length > body.length) return 0;

        // The padded data must fit, and the padding must be zero
        uint256 padded = (length + 31) & ~uint256(31);
        if (padded > body.length || bytes32(body[length:padded]) != 0) return 0;

        return _buffer(body[:length], shapes, index) ? 32 + padded : 0;
    }

    // Validates a Buffer's exact `data` and packs its pointer:
    //   0 children   opaque:  just some bytes
    //   1 child      normal:  `leadingBytes`, then a Tuple or Word covering the rest
    //   2+ children  variant: each child Buffer tried on `data` (mismatches cleared)
    function _buffer(
        bytes calldata data,
        bytes32[] memory shapes,
        uint256 index
    ) private pure returns (bool) {
        bytes32 shape = shapes[index];
        uint256 child = uint16(uint256(shape) >> 160);
        uint256 count = uint16(uint256(shape) >> 176);

        if (count == 1) {
            uint256 leadingBytes = uint16(uint256(shape) >> 208);
            // `>=` because a Tuple or Word is always at least 32 bytes
            if (leadingBytes >= data.length) return false;
            bytes calldata params = data[leadingBytes:];
            if (_walk(params, shapes, child) != params.length) return false;
        } else {
            for (uint256 end = child + count; child < end; ++child) {
                if (!_buffer(data, shapes, child)) _clear(shapes, child);
            }
        }

        shapes[index] = Shape.packPointer(shape, data);
        return true;
    }

    // `| field heads | field tails |`
    function _tuple(
        bytes calldata region,
        bytes32[] memory shapes,
        uint256 index
    ) private pure returns (uint256) {
        bytes32 shape = shapes[index];
        uint256 first = uint16(uint256(shape) >> 160);
        uint256 count = uint16(uint256(shape) >> 176);

        uint256 cursor;
        for (uint256 i; i < count; ++i) {
            uint256 size = Shape.inlineSize(shapes[first + i]);
            cursor += size > 0 ? size : 32;
        }
        if (cursor > region.length) return 0;

        uint256 head;
        for (uint256 i; i < count; ++i) {
            uint256 size = Shape.inlineSize(shapes[first + i]);
            if (size > 0) {
                bytes calldata field = region[head:head + size];
                if (_walk(field, shapes, first + i) == 0) return 0;
            } else {
                cursor = _tail(region, head, cursor, shapes, first + i);
                if (cursor == 0) return 0;
                size = 32;
            }
            head += size;
        }

        shapes[index] = Shape.packPointer(shape, region[:cursor]);
        return cursor;
    }

    // `| count (32B) | element heads | element tails |`
    // Static elements only need the aggregate length check; `scanArrayElement` packs them on demand.
    function _array(
        bytes calldata region,
        bytes32[] memory shapes,
        uint256 index
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;
        uint256 count = uint256(bytes32(region));
        bytes calldata body = region[32:];

        uint256 element = uint16(uint256(shapes[index]) >> 160);
        uint256 size = Shape.inlineSize(shapes[element]);
        uint256 stride = size > 0 ? size : 32;
        if (count > body.length / stride) return 0;

        uint256 end = count * stride;
        if (size == 0) {
            for (uint256 i; i < count; ++i) {
                end = _tail(body, i * 32, end, shapes, element);
                if (end == 0) return 0;
            }
        }

        region = region[:32 + end];
        shapes[index] = Shape.packArrayPointer(shapes[index], region, 0, count);
        return region.length;
    }

    // `offset == cursor` enforces contiguous, in-order tails.
    function _tail(
        bytes calldata body,
        uint256 head,
        uint256 cursor,
        bytes32[] memory shapes,
        uint256 index
    ) private pure returns (uint256) {
        if (uint256(bytes32(body[head:])) != cursor) return 0;

        uint256 size = _walk(body[cursor:], shapes, index);
        return size == 0 ? 0 : cursor + size;
    }

    function _clear(bytes32[] memory shapes, uint256 index) private pure {
        bytes32 shape = shapes[index];
        shapes[index] = Shape.clearPointer(shape);

        uint256 child = uint16(uint256(shape) >> 160);
        uint256 end = child + uint16(uint256(shape) >> 176);
        for (; child < end; ++child) {
            _clear(shapes, child);
        }
    }
}
