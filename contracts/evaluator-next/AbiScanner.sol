// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding} from "./EvaluatorTypes.sol";
import {Location} from "./packed/Location.sol";
import {Shape} from "./packed/Shape.sol";

/**
 * @title AbiScanner
 * @notice Validates canonical ABI encoding of calldata against a shape
 *         definition and records its calldata locations.
 *
 * @dev Canonical rules: all nodes in bounds, tails contiguous and in field
 *      order, zero-padded `bytes` tails, and no trailing bytes past a normal
 *      `Buffer`'s child. Opaque `Buffer`s are unchecked.
 *
 *      Mismatches never revert: inside a variant `Buffer`, a failing branch
 *      has its subtree cleared and siblings still run; outside any variant,
 *      `scan` returns `false`.
 *
 *      Assumes a well-formed shape tree (`Integrity`, `Packer`).
 */
library AbiScanner {
    /**
     * @notice Validates `data` against `rootShape` and records its calldata
     *         locations into `locations`.
     *
     * @dev Returns `false` if `data` violates canonical ABI encoding outside
     *      a variant branch. `Array` element subtrees are validated here, but
     *      their locations are recorded per iteration by `scanArrayElement`.
     *
     * @param data      Calldata to validate and scan.
     * @param rootShape Root of the packed shape tree prepared by `Unpacker`.
     * @param locations Zero-initialized location table aligned with `rootShape`.
     * @return          `true` if `data` is canonically encoded for `rootShape`.
     */
    function scan(
        bytes calldata data,
        Shape rootShape,
        Location locations
    ) internal pure returns (bool) {
        return _buffer(data, rootShape, locations);
    }

    /**
     * @notice Records the calldata locations of `arrayShape`'s element subtree
     *         at `elementIndex` (relative to the active slice).
     *
     * @dev Shifts `elementIndex` by `startElement` into the full encoded array
     *      body. Assumes `arrayLocation` was already validated by `scan` and
     *      `elementIndex` is in bounds. Each call overwrites the shared
     *      element slots from the prior iteration.
     *
     * @param arrayShape    `Array` node in the packed shape tree.
     * @param arrayLocation Location slot for `arrayShape`, populated by `scan`
     *                      (and optionally narrowed by `Slice`).
     * @param elementIndex  Zero-based index within the active array slice.
     */
    function scanArrayElement(
        Shape arrayShape,
        Location arrayLocation,
        uint256 elementIndex
    ) internal pure {
        (, bytes calldata region, uint256 startElement, ) = arrayLocation
            .asArray();
        elementIndex += startElement;
        bytes calldata body = region[32:];
        {
            uint256 delta = arrayShape.childOffset();
            arrayShape = arrayShape.advance(delta);
            arrayLocation = arrayLocation.advance(delta);
        }
        uint256 size = arrayShape.inlineSize();

        uint256 start =
            size > 0
                ? elementIndex * size
                : uint256(bytes32(body[elementIndex * 32:]));
        _walk(body[start:], arrayShape, arrayLocation);
    }

    function _walk(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        Encoding encoding = shape.encoding();
        if (encoding == Encoding.Word) return _word(region, location);
        if (encoding == Encoding.Buffer) return _bytes(region, shape, location);
        if (encoding == Encoding.Tuple) return _tuple(region, shape, location);
        return _array(region, shape, location);
    }

    function _word(
        bytes calldata region,
        Location location
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;

        location.mstore(region[:32]);
        return 32;
    }

    function _bytes(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;
        uint256 length = uint256(bytes32(region));
        bytes calldata body = region[32:];
        // Bounds check before rounding prevents `length + 31` overflow
        if (length > body.length) return 0;

        // The padded data must fit, and the padding must be zero
        uint256 padded = (length + 31) & ~uint256(31);
        if (padded > body.length || bytes32(body[length:padded]) != 0) return 0;

        return _buffer(body[:length], shape, location) ? 32 + padded : 0;
    }

    // Validates a Buffer's exact `data` and writes its calldata location:
    //   0 children   opaque:  just some bytes
    //   1 child      normal:  `leadingBytes`, then a Tuple or Word covering the rest
    //   2+ children  variant: each child Buffer tried on `data` (mismatches cleared)
    function _buffer(
        bytes calldata data,
        Shape shape,
        Location location
    ) private pure returns (bool) {
        (uint256 delta, uint256 count) = shape.children();

        if (count == 1) {
            uint256 leadingBytes = shape.leadingBytes();
            // `>=` because a Tuple or Word is always at least 32 bytes
            if (leadingBytes >= data.length) return false;
            bytes calldata params = data[leadingBytes:];
            if (
                _walk(params, shape.advance(delta), location.advance(delta)) !=
                params.length
            ) {
                return false;
            }
        } else {
            Shape childShape = shape.advance(delta);
            Location childLoc = location.advance(delta);
            for (uint256 i; i < count; ++i) {
                if (!_buffer(data, childShape, childLoc)) {
                    _clear(childShape, childLoc);
                }
                childShape = childShape.next();
                childLoc = childLoc.next();
            }
        }

        location.mstore(data);
        return true;
    }

    function _tuple(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        (uint256 delta, uint256 count) = shape.children();

        uint256 cursor;
        Shape child = shape.advance(delta);
        for (uint256 i; i < count; ++i) {
            uint256 size = child.inlineSize();
            cursor += size > 0 ? size : 32;
            child = child.next();
        }
        if (cursor > region.length) return 0;

        uint256 head;
        child = shape.advance(delta);
        Location childLoc = location.advance(delta);
        for (uint256 i; i < count; ++i) {
            uint256 size = child.inlineSize();
            if (size > 0) {
                bytes calldata field = region[head:head + size];
                if (_walk(field, child, childLoc) == 0) return 0;
            } else {
                cursor = _tail(region, head, cursor, child, childLoc);
                if (cursor == 0) return 0;
                size = 32;
            }
            head += size;
            child = child.next();
            childLoc = childLoc.next();
        }

        location.mstore(region[:cursor]);
        return cursor;
    }

    function _array(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;
        uint256 count = uint256(bytes32(region));
        bytes calldata body = region[32:];

        uint256 delta = shape.childOffset();
        Shape element = shape.advance(delta);
        uint256 size = element.inlineSize();
        uint256 stride = size > 0 ? size : 32;
        if (count > body.length / stride) return 0;

        uint256 end = count * stride;
        if (size == 0) {
            Location elementLoc = location.advance(delta);
            for (uint256 i; i < count; ++i) {
                end = _tail(body, i * 32, end, element, elementLoc);
                if (end == 0) return 0;
            }
        }

        region = region[:32 + end];
        location.mstoreAsArray(region, 0, count);
        return region.length;
    }

    // `offset == cursor` enforces contiguous, in-order tails.
    function _tail(
        bytes calldata body,
        uint256 head,
        uint256 cursor,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        if (uint256(bytes32(body[head:])) != cursor) return 0;

        uint256 size = _walk(body[cursor:], shape, location);
        return size == 0 ? 0 : cursor + size;
    }

    function _clear(Shape shape, Location location) private pure {
        location.mstore(bytes32(0));

        (uint256 delta, uint256 count) = shape.children();
        Shape childShape = shape.advance(delta);
        Location childLocation = location.advance(delta);
        for (uint256 i; i < count; ++i) {
            _clear(childShape, childLocation);
            childShape = childShape.next();
            childLocation = childLocation.next();
        }
    }
}
