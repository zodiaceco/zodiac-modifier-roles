// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Location} from "./pointers/Location.sol";
import {Shape} from "./pointers/Shape.sol";

import {Encoding} from "./EvaluatorTypes.sol";

/**
 * @title AbiScanner - Validates canonical ABI encoding against a shape tree and
 *        records `Location` slots for captured shapes.
 *
 * @dev   Canonical encoding means all nodes fit in bounds, tails are contiguous
 *        and in order, `bytes` padding is zero, and normal `Buffer`s have no
 *        trailing bytes. Malformed calldata never reverts.
 *
 *        Inline subtrees (`Word`, static `Tuple`) are bounded once by their
 *        parent and walked only for captures. Dynamic subtrees (`Buffer`,
 *        `Array`, dynamic `Tuple`) are validated in full and return their byte
 *        size.
 *
 *        Only captured shapes are written to `Location`, uncaptured slots
 *        remain zero. `Array` elements are validated during `scan` and mapped
 *        per iteration by `scanArrayElement`.
 *
 *        Assumes a well-formed shape tree (`Integrity`, `Packer`).
 */
library AbiScanner {
    using UncheckedCalldata for bytes;

    /**
     * @notice Validates `data` against the declared abi shape and records
     *         capture locations.
     *
     * @dev    Discard `locations` on failure; failed variant branches are
     *         cleared back to zero.
     */
    function scan(
        bytes calldata data,
        Shape rootShape,
        Location locations
    ) internal pure returns (bool) {
        return _buffer(data, rootShape, locations);
    }

    function _walkDynamic(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        Encoding encoding = shape.encoding();
        if (encoding == Encoding.Buffer) return _bytes(region, shape, location);
        if (encoding == Encoding.Tuple) return _tuple(region, shape, location);
        return _array(region, shape, location);
    }

    /**
     * @dev Parent already checked bounds; just traverse and capture.
     */
    function _walkInline(
        bytes calldata data,
        Shape shape,
        Location location
    ) private pure {
        if (shape.hasSelfCapture()) location.mstore(data, data.length);
        if (!shape.hasInnerCapture()) return;

        (Shape field, Location fieldLoc, uint256 count) = shape.children(
            location
        );
        uint256 start;
        for (uint256 i; i < count; ++i) {
            uint256 end = start + field.headSize();
            if (field.hasAnyCapture()) {
                _walkInline(data.slice(start, end), field, fieldLoc);
            }
            start = end;
            field = field.next();
            fieldLoc = fieldLoc.next();
        }
    }

    /**
     * @dev Validates a `Buffer`'s exact `data` and records its location if
     *      captured:
     *        0 children   opaque:  unchecked raw bytes
     *        1 child      normal:  `leadingBytes`, then a `Word` or `Tuple`
     *                              covering the exact remainder
     *        2+ children  variant: each captured branch tried on `data`, with
     *                              mismatches cleared
     */
    function _buffer(
        bytes calldata data,
        Shape shape,
        Location location
    ) private pure returns (bool) {
        (Shape child, Location childLoc, uint256 count) = shape.children(
            location
        );

        if (count == 1) {
            uint256 leadingBytes = shape.leadingBytes();
            // `>=` because a Tuple or Word is always at least 32 bytes
            if (leadingBytes >= data.length) return false;
            bytes calldata region = data.slice(leadingBytes);
            uint256 inlineSize = child.inlineSize();
            if (inlineSize > 0) {
                if (region.length != inlineSize) return false;
                if (child.hasAnyCapture()) _walkInline(region, child, childLoc);
            } else if (_tuple(region, child, childLoc) != region.length) {
                // `Integrity` restricts a normal Buffer's child to Word
                // (always inline) or Tuple, so `inlineSize == 0` is a Tuple.
                return false;
            }
        } else {
            // 0 children (opaque): empty loop
            // 2+ children (variant): try each branch and clear mismatches
            for (uint256 i; i < count; ++i) {
                if (child.hasAnyCapture() && !_buffer(data, child, childLoc)) {
                    _clear(child, childLoc);
                }
                child = child.next();
                childLoc = childLoc.next();
            }
        }

        if (shape.hasSelfCapture()) location.mstore(data, data.length);
        return true;
    }

    function _bytes(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;
        uint256 length = region.wordAt(0);
        bytes calldata body = region.slice(32);
        // Bounds check before rounding prevents `length + 31` overflow
        if (length > body.length) return 0;

        // The padded payload must fit, and any trailing padding must be zero
        uint256 padded = (length + 31) & ~uint256(31);
        if (padded > body.length || bytes32(body.slice(length, padded)) != 0) {
            return 0;
        }

        return
            _buffer(body.slice(0, length), shape, location) ? 32 + padded : 0;
    }

    function _tuple(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        uint256 head;
        uint256 tail = shape.headSize();
        if (tail > region.length) return 0;

        (Shape field, Location fieldLoc, uint256 count) = shape.children(
            location
        );
        for (uint256 i; i < count; ++i) {
            uint256 inlineSize = field.inlineSize();
            if (inlineSize > 0) {
                if (field.hasAnyCapture()) {
                    _walkInline(
                        region.slice(head, head + inlineSize),
                        field,
                        fieldLoc
                    );
                }
                head += inlineSize;
            } else {
                // Canonical encoding: offset must point directly to `tail`
                if (region.wordAt(head) != tail) return 0;

                uint256 size = _walkDynamic(
                    region.slice(tail),
                    field,
                    fieldLoc
                );
                if (size == 0) return 0;

                tail += size;
                head += 32;
            }
            field = field.next();
            fieldLoc = fieldLoc.next();
        }

        if (shape.hasSelfCapture()) {
            location.mstore(region.slice(0, tail), tail);
        }
        return tail;
    }

    function _array(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;

        uint256 count = region.wordAt(0);
        bytes calldata body = region.slice(32);

        (Shape element, Location elementLoc, ) = shape.children(location);
        uint256 inlineSize = element.inlineSize();
        uint256 slotSize = inlineSize > 0 ? inlineSize : 32;

        // Bounds check via division prevents `count * slotSize` overflow
        if (count > body.length / slotSize) return 0;

        uint256 tail = count * slotSize;
        if (inlineSize == 0) {
            for (uint256 i; i < count; ++i) {
                // Canonical encoding: offset must point directly to `tail`
                if (body.wordAt(i * 32) != tail) return 0;

                uint256 size = _walkDynamic(
                    body.slice(tail),
                    element,
                    elementLoc
                );
                if (size == 0) return 0;

                tail += size;
            }
        }

        tail += 32;
        if (shape.hasSelfCapture()) {
            region = region.slice(0, tail);
            location.mstore(region, count);
        }
        return tail;
    }

    /**
     * @notice Maps one array element into the shared iteration slots.
     *
     * @dev    `scan` must have validated the array, and `relativeIndex` must be
     *         within the active slice. Overwrites any slots populated by the
     *         previous iteration.
     */
    function scanArrayElement(
        Shape arrayShape,
        Location arrayLocation,
        uint256 relativeIndex
    ) internal pure {
        if (!arrayShape.hasInnerCapture()) return;

        // Array slices keep the full calldata region. Rules count from
        // zero, so add the slice start to get the real element index.
        (bytes calldata data, uint256 index) = arrayLocation.asArray(
            relativeIndex
        );

        // Skip the leading element-count word
        bytes calldata body = data.slice(32);
        (Shape element, Location elementLoc, ) = arrayShape.children(
            arrayLocation
        );
        uint256 inlineSize = element.inlineSize();
        if (inlineSize > 0) {
            uint256 start = index * inlineSize;
            _walkInline(
                body.slice(start, start + inlineSize),
                element,
                elementLoc
            );
        } else {
            uint256 start = body.wordAt(index * 32);
            _walkDynamic(body.slice(start), element, elementLoc);
        }
    }

    function _clear(Shape shape, Location location) private pure {
        if (shape.hasSelfCapture()) location.mstore(bytes32(0));
        if (!shape.hasInnerCapture()) return;

        (Shape child, Location childLoc, uint256 count) = shape.children(
            location
        );
        for (uint256 i; i < count; ++i) {
            if (child.hasAnyCapture()) _clear(child, childLoc);
            child = child.next();
            childLoc = childLoc.next();
        }
    }
}

/**
 * @title UncheckedCalldata - Reads words and slices calldata without copying.
 *
 * @dev   All operations are unchecked. Callers must establish bounds within
 *        the supplied view before reading or slicing it.
 */
library UncheckedCalldata {
    /// @dev `self[start:end]`
    function slice(
        bytes calldata self,
        uint256 start,
        uint256 end
    ) internal pure returns (bytes calldata out) {
        assembly {
            out.offset := add(self.offset, start)
            out.length := sub(end, start)
        }
    }

    /// @dev `self[start:]`
    function slice(
        bytes calldata self,
        uint256 start
    ) internal pure returns (bytes calldata out) {
        assembly {
            out.offset := add(self.offset, start)
            out.length := sub(self.length, start)
        }
    }

    /// @dev Reads 32 bytes at `offset`
    function wordAt(
        bytes calldata self,
        uint256 offset
    ) internal pure returns (uint256 word) {
        assembly {
            word := calldataload(add(self.offset, offset))
        }
    }
}
