// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding} from "../interfaces/Encoding.sol";

import {Location} from "./pointers/Location.sol";
import {Shape} from "./pointers/Shape.sol";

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
     * @dev Validates `data` against the declared ABI shape and records
     *      capture locations.
     *
     *      Discard `locations` on failure; failed variant branches are
     *      cleared back to zero.
     */
    function scan(
        bytes calldata data,
        Shape shapes,
        Location locations
    ) internal pure returns (bool) {
        return _buffer(data, shapes, locations);
    }

    /// @dev Returns the encoded size in bytes, or zero if malformed.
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

    /// @dev Records captures only. The parent already checked the bounds.
    function _walkInline(
        bytes calldata data,
        Shape shape,
        Location location
    ) private pure {
        if (shape.hasSelfCapture()) location.mstore(data);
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
     * @dev Validates the payload of a `Buffer`. At the root, `data` is the
     *      full calldata. For ABI-encoded `bytes`, `_bytes` validates the
     *      length word and zero padding, then passes only the payload here.
     *
     *      0 children   Opaque. Accept the payload as-is.
     *      1 child      Normal. Skip `leadingBytes` without checking their
     *                   value, then decode the rest as a `Word` or `Tuple`.
     *      2+ children  Variant. Try each branch that has captures on the
     *                   same payload and clear its captures on mismatch.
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
            /**
             * Canonical ABI: the prefix must leave a nonempty payload.
             * A `Word` or `Tuple` occupies at least 32 bytes.
             */
            if (leadingBytes >= data.length) return false;
            bytes calldata region = data.slice(leadingBytes);

            uint256 inlineSize = child.inlineSize();
            if (inlineSize > 0) {
                // Canonical ABI: the inline child must fit exactly.
                if (region.length != inlineSize) return false;
                if (child.hasAnyCapture()) _walkInline(region, child, childLoc);
            } else if (_tuple(region, child, childLoc) != region.length) {
                /**
                 * Canonical ABI: the tuple must consume the entire remainder.
                 * Only a `Tuple` can be dynamic here under `Integrity`.
                 */
                return false;
            }
        } else {
            // 0 children (opaque): empty loop
            // 2+ children (variant): try each branch and clear mismatches
            for (uint256 i; i < count; ++i) {
                // Canonical ABI: clear captures for a malformed variant.
                if (child.hasAnyCapture() && !_buffer(data, child, childLoc)) {
                    _clear(child, childLoc);
                }
                child = child.next();
                childLoc = childLoc.next();
            }
        }

        if (shape.hasSelfCapture()) location.mstore(data);
        return true;
    }

    function _bytes(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        // Canonical ABI: `bytes` must start with a full length word.
        if (region.length < 32) return 0;
        uint256 length = region.wordAt(0);
        bytes calldata body = region.slice(32);

        /**
         * Canonical ABI: the declared payload must fit in the body.
         * Check before rounding to prevent `length + 31` from overflowing.
         */
        if (length > body.length) return 0;

        uint256 padded = (length + 31) & ~uint256(31);
        // Canonical ABI: padding to the next word must be present and zero.
        if (padded > body.length || bytes32(body.slice(length, padded)) != 0) {
            return 0;
        }

        // Canonical ABI: validate the payload without its padding.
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
        // Canonical ABI: the entire tuple head must fit in the region.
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
                // Canonical ABI: each field offset must point to `tail`.
                if (region.wordAt(head) != tail) return 0;

                uint256 size = _walkDynamic(
                    region.slice(tail),
                    field,
                    fieldLoc
                );
                // Canonical ABI: reject a malformed dynamic field.
                if (size == 0) return 0;

                tail += size;
                head += 32;
            }
            field = field.next();
            fieldLoc = fieldLoc.next();
        }

        if (shape.hasSelfCapture()) location.mstore(region.slice(0, tail));
        return tail;
    }

    function _array(
        bytes calldata region,
        Shape shape,
        Location location
    ) private pure returns (uint256) {
        // Canonical ABI: the array must start with a full count word.
        if (region.length < 32) return 0;

        uint256 count = region.wordAt(0);

        (Shape element, Location elementLoc, ) = shape.children(location);
        uint256 inlineSize = element.inlineSize();
        uint256 slotSize = inlineSize > 0 ? inlineSize : 32;

        /**
         * Canonical ABI: all element slots must fit after the count word.
         * Divide first to avoid overflowing `count * slotSize`.
         */
        if (count > (region.length - 32) / slotSize) return 0;

        uint256 tail = count * slotSize;
        if (inlineSize == 0) {
            bytes calldata body = region.slice(32);
            for (uint256 i; i < count; ++i) {
                // Canonical ABI: each element offset must point to `tail`.
                if (body.wordAt(i * 32) != tail) return 0;

                uint256 size = _walkDynamic(
                    body.slice(tail),
                    element,
                    elementLoc
                );
                // Canonical ABI: reject a malformed dynamic element.
                if (size == 0) return 0;

                tail += size;
            }
        }

        tail += 32;
        if (shape.hasSelfCapture()) {
            location.mstoreArray(region.slice(0, tail), count);
        }
        return tail;
    }

    /**
     * @dev Maps one array element into the shared iteration slots.
     *
     *      `scan` must have validated the array, and `relativeIndex` must be
     *      within the active slice. Overwrites any slots populated by the
     *      previous iteration.
     */
    function scanArrayElement(
        Shape shape,
        Location location,
        uint256 relativeIndex
    ) internal pure {
        if (!shape.hasInnerCapture()) return;

        // Array slices keep the full calldata region. Rules count from zero,
        // so `asArray` adds the slice start to get the real element index.
        (bytes calldata data, uint256 index) = location.asArray(relativeIndex);

        // Skip the leading element-count word
        bytes calldata body = data.slice(32);
        (Shape elementShape, Location elementLocation, ) = shape.children(
            location
        );
        uint256 inlineSize = elementShape.inlineSize();
        if (inlineSize > 0) {
            uint256 start = index * inlineSize;
            _walkInline(
                body.slice(start, start + inlineSize),
                elementShape,
                elementLocation
            );
        } else {
            uint256 start = body.wordAt(index * 32);
            _walkDynamic(body.slice(start), elementShape, elementLocation);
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
