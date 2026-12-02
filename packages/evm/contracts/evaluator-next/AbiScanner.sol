// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {AbiShape, Captures, Encoding, Span} from "./EvaluatorTypes.sol";
import {Spans} from "./Spans.sol";

/**
 * @title AbiScanner
 * @notice First evaluation pass: walks an `AbiShape` over calldata and records
 *         bounds-checked `Span`s and shape references by capture ID.
 *
 * @dev Requires canonical ABI layout for all calldata matching the shape:
 *      every node in bounds, tails in order and back to back, zero-padded
 *      `Buffer` tails, and no trailing bytes past a normal `Buffer`'s
 *      parameter `Tuple`. An opaque `Buffer`'s payload is not inspected.
 *
 *      A mismatch never reverts: it bubbles up to the nearest enclosing
 *      variant `Buffer` branch (or to the root if there is none) and clears
 *      every capture in that subtree to zero. At a variant branch, sibling
 *      branches still run; at the root, `scan` returns `ok = false`.
 *
 *      Captures at or below an `Array` element exist once per element, so
 *      `scanElement` fills them for one element at a time, into the same
 *      `captures`.
 *
 *      Assumes a well-formed shape (see `AbiShape`): nothing here checks it.
 */
library AbiScanner {
    /**
     * @notice Captures top-level slices in `data` assigned a capture ID by
     *         `shape`.
     * @param data         Calldata described by `shape`.
     * @param shape        Root shape node, a `Buffer`.
     * @param maxCaptureId Highest capture ID declared in `shape`.
     * @return captures    Captured spans and shape nodes indexed by capture ID
     *                     (0 = not captured). Unspecified when `ok` is false.
     * @return ok          True if `data` matches `shape`, false if malformed.
     */
    function scan(
        bytes calldata data,
        AbiShape memory shape,
        uint256 maxCaptureId
    ) internal pure returns (Captures memory captures, bool ok) {
        // One slot per capture ID; slot 0 stays unused
        uint256 slots = maxCaptureId + 1;
        captures = Captures(
            new Span[](slots),
            new AbiShape[](slots),
            new bytes32[](0)
        );
        return (captures, _buffer(data, shape, captures));
    }

    /**
     * @notice Captures element `index` (relative to the Array's active window)
     *         of a captured Array, overwriting what the previous element left:
     *         every capture at or below the element is cleared, then filled
     *         from this one.
     * @dev Only sound when `id` is a captured Array with a non-zero span and
     *      `index` is below `arrayElementCount`: the Array is then known to be
     *      canonical, so the element is found without checking again.
     * @param captures As returned by `scan`.
     * @param id       Capture ID of the Array.
     * @param index    Which element within the active window.
     */
    function scanElement(
        Captures memory captures,
        uint256 id,
        uint256 index
    ) internal pure {
        (bytes calldata body, uint256 arrayStartIndex, ) = Spans.unpack(
            captures.spans[id]
        );
        body = body[32:];
        index += arrayStartIndex;

        AbiShape memory element = captures.shapes[id].children[0];
        uint256 size = _inlineSize(element);

        // In place, or behind the offset in its head slot
        bytes calldata region = size > 0
            ? body[index * size:(index + 1) * size]
            : body[_word(body, index * 32):];

        _clear(element, captures.spans);
        _walk(region, element, captures);
    }

    // Every non-root ABI value occupies at least one word. A size of zero signals failure.

    /// @dev Walks any non-root shape node over `region`, verifying canonical
    ///      ABI layout, recording captures, and returning its canonical byte size.
    function _walk(
        bytes calldata region,
        AbiShape memory node,
        Captures memory captures
    ) private pure returns (uint256) {
        Encoding encoding = node.encoding;
        if (encoding == Encoding.Word) return _record(node, region, captures);
        if (encoding == Encoding.Tuple) return _tuple(region, node, captures);
        if (encoding == Encoding.Array) return _array(region, node, captures);

        // Buffer: | length | payload | zero padding to 32 bytes |
        if (region.length < 32) return 0;
        bytes calldata body = region[32:];
        uint256 length = _word(region, 0);
        if (length > body.length) return 0;
        uint256 padded = (length + 31) & ~uint256(31);
        if (padded > body.length || bytes32(body[length:padded]) != 0) return 0;
        return _buffer(body[:length], node, captures) ? 32 + padded : 0;
    }

    /// @dev Processes a Buffer's `payload` according to its form (opaque,
    ///      normal, or variant) and records the Buffer's own capture on success.
    function _buffer(
        bytes calldata payload,
        AbiShape memory node,
        Captures memory captures
    ) private pure returns (bool) {
        AbiShape[] memory children = node.children;

        if (children.length == 1) {
            if (node.leadingBytes >= payload.length) return false;
            bytes calldata params = payload[node.leadingBytes:];
            if (_tuple(params, children[0], captures) != params.length)
                return false;
        } else {
            // Variant: try each branch independently (empty loop when opaque)
            for (uint256 i; i < children.length; ++i) {
                if (!_buffer(payload, children[i], captures)) {
                    _clear(children[i], captures.spans);
                }
            }
        }

        _record(node, payload, captures);
        return true;
    }

    /// @dev Walks a Tuple (`| field heads | field tails |`) canonically.
    function _tuple(
        bytes calldata region,
        AbiShape memory node,
        Captures memory captures
    ) private pure returns (uint256) {
        AbiShape[] memory fields = node.children;
        uint256[] memory sizes = new uint256[](fields.length);

        uint256 cursor;
        for (uint256 i; i < fields.length; ++i) {
            uint256 size = _inlineSize(fields[i]);
            sizes[i] = size;
            cursor += size > 0 ? size : 32;
        }
        if (cursor > region.length) return 0;

        uint256 head;
        for (uint256 i; i < fields.length; ++i) {
            uint256 size = sizes[i];
            if (size > 0) {
                // The whole head fits, including this static field.
                _walk(region[head:head + size], fields[i], captures);
            } else {
                cursor = _tail(region, head, cursor, fields[i], captures);
                if (cursor == 0) return 0;
                size = 32;
            }
            head += size;
        }

        return _record(node, region[:cursor], captures);
    }

    /// @dev Walks an Array (`| count | element heads | element tails |`) canonically.
    function _array(
        bytes calldata region,
        AbiShape memory node,
        Captures memory captures
    ) private pure returns (uint256) {
        if (region.length < 32) return 0;
        bytes calldata body = region[32:];
        AbiShape memory element = node.children[0];
        uint256 size = _inlineSize(element);
        uint256 stride = size > 0 ? size : 32;
        uint256 count = _word(region, 0);
        if (count > body.length / stride) return 0;

        uint256 end = count * stride;
        if (size == 0) {
            for (uint256 i; i < count; ++i) {
                end = _tail(body, i * 32, end, element, captures);
                if (end == 0) return 0;
            }
        }
        return _record(node, region[:32 + end], captures);
    }

    /// @dev Verifies the offset at `head` matches `cursor`, walks `node` there,
    ///      and returns the cursor past its tail.
    function _tail(
        bytes calldata body,
        uint256 head,
        uint256 cursor,
        AbiShape memory node,
        Captures memory captures
    ) private pure returns (uint256) {
        if (_word(body, head) != cursor) return 0;
        uint256 size = _walk(body[cursor:], node, captures);
        return size == 0 ? 0 : cursor + size;
    }

    /// @dev Stores `span` and `node` in `captures` if `node` has a non-zero capture ID.
    function _record(
        AbiShape memory node,
        bytes calldata span,
        Captures memory captures
    ) private pure returns (uint256) {
        uint256 id = node.captureId;
        if (id != 0) {
            captures.spans[id] = node.encoding == Encoding.Array
                ? Spans.packArray(span, 0, _word(span, 0))
                : Spans.pack(span);
            captures.shapes[id] = node;
        }
        return span.length;
    }

    /// @dev Resets all captures at or below `node` to zero.
    function _clear(AbiShape memory node, Span[] memory captures) private pure {
        if (node.captureId != 0) captures[node.captureId] = Span.wrap(0);

        AbiShape[] memory children = node.children;
        for (uint256 i; i < children.length; ++i) {
            _clear(children[i], captures);
        }
    }

    /// @dev Returns the inline byte size of `node` in its parent's head, or 0
    ///      if dynamic (non-zero only for a `Word` or a static `Tuple`).
    function _inlineSize(
        AbiShape memory node
    ) private pure returns (uint256 result) {
        if (node.encoding == Encoding.Word) return 32;
        if (node.encoding != Encoding.Tuple) return 0;

        AbiShape[] memory fields = node.children;
        for (uint256 i; i < fields.length; ++i) {
            uint256 size = _inlineSize(fields[i]);
            if (size == 0) return 0;
            result += size;
        }
    }

    /// @dev Reads a 32-byte big-endian word from `data[start : start + 32]`.
    function _word(
        bytes calldata data,
        uint256 start
    ) private pure returns (uint256) {
        return uint256(bytes32(data[start:start + 32]));
    }
}
