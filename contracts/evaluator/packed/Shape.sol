// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding} from "../EvaluatorTypes.sol";
import {Location} from "./Location.sol";

/// @dev Memory pointer to a packed shape entry.
type Shape is uint256;

using ShapeLib for Shape global;

/**
 * @title ShapeLib - Reads shapes from a packed condition.
 *
 * @dev   `Packer` stores shapes as 9-byte entries in breadth-first order.
 *        Children are contiguous at relative offset `childOffset` (0 for
 *        leaves).
 *
 *        Entry layout (bits):
 *            4        4            16           16           16           16
 *        ┌───────┬──────────┬──────────────┬───────────┬────────────┬─────────────┐
 *        │ flags │ encoding │ leadingBytes │ headWords │ childCount │ childOffset │
 *        └───────┴──────────┴──────────────┴───────────┴────────────┴─────────────┘
 *
 *        Flags: 0 IS_INLINE, 1 IS_CAPTURED, 2 HAS_CAPTURED_DESCENDANT
 */
library ShapeLib {
    uint256 private constant STRIDE = 9;

    /*//////////////////////////////////////////////////////////////
                               NAVIGATION
    //////////////////////////////////////////////////////////////*/

    function atIndex(
        Shape self,
        uint256 index
    ) internal pure returns (Shape shape) {
        assembly {
            shape := add(self, mul(index, STRIDE))
        }
    }

    function next(Shape self) internal pure returns (Shape shape) {
        assembly {
            shape := add(self, STRIDE)
        }
    }

    /// @dev Returns the first child, its location slot, and the child count.
    ///      Both tables use the same relative offset in entries.
    function children(
        Shape self,
        Location location
    ) internal pure returns (Shape child, Location childLoc, uint256 count) {
        assembly {
            let word := mload(self)
            let offset := and(shr(184, word), 0xffff)
            count := and(shr(200, word), 0xffff)
            child := add(self, mul(offset, STRIDE))
            childLoc := add(location, shl(5, offset))
        }
    }

    /*//////////////////////////////////////////////////////////////
                                 FIELDS
    //////////////////////////////////////////////////////////////*/

    function encoding(Shape self) internal pure returns (Encoding enc) {
        assembly {
            enc := and(shr(248, mload(self)), 0x0f)
        }
    }

    /// @dev True if `self` is captured.
    function hasSelfCapture(Shape self) internal pure returns (bool result) {
        assembly {
            result := and(shr(253, mload(self)), 1)
        }
    }

    /// @dev True if any descendant of `self` is captured.
    function hasInnerCapture(Shape self) internal pure returns (bool result) {
        assembly {
            result := and(shr(254, mload(self)), 1)
        }
    }

    /// @dev True if `self` or any descendant is captured.
    function hasAnyCapture(Shape self) internal pure returns (bool result) {
        assembly {
            result := iszero(iszero(and(shr(253, mload(self)), 3)))
        }
    }

    /// @dev Prefix bytes skipped when scanning a single-child `Buffer`.
    function leadingBytes(Shape self) internal pure returns (uint256 bytes_) {
        assembly {
            bytes_ := and(shr(232, mload(self)), 0xffff)
        }
    }

    /// @dev `IS_INLINE * headWords * 32`: the bytes `self` takes in place, as
    ///      a tuple field or an array element. 0 if dynamic.
    function inlineSize(Shape self) internal pure returns (uint256 size) {
        assembly {
            let w := mload(self)
            // IS_INLINE bit (0 or 1) * (headWords << 5)
            size := mul(and(shr(252, w), 1), shl(5, and(shr(216, w), 0xffff)))
        }
    }

    /// @dev `headWords * 32`: the bytes of `self`'s head.
    function headSize(Shape self) internal pure returns (uint256 size) {
        assembly {
            size := shl(5, and(shr(216, mload(self)), 0xffff))
        }
    }
}
