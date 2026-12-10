// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding} from "../EvaluatorTypes.sol";

/// @dev Memory pointer to a packed shape entry.
type Shape is uint256;

using ShapeLib for Shape global;

/**
 * @title ShapeLib
 * @notice Reads shapes from a packed condition.
 *
 * @dev `Packer` stores shapes as 9-byte entries in breadth-first order. A
 *      shape's children are consecutive, `childOffset` entries ahead (0 for
 *      leaves).
 *
 *      Entry layout (bits):
 *          4        4            16           16           16           16
 *      ┌───────┬──────────┬──────────────┬───────────┬────────────┬─────────────┐
 *      │ flags │ encoding │ leadingBytes │ headWords │ childCount │ childOffset │
 *      └───────┴──────────┴──────────────┴───────────┴────────────┴─────────────┘
 *
 *      Flags (within the 4-bit field):
 *        0  IS_INLINE         `Word`, or `Tuple` with only inline children
 *        1  CAPTURED          referenced by a `Calldata` or `Length` operand
 *        2  SUBTREE_CAPTURED  this shape or a descendant is captured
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

    function advance(
        Shape self,
        uint256 delta
    ) internal pure returns (Shape shape) {
        assembly {
            shape := add(self, mul(delta, STRIDE))
        }
    }

    function next(Shape self) internal pure returns (Shape shape) {
        assembly {
            shape := add(self, STRIDE)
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

    /// @dev Prefix bytes skipped when scanning a single-child `Buffer`.
    function leadingBytes(Shape self) internal pure returns (uint256 bytes_) {
        assembly {
            bytes_ := and(shr(232, mload(self)), 0xffff)
        }
    }

    /// @dev Byte size of `self` in its parent's head (and its array stride)
    ///      when `IS_INLINE` is set, or 0 if dynamic. `headWords` is 1 for
    ///      `Word`/`Buffer`/`Array`, and the sum of inline widths plus 1 per
    ///      dynamic child for `Tuple`.
    function inlineSize(Shape self) internal pure returns (uint256 size) {
        assembly {
            let w := mload(self)
            // headWords * 32, times the IS_INLINE bit
            size := mul(and(shr(252, w), 1), shl(5, and(shr(216, w), 0xffff)))
        }
    }

    function childOffset(Shape self) internal pure returns (uint256 delta) {
        assembly {
            delta := and(shr(184, mload(self)), 0xffff)
        }
    }

    function children(
        Shape self
    ) internal pure returns (uint256 delta, uint256 count) {
        assembly {
            let w := mload(self)
            delta := and(shr(184, w), 0xffff)
            count := and(shr(200, w), 0xffff)
        }
    }
}
