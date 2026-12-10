// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

using LocationLib for Location global;

/// @dev Memory pointer to a packed calldata location.
type Location is uint256;

/**
 * @title LocationLib
 * @notice Stores packed calldata locations in memory by shape index.
 *
 * @dev Each 32-byte slot packs a calldata offset and length, from which a
 *      `bytes calldata` view can be reconstructed. A zero word means the slot
 *      is unset (never mapped from a Shape or failed mapping).
 *
 *      Array shapes have a slot that additionally stores the start element
 *      index and element count of the active range.
 *
 *      Slot layout:
 *            94         1         1             40                    40                  40              40
 *      ┌────────────┬────────┬──────────┬────────────────────┬───────────────────────┬───────────────┬──────────────┐
 *      │   unused   │ IS_SET │ IS_ARRAY │    startElement    │     elementCount      │  dataOffset   │  dataLength  │
 *      └────────────┴────────┴──────────┴────────────────────┴───────────────────────┴───────────────┴──────────────┘
 *                                       ◄──────────────── only Array ────────────────►◄───── calldata location ─────►
 *
 *      During `Slice`, the evaluator temporarily stores the narrowed byte
 *      location or element span in the slot. The child reads it transparently,
 *      and the evaluator restores the slot afterward.
 */
library LocationLib {
    uint256 private constant IS_ARRAY = 1 << 160;
    uint256 private constant IS_SET = 1 << 161;
    uint256 private constant MASK_40 = (1 << 40) - 1;

    function allocate(uint256 count) internal pure returns (Location self) {
        assembly {
            self := mload(0x40)
            let size := shl(5, count)
            mstore(0x40, add(self, size))
            calldatacopy(self, calldatasize(), size)
        }
    }

    /*//////////////////////////////////////////////////////////////
                               NAVIGATION
    //////////////////////////////////////////////////////////////*/

    function atIndex(
        Location self,
        uint256 index
    ) internal pure returns (Location loc) {
        assembly {
            loc := add(self, shl(5, index))
        }
    }

    function advance(
        Location self,
        uint256 delta
    ) internal pure returns (Location loc) {
        assembly {
            loc := add(self, shl(5, delta))
        }
    }

    function next(Location self) internal pure returns (Location loc) {
        assembly {
            loc := add(self, 0x20)
        }
    }

    /*//////////////////////////////////////////////////////////////
                                  PACK
    //////////////////////////////////////////////////////////////*/

    function pack(bytes calldata data) internal pure returns (bytes32 word) {
        assembly {
            word := or(IS_SET, or(shl(40, data.offset), data.length))
        }
    }

    function packArray(
        bytes calldata data,
        uint256 startElement,
        uint256 elementCount
    ) internal pure returns (bytes32 word) {
        assembly {
            word := or(
                or(IS_SET, IS_ARRAY),
                or(
                    or(shl(40, data.offset), data.length),
                    or(shl(120, startElement), shl(80, elementCount))
                )
            )
        }
    }

    /*//////////////////////////////////////////////////////////////
                                 WRITE
    //////////////////////////////////////////////////////////////*/

    function mstore(Location self, bytes32 word) internal pure {
        assembly {
            mstore(self, word)
        }
    }

    function mstore(Location self, bytes calldata data) internal pure {
        bytes32 word = pack(data);
        assembly {
            mstore(self, word)
        }
    }

    function mstoreAsArray(
        Location self,
        bytes calldata data,
        uint256 startElement,
        uint256 elementCount
    ) internal pure {
        bytes32 word = packArray(data, startElement, elementCount);
        assembly {
            mstore(self, word)
        }
    }

    /*//////////////////////////////////////////////////////////////
                                  READ
    //////////////////////////////////////////////////////////////*/

    function mload(Location self) internal pure returns (bytes32 word) {
        assembly {
            word := mload(self)
        }
    }

    function asCalldata(
        Location self
    ) internal pure returns (bool found, bytes calldata data) {
        assembly {
            let word := mload(self)
            found := iszero(iszero(word))
            data.length := and(word, MASK_40)
            data.offset := and(shr(40, word), MASK_40)
        }
    }

    function asArray(
        Location self
    )
        internal
        pure
        returns (
            bool found,
            bytes calldata data,
            uint256 startElement,
            uint256 elementCount
        )
    {
        assembly {
            let word := mload(self)
            found := iszero(iszero(and(word, IS_ARRAY)))
            data.length := and(word, MASK_40)
            data.offset := and(shr(40, word), MASK_40)
            elementCount := and(shr(80, word), MASK_40)
            startElement := and(shr(120, word), MASK_40)
        }
    }

    /**
     * @dev Returns the active length of `self` (`Array`: element count;
     *      `Buffer`/`Word`: byte length). `found` is false if unset.
     */
    function asLength(
        Location self
    ) internal pure returns (bool found, uint256 length) {
        assembly {
            let word := mload(self)
            found := iszero(iszero(word))
            switch iszero(and(word, IS_ARRAY))
            case 0 {
                length := and(shr(80, word), MASK_40)
            }
            default {
                length := and(word, MASK_40)
            }
        }
    }
}
