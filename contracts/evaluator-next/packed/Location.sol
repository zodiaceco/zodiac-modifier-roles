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
 * @dev One 32-byte word per shape; a zero word means unset.
 *
 *      Entry layout (bits):
 *            94         1         1             40                    40                  40              40
 *      ┌────────────┬────────┬──────────┬────────────────────┬───────────────────────┬───────────────┬──────────────┐
 *      │   unused   │ IS_SET │ IS_ARRAY │    startElement    │     elementCount      │  dataOffset   │  dataLength  │
 *      └────────────┴────────┴──────────┴────────────────────┴───────────────────────┴───────────────┴──────────────┘
 *                                       ◄──────────────── only Array ────────────────►◄───── calldata location ─────►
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

    function next(Location self) internal pure returns (Location loc) {
        assembly {
            loc := add(self, 0x20)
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
        assembly {
            mstore(self, or(IS_SET, or(shl(40, data.offset), data.length)))
        }
    }

    /// @dev Stores `data` as an unsliced array (`startElement == 0`).
    function mstoreAsArray(
        Location self,
        bytes calldata data,
        uint256 elementCount
    ) internal pure {
        assembly {
            let region := or(shl(40, data.offset), data.length)
            mstore(
                self,
                or(or(IS_SET, IS_ARRAY), or(shl(80, elementCount), region))
            )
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

    /**
     * @notice Returns the full encoded array and the absolute index of an
     *         element in the active slice.
     *
     * @dev `Slice` changes the stored start and count but keeps the original
     *      array bytes. `relativeIndex` is the element's zero-based position
     *      within the active slice. The caller must ensure the array location
     *      is valid and the index is in bounds. Neither is checked here.
     */
    function asArray(
        Location self,
        uint256 relativeIndex
    ) internal pure returns (bytes calldata data, uint256 index) {
        assembly {
            let word := mload(self)
            data.length := and(word, MASK_40)
            data.offset := and(shr(40, word), MASK_40)
            index := add(and(shr(120, word), MASK_40), relativeIndex)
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

    /**
     * @notice Returns the packed location of `self[start:end]`.
     * @dev Indices count elements for arrays and bytes otherwise.
     *      Assumes `self` is set and `start <= end <= current length`.
     */
    function slice(
        Location self,
        uint256 start,
        uint256 end
    ) internal pure returns (bytes32 sliced) {
        assembly {
            let word := mload(self)
            switch iszero(and(word, IS_ARRAY))
            case 0 {
                // Advance startElement and replace elementCount.
                let shifted := add(word, shl(120, start))
                let cleared := and(shifted, not(shl(80, MASK_40)))
                sliced := or(cleared, shl(80, sub(end, start)))
            }
            default {
                // Advance dataOffset and replace dataLength.
                let shifted := add(word, shl(40, start))
                let cleared := and(shifted, not(MASK_40))
                sliced := or(cleared, sub(end, start))
            }
        }
    }
}
