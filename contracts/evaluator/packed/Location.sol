// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

using LocationLib for Location global;

/// @dev Memory pointer to a packed calldata location.
type Location is uint256;

/**
 * @title LocationLib - Stores packed calldata locations in memory by shape
 *        index.
 *
 * @dev   One 32-byte word per shape. A zero word means unset.
 *
 *        Entry layout (bits):
 *             94        1          1         40        40          40           40
 *        ┌──────────┬────────┬───────────┬─────────┬─────────┬────────────┬────────────┐
 *        │  unused  │ IS_SET │ IS_SLICED │  start  │   end   │ dataOffset │ dataLength │
 *        └──────────┴────────┴───────────┴─────────┴─────────┴────────────┴────────────┘
 *
 *        dataOffset and dataLength describe the original calldata in bytes.
 *
 *        The bounds of [start, end) are element indices for arrays and byte
 *        offsets relative to dataOffset for all other shapes.
 */
library LocationLib {
    uint256 private constant IS_SLICED = 1 << 160;
    uint256 private constant IS_SET = 1 << 161;
    uint256 private constant MASK_40 = (1 << 40) - 1;
    uint256 private constant START_END_MASK = ((1 << 80) - 1) << 80;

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

    /// @dev Stores `data` with range [0, end). Pass the element count for
    ///      arrays and `data.length` for all other shapes.
    function mstore(
        Location self,
        bytes calldata data,
        uint256 end
    ) internal pure {
        assembly {
            let region := or(shl(40, data.offset), data.length)
            mstore(self, or(IS_SET, or(shl(80, end), region)))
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

    /// @dev For unsliced arrays, `end` counts elements and `dataLength` counts
    ///      bytes. `Integrity` ensures only buffers can be sliced here.
    function asCalldata(
        Location self
    ) internal pure returns (bool found, bytes calldata data) {
        assembly {
            let word := mload(self)
            found := iszero(iszero(word))
            data.offset := and(shr(40, word), MASK_40)
            data.length := and(word, MASK_40)
            if and(word, IS_SLICED) {
                let start := and(shr(120, word), MASK_40)
                let end := and(shr(80, word), MASK_40)
                data.offset := add(data.offset, start)
                data.length := sub(end, start)
            }
        }
    }

    /**
     * @notice Returns the full encoded array and the absolute index of an
     *         element in the active slice.
     *
     * @dev    `relativeIndex` is the element's zero-based position within the
     *         active slice. The caller must ensure the array location is valid
     *         and the index is in bounds. Neither is checked here.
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
     * @dev `AbiScanner` stores the initial range as `[0, elementCount)` for
     *      arrays and `[0, byteLength)` for all other shapes. Slicing preserves
     *      these units, so `end - start` gives the active length for any shape.
     *
     *      Returns `(true, 0)` for an empty range and `(false, 0)` if unset.
     */
    function asLength(
        Location self
    ) internal pure returns (bool found, uint256 length) {
        assembly {
            let word := mload(self)
            found := iszero(iszero(word))
            let start := and(shr(120, word), MASK_40)
            let end := and(shr(80, word), MASK_40)
            length := sub(end, start)
        }
    }

    /**
     * @notice Returns the packed location of `self[start:end]`.
     * @dev    Both bounds are relative to the current start.
     *         Assumes `self` is set and `start <= end <= current length`.
     */
    function slice(
        Location self,
        uint256 start,
        uint256 end
    ) internal pure returns (bytes32 sliced) {
        assembly {
            let word := mload(self)
            let base := and(shr(120, word), MASK_40)
            let range := or(shl(120, add(base, start)), shl(80, add(base, end)))
            sliced := or(and(word, not(START_END_MASK)), or(IS_SLICED, range))
        }
    }
}
