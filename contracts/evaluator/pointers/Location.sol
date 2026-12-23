// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

// Memory pointer to a slot in the calldata location table.
type Location is uint256;

using LocationLib for Location global;

/**
 * @title LocationLib - Stores calldata locations by shape index.
 *
 * @dev   Entry layout (bits)
 *            94       1          1         40      40        40           40
 *        ┌────────┬────────┬───────────┬───────┬───────┬────────────┬────────────┐
 *        │ unused │ IS_SET │ IS_SLICED │ start │  end  │ dataOffset │ dataLength │
 *        └────────┴────────┴───────────┴───────┴───────┴────────────┴────────────┘
 *
 *        `dataOffset` and `dataLength` describe the original calldata in
 *        bytes. The active range `[start, end)` uses element indices for
 *        arrays and byte offsets from `dataOffset` for all other shapes.
 */
library LocationLib {
    uint256 private constant IS_SLICED = 1 << 160;
    uint256 private constant IS_SET = 1 << 161;
    uint256 private constant MASK_40 = (1 << 40) - 1;
    uint256 private constant START_END_MASK = ((1 << 80) - 1) << 80;

    /// @dev Allocates a table of `count` unset locations.
    function allocate(uint256 count) internal pure returns (Location self) {
        assembly {
            self := mload(0x40)
            let size := shl(5, count)
            mstore(0x40, add(self, size))
            // Copying from past the end of calldata writes zeros.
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

    /// @dev Stores a word, buffer, or tuple with its full byte range.
    function mstore(Location self, bytes calldata data) internal pure {
        assembly {
            let region := or(shl(40, data.offset), data.length)
            mstore(self, or(IS_SET, or(shl(80, data.length), region)))
        }
    }

    /// @dev Stores the full array encoding with element range `[0, count)`.
    function mstoreArray(
        Location self,
        bytes calldata data,
        uint256 count
    ) internal pure {
        assembly {
            let region := or(shl(40, data.offset), data.length)
            mstore(self, or(IS_SET, or(shl(80, count), region)))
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

    /// @dev Returns the active bytes, or `false` if unset. For arrays,
    ///      `Integrity` ensures this reads the full, unsliced encoding.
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
     * @dev Returns the full encoded array and the absolute element index.
     *
     *      `relativeIndex` is zero-based within the active slice. Assumes
     *      the array location is set and the index is in bounds.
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
     * @dev Returns the active length in elements for arrays and bytes for
     *      all other shapes.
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

    /// @dev Returns the packed word for `self[start:end]` without writing it.
    ///      Both bounds are relative to the current start. Assumes `self` is
    ///      set and `start <= end <= current length`.
    function packSlice(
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
