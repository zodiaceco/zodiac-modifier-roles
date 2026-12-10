// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

using LiteralLib for Literal global;

/// @dev Memory pointer to the literals section of a packed condition buffer.
type Literal is uint256;

/**
 * @title LiteralLib
 * @notice Reads literals from a packed condition.
 *
 * @dev Entry layout (widths in bits):
 *           16            N × 8
 *      ┌──────────┬───────────────────┐
 *      │  length  │       data        │
 *      └──────────┴───────────────────┘
 */
library LiteralLib {
    function mload(
        Literal self,
        uint256 offset
    ) internal pure returns (bytes memory out) {
        assembly {
            let entry := add(self, offset)
            let len := shr(240, mload(entry))
            if len {
                out := mload(0x40)
                mstore(out, len)
                let dst := add(out, 0x20)
                mstore(add(dst, and(len, not(0x1f))), 0)
                mcopy(dst, add(entry, 2), len)
                mstore(0x40, add(dst, and(add(len, 0x1f), not(0x1f))))
            }
        }
    }

    /// @dev Reads the literal at `offset` in place, without copying: its
    ///      first 32 bytes (left-aligned, zeroed past `length`) and its byte
    ///      length.
    function peek(
        Literal self,
        uint256 offset
    ) internal pure returns (bytes32 head, uint256 length) {
        assembly {
            let entry := add(self, offset)
            length := shr(240, mload(entry))
            head := mload(add(entry, 2))
            if lt(length, 0x20) {
                // keep the top `length` bytes
                head := and(head, not(shr(shl(3, length), not(0))))
            }
        }
    }
}
