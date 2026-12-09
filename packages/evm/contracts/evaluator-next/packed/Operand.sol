// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Interpretation, Source} from "../EvaluatorTypes.sol";

/// @dev Memory pointer to a packed operand entry.
type Operand is uint256;

using OperandLib for Operand global;

/**
 * @title OperandLib
 * @notice Reads operands from a packed condition.
 *
 * @dev `Packer` stores operands as 3-byte entries.
 *
 *      Operand entry layout:
 *           4               4               16
 *      ┌──────────┬────────────────┬──────────────────┐
 *      │  source  │ interpretation │  indexOrOffset   │
 *      └──────────┴────────────────┴──────────────────┘
 *
 *      The meaning of `indexOrOffset` depends on `source`:
 *        - `Calldata`, `Length`   shape index
 *        - `Literal`              byte offset in the literals section
 *        - `ReturnData`           word index
 *        - `Local`                slot index
 *        - `From`, `To`, `Value`  (unused)
 */
library OperandLib {
    uint256 private constant STRIDE = 3;

    /*//////////////////////////////////////////////////////////////
                               NAVIGATION
    //////////////////////////////////////////////////////////////*/

    function atIndex(
        Operand self,
        uint256 index
    ) internal pure returns (Operand op) {
        assembly {
            op := add(self, mul(index, STRIDE))
        }
    }

    function advance(
        Operand self,
        uint256 delta
    ) internal pure returns (Operand op) {
        assembly {
            op := add(self, mul(delta, STRIDE))
        }
    }

    function next(Operand self) internal pure returns (Operand op) {
        assembly {
            op := add(self, STRIDE)
        }
    }

    function pair(Operand self) internal pure returns (Operand a, Operand b) {
        assembly {
            a := self
            b := add(self, 3)
        }
    }

    function triple(
        Operand self
    ) internal pure returns (Operand a, Operand b, Operand c) {
        assembly {
            a := self
            b := add(self, 3)
            c := add(self, 6)
        }
    }

    /*//////////////////////////////////////////////////////////////
                                 FIELDS
    //////////////////////////////////////////////////////////////*/

    function source(Operand self) internal pure returns (Source src) {
        assembly {
            src := shr(252, mload(self))
        }
    }

    function interpretation(
        Operand self
    ) internal pure returns (Interpretation interp) {
        assembly {
            interp := and(shr(248, mload(self)), 0x0f)
        }
    }

    function indexOrOffset(Operand self) internal pure returns (uint256 index) {
        assembly {
            index := and(shr(232, mload(self)), 0xffff)
        }
    }
}
