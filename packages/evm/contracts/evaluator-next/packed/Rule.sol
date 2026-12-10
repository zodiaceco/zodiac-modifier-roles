// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operator} from "../EvaluatorTypes.sol";
import {Operand} from "./Operand.sol";

/// @dev Memory pointer to a packed rule entry.
type Rule is uint256;

using RuleLib for Rule global;

/**
 * @title RuleLib
 * @notice Reads rules from a packed condition.
 *
 * @dev `Packer` stores rules as 8-byte entries in breadth-first order. A
 *      rule's children are consecutive, `childOffset` entries ahead (0 for
 *      leaves). `operandStart` is the entry index in the operand section
 *      (0 when `operandCount == 0`).
 *
 *      Entry layout (bits):
 *         3        5            16            16            8             16
 *      ┌───────┬──────────┬────────────┬─────────────┬──────────────┬──────────────┐
 *      │ flags │ operator │ childCount │ childOffset │ operandCount │ operandStart │
 *      └───────┴──────────┴────────────┴─────────────┴──────────────┴──────────────┘
 *
 *      Flags (within the 3-bit field):
 *        0  SUBTREE_HAS_ALLOWANCE  subtree contains a `WithinAllowance` rule
 *        1  SUBTREE_HAS_CALL       subtree contains a `Call` rule
 */
library RuleLib {
    uint256 private constant STRIDE = 8;

    function next(Rule self) internal pure returns (Rule rule) {
        assembly {
            rule := add(self, STRIDE)
        }
    }

    function operator(Rule self) internal pure returns (Operator op) {
        assembly {
            op := and(shr(248, mload(self)), 0x1f)
        }
    }

    function firstChild(Rule self) internal pure returns (Rule child) {
        assembly {
            child := add(self, shl(3, and(shr(216, mload(self)), 0xffff)))
        }
    }

    function children(
        Rule self
    ) internal pure returns (Rule first, uint256 count) {
        assembly {
            let w := mload(self)
            first := add(self, shl(3, and(shr(216, w), 0xffff)))
            count := and(shr(232, w), 0xffff)
        }
    }

    function operands(
        Rule self,
        Operand base
    ) internal pure returns (Operand first, uint256 count) {
        assembly {
            let w := mload(self)
            count := byte(5, w)
            first := add(base, mul(and(shr(192, w), 0xffff), 3))
        }
    }
}
