// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operand} from "./Operand.sol";

import {Operator} from "../EvaluatorTypes.sol";

// Memory pointer to a rule entry in the packed condition.
type Rule is uint256;

using RuleLib for Rule global;

/**
 * @title RuleLib - Reads rules from a packed condition.
 *
 * @dev   Entry layout (bits)
 *             8           16            16            8              16
 *        ┌──────────┬────────────┬─────────────┬──────────────┬──────────────┐
 *        │ operator │ childCount │ childOffset │ operandCount │ operandStart │
 *        └──────────┴────────────┴─────────────┴──────────────┴──────────────┘
 *
 *        `operandStart` is the index of the first operand in the operand
 *        section, or zero when `operandCount` is zero.
 */
library RuleLib {
    uint256 private constant ENTRY_BYTES = 8;

    /*//////////////////////////////////////////////////////////////
                               NAVIGATION
    //////////////////////////////////////////////////////////////*/

    function next(Rule self) internal pure returns (Rule rule) {
        assembly {
            rule := add(self, ENTRY_BYTES)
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

    /*//////////////////////////////////////////////////////////////
                                 FIELDS
    //////////////////////////////////////////////////////////////*/

    function operator(Rule self) internal pure returns (Operator op) {
        assembly {
            op := shr(248, mload(self))
        }
    }
}
