// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operand} from "../pointers/Operand.sol";
import {Rule} from "../pointers/Rule.sol";

import {Captures, Context, Status} from "../EvaluatorTypes.sol";

/**
 * @title Bitmask - Checks `(value & mask) == expected` across all bytes.
 *
 * @dev   Operand layout:
 *        [ value, mask, expected ]
 *          └──────── 3 ────────┘
 *
 *        All three operands must share the same non-zero byte length.
 *        Otherwise the result is `Malformed`.
 */
library Bitmask {
    function evaluate(
        Rule rule,
        Context memory ctx
    ) internal pure returns (Status) {
        Captures memory captures = ctx.captures;
        (Operand operands, ) = rule.operands(ctx.operands);

        (bool vOk, bytes memory v) = operands.asBytes(captures);
        (bool mOk, bytes memory m) = operands.atIndex(1).asBytes(captures);
        (bool eOk, bytes memory e) = operands.atIndex(2).asBytes(captures);
        if (!vOk || !mOk || !eOk) return Status.Malformed;

        if (v.length == 0 || v.length != m.length || v.length != e.length) {
            return Status.Malformed;
        }

        /*
         * Compare 32 bytes at a time. The last read starts 32 bytes before
         * the payload ends, so any overlap has already passed the check.
         * For payloads shorter than 32 bytes, the read extends into the
         * length prefix. All three lengths match, so (x & x) == x.
         */
        uint256 length = v.length;
        for (uint256 end = 32; ; end += 32) {
            if (end > length) end = length;

            bytes32 valueWord;
            bytes32 maskWord;
            bytes32 expectedWord;
            assembly {
                valueWord := mload(add(v, end))
                maskWord := mload(add(m, end))
                expectedWord := mload(add(e, end))
            }

            if ((valueWord & maskWord) != expectedWord) {
                return Status.BitmaskViolation;
            }
            if (end == length) break;
        }
        return Status.Ok;
    }
}
