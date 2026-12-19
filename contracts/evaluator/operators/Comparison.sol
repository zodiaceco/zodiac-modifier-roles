// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operand} from "../pointers/Operand.sol";
import {Rule} from "../pointers/Rule.sol";

import {
    Captures,
    Context,
    Interpretation,
    Operator,
    Status
} from "../EvaluatorTypes.sol";

/**
 * @title Comparison - Tests equality, inequality, and ordering.
 *
 * @dev   Operand layout:
 *        [ left, right ]
 *          └─── 2 ───┘
 *
 *        Returns `Malformed` if either operand cannot be read.
 *        `Integrity` ensures both operands share one `Interpretation` and
 *        allows `Raw` only for `Equal` and `NotEqual`.
 */
library Comparison {
    function evaluate(
        Rule rule,
        Context memory ctx
    ) internal pure returns (Status) {
        Operator operator = rule.operator();
        (Operand operands, ) = rule.operands(ctx.operands);
        Captures memory captures = ctx.captures;

        (Operand left, Operand right) = (operands, operands.next());

        /*
         * Operands are just bytes. `Interpretation` says how to compare them:
         *
         *   Raw   as they are: same `keccak256`
         *   Uint  as an unsigned integer
         *   Int   as a signed integer
         *
         * A `Uint` or `Int` operand is 1..32 bytes, widened to a full word:
         *
         *   Uint  zero-padded on the left       (`SHR`)
         *   Int   sign-extended from its MSB    (`SAR`)
         */
        Interpretation i = left.interpretation();
        if (i == Interpretation.Raw) {
            (bool xOk, bytes memory x) = left.asBytes(captures);
            (bool yOk, bytes memory y) = right.asBytes(captures);
            if (!xOk || !yOk) return Status.Malformed;

            return _equality(operator, keccak256(x) == keccak256(y));
        }

        (bool aOk, bytes32 a) = left.asWord(captures);
        (bool bOk, bytes32 b) = right.asWord(captures);
        if (!aOk || !bOk) return Status.Malformed;

        if (operator == Operator.Equal || operator == Operator.NotEqual) {
            return _equality(operator, a == b);
        }

        bool signed = i == Interpretation.Int;
        if (operator == Operator.GreaterThan) {
            return
                (signed ? int256(uint256(a)) > int256(uint256(b)) : a > b)
                    ? Status.Ok
                    : Status.NotGreaterThan;
        }
        return
            (signed ? int256(uint256(a)) < int256(uint256(b)) : a < b)
                ? Status.Ok
                : Status.NotLessThan;
    }

    function _equality(
        Operator operator,
        bool isEqual
    ) private pure returns (Status) {
        return
            operator == Operator.NotEqual
                ? (isEqual ? Status.Equal : Status.Ok)
                : (isEqual ? Status.Ok : Status.NotEqual);
    }
}
