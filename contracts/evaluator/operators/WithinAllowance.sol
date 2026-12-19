// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {IRolesCore} from "../interfaces/IRolesCore.sol";

import {Units} from "../Units.sol";
import {Operand} from "../pointers/Operand.sol";
import {Rule} from "../pointers/Rule.sol";

import {Captures, Consumption, Context, Status} from "../EvaluatorTypes.sol";

/**
 * @title WithinAllowance - Checks an amount against an allowance's balance and
 *        records the spend.
 *
 * @dev   The amount can be converted to the balance's unit: scaled to the
 *        balance's decimals, then optionally priced using an `IPricing`
 *        adapter.
 *
 *        Operand layout:
 *                                  (optional)                (optional)
 *        [ key, amount | inputDecimals, balanceDecimals | adapter, params ]
 *          └─── 2 ───┘
 *          └─────────────────── 4 ────────────────────┘
 *          └──────────────────────────── 6 ─────────────────────────────┘
 *
 *        Consumptions are tracked copy-on-write so failed `Or` / `Some`
 *        branches roll back without leaking spends.
 *
 *        Scaling and pricing round up so dust cannot bypass an allowance.
 */
library WithinAllowance {
    function evaluate(
        Rule rule,
        Context memory ctx
    ) internal view returns (Status) {
        (Operand operands, uint256 operandCount) = rule.operands(ctx.operands);
        Captures memory captures = ctx.captures;

        (bool ok, bytes32 allowanceKey) = operands.asWord(captures);
        if (!ok) return Status.Malformed;

        uint256 amount;
        (ok, amount) = operands.atIndex(1).asUint(captures);
        if (!ok) return Status.Malformed;

        Status status;
        uint256 denominator;
        (status, amount, denominator) = Units.align(
            amount,
            1,
            operands.advance(2),
            operandCount - 2,
            captures
        );
        if (status != Status.Ok) return status;

        return _consume(allowanceKey, _ceilDiv(amount, denominator), ctx);
    }

    /// @dev Consumes `amount` from `allowanceKey`, replacing
    ///      `ctx.consumptions` with an updated copy.
    function _consume(
        bytes32 allowanceKey,
        uint256 amount,
        Context memory ctx
    ) private view returns (Status) {
        Consumption[] memory consumptions = ctx.consumptions;
        uint256 length = consumptions.length;

        uint256 index;
        for (; index < length; ++index) {
            if (consumptions[index].allowanceKey == allowanceKey) break;
        }

        // Read only: a tracked entry is shared with the incoming list
        Consumption memory entry;
        if (index < length) {
            entry = consumptions[index];
        } else {
            (entry.balance, ) = IRolesCore(ctx.core).allowance(allowanceKey);
        }

        if (amount > entry.balance - entry.consumed) {
            return Status.AllowanceExceeded;
        }

        Consumption[] memory next = _shallowCopy(consumptions);
        if (index == length) {
            // New key: grow into the spare slot
            assembly {
                mstore(next, add(length, 1))
            }
        }
        next[index] = Consumption(
            allowanceKey,
            entry.balance,
            entry.consumed + uint128(amount)
        );
        ctx.consumptions = next;
        return Status.Ok;
    }

    /// @dev Shallow copy with one spare slot past the length, so the caller
    ///      can append by bumping the length.
    function _shallowCopy(
        Consumption[] memory list
    ) private pure returns (Consumption[] memory copy) {
        assembly {
            let size := mul(add(mload(list), 1), 0x20)
            copy := mload(0x40)
            mstore(0x40, add(copy, add(size, 0x20)))
            mcopy(copy, list, size)
        }
    }

    /// @dev Ceiling division. Returns 0 for 0, otherwise ⌈a / b⌉.
    function _ceilDiv(uint256 a, uint256 b) private pure returns (uint256) {
        return a == 0 ? 0 : (a - 1) / b + 1;
    }
}
