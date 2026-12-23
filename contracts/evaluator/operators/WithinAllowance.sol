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

        (bool keyOk, bytes32 allowanceKey) = operands.asWord(captures);
        (bool amountOk, uint256 amount) = operands.atIndex(1).asUint(captures);
        if (!keyOk || !amountOk) return Status.Malformed;

        // In the balance's unit, the spend is `amount / denominator`
        Status status;
        uint256 denominator;
        (status, amount, denominator) = Units.align(
            amount,
            1,
            operands.atIndex(2),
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

        // Read only: shallow copies share their entries
        uint128 balance;
        uint128 consumed;
        if (index < length) {
            Consumption memory entry = consumptions[index];
            balance = entry.balance;
            consumed = entry.consumed;
        } else {
            (balance, ) = IRolesCore(ctx.core).allowance(allowanceKey);
        }

        if (amount > balance - consumed) {
            return Status.AllowanceExceeded;
        }

        // The check above bounds both amount and the sum by the uint128 balance.
        unchecked {
            consumed += uint128(amount);
        }

        ctx.consumptions = _shallowCopyWith(
            consumptions,
            index,
            Consumption(allowanceKey, balance, consumed)
        );
        return Status.Ok;
    }

    /// @dev Returns a shallow copy with `entry` replacing the element at
    ///      `index`, or appended when `index == list.length`.
    ///      The caller must ensure `index <= list.length`.
    function _shallowCopyWith(
        Consumption[] memory list,
        uint256 index,
        Consumption memory entry
    ) private pure returns (Consumption[] memory copy) {
        assembly {
            let length := mload(list)
            // One longer when appending
            let newLength := add(length, eq(index, length))

            // Start the copy at the free pointer and store its length
            copy := mload(0x40)
            mstore(copy, newLength)

            // Copy the existing entry pointers
            let data := add(copy, 0x20)
            mcopy(data, add(list, 0x20), shl(5, length))

            // Replace or append the entry pointer at `index`
            mstore(add(data, shl(5, index)), entry)

            // Advance the free pointer past the copy
            mstore(0x40, add(data, shl(5, newLength)))
        }
    }

    /// @dev Ceiling division. Returns 0 for 0, otherwise ⌈a / b⌉.
    function _ceilDiv(uint256 a, uint256 b) private pure returns (uint256) {
        return a == 0 ? 0 : (a - 1) / b + 1;
    }
}
