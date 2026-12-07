// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption, IRolesCore} from "../../IEvaluator.sol";
import {Captures, Context, Operand, Rule, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Units} from "./Units.sol";

/**
 * @title WithinAllowance
 * @notice Validates allowance consumption with optional amount conversion.
 *
 * @dev Checks that an amount is within an allowance and consumes it. The
 *      amount is first converted to balance units, optionally through a
 *      price adapter.
 *
 *      Operand layout:
 *
 *      [ allowanceKey, amount | inputDecimals, balanceDecimals | adapter, params ]
 *        └──────── 2 ───────┘
 *        └──────────────────────── 4 ────────────────────────┘
 *        └───────────────────────────────── 6 ─────────────────────────────────┘
 *
 *      When scaled or priced, dust rounds up (`ceilDiv`) so split spends
 *      cannot bypass an allowance.
 */
library WithinAllowance {
    function evaluate(
        Rule memory rule,
        Context memory ctx
    ) internal view returns (Status status) {
        Operand[] memory ops = rule.operands;
        Captures memory captures = ctx.captures;

        (bool ok, bytes32 allowanceKey) = OperandValue.asWord(ops[0], captures);
        if (!ok) return Status.Malformed;

        uint256 amount;
        (ok, amount) = OperandValue.asUint(ops[1], captures);
        if (!ok) return Status.Malformed;

        uint256 denominator;
        (status, amount, denominator) = Units.align(
            amount,
            1,
            ops,
            2,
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
            (entry.balance, entry.timestamp) = IRolesCore(ctx.core)
                .accruedAllowance(allowanceKey);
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
            entry.consumed + uint128(amount),
            entry.timestamp
        );
        ctx.consumptions = next;
        return Status.Ok;
    }

    /// @dev Shallow copy with one spare slot past the length, so the caller
    ///      can append by bumping the length. Entries are shared with the
    ///      source and must not be mutated.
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
