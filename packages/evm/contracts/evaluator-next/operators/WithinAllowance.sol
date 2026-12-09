// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption, IRolesCore} from "../../IEvaluator.sol";
import {Captures, Context, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Operand} from "../packed/Operand.sol";

/**
 * @title WithinAllowance
 * @notice Checks whether an amount fits within the remaining allowance and
 *         consumes it.
 *
 * @dev The amount must be in the unit of the balance. An amount that
 *      differs in decimals or needs pricing is converted first by value
 *      operators (`Mul`, `Price`, `DivUp`) around this rule. `DivUp` rounds
 *      up, so dust cannot bypass an allowance.
 *
 *      Operand layout:
 *      [ key, amount ]
 *
 *      Consumptions are tracked copy-on-write so failed `Or` / `Some`
 *      branches roll back without leaking spends.
 */
library WithinAllowance {
    function evaluate(
        Operand operands,
        Context memory ctx
    ) internal view returns (Status) {
        Captures memory captures = ctx.captures;

        (bool ok, bytes32 allowanceKey) = OperandValue.asWord(
            operands, // .atIndex(0)
            captures
        );
        if (!ok) return Status.Malformed;

        uint256 amount;
        (ok, amount) = OperandValue.asUint(operands.atIndex(1), captures);
        if (!ok) return Status.Malformed;

        return _consume(allowanceKey, amount, ctx);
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
            (entry.balance, ) = IRolesCore(ctx.core).accruedAllowance(
                allowanceKey
            );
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
}
