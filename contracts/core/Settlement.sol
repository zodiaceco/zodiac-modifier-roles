// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../IEvaluator.sol";
import "./Storage.sol";

/**
 * @title Settlement - Accrues allowances and persists allowance consumption and
 *        membership updates to storage.
 *
 * @dev   Invoked after successful execution. Reentrancy is prevented by the
 *        nonReentrant modifier on execution entry points.
 */
abstract contract Settlement is RolesStorage {
    /**
     * @dev   Settles allowance consumption and membership updates after a
     *        successful execution.
     *
     * @param roleKey The role key used for execution
     * @param module The module that sent or signed the transaction
     * @param consumptions Allowance consumption records to settle
     */
    function _settle(
        bytes32 roleKey,
        address module,
        Consumption[] memory consumptions
    ) internal {
        uint256 count = consumptions.length;
        for (uint256 i; i < count; ++i) {
            Consumption memory consumption = consumptions[i];

            Allowance storage allowance = allowances[consumption.allowanceKey];
            (uint128 balance, uint64 timestamp) = allowance.accrue(
                uint64(block.timestamp)
            );
            if (consumption.consumed > balance) {
                revert AllowanceExceeded(consumption.allowanceKey);
            }
            uint128 updatedBalance = balance - consumption.consumed;
            allowance.commit(updatedBalance, timestamp);

            emit ConsumeAllowance(
                consumption.allowanceKey,
                consumption.consumed,
                updatedBalance
            );
        }

        /*
         * Re-read membership after execution, in case the call revoked,
         * renounced or updated it.
         *
         * Nothing to settle if it was cleared or has unlimited uses.
         */
        Membership storage m = roles[roleKey].members[module];
        uint128 usesLeft = m.usesLeft;
        if (usesLeft == 0 || usesLeft == type(uint128).max) return;

        if (usesLeft > 1) {
            usesLeft -= 1;
            m.usesLeft = usesLeft;
            emit UpdateRole(roleKey, module, m.start, m.end, usesLeft);
        } else {
            delete roles[roleKey].members[module];
            emit RevokeRole(roleKey, module);
        }
    }
}
