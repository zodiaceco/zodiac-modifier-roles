// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "./Storage.sol";

import {IRolesCore} from "../IEvaluator.sol";

/**
 * @title Views - Reports current role memberships and accrued allowances.
 */
abstract contract Views is RolesStorage, IRolesCore {
    /// @dev    Returns a module's membership of a role.
    /// @return active Whether the module is enabled and within the validity
    ///         window
    /// @return start First valid timestamp
    /// @return end Last valid timestamp (uint64 max = no expiry)
    /// @return usesLeft Remaining uses (uint128 max = unlimited)
    function membershipOf(
        address module,
        bytes32 roleKey
    )
        external
        view
        returns (bool active, uint64 start, uint64 end, uint128 usesLeft)
    {
        Membership memory m = roles[roleKey].members[module];
        start = m.start;
        end = m.end;
        usesLeft = m.usesLeft;

        active =
            roleKey != 0 &&
            usesLeft != 0 &&
            block.timestamp >= start &&
            block.timestamp <= end &&
            isModuleEnabled(module);
    }

    /// @dev Returns the allowance balance accrued up to now, and the start
    ///      of the next period to accrue.
    function accruedAllowance(
        bytes32 allowanceKey
    ) external view returns (uint128 balance, uint64 timestamp) {
        return allowances[allowanceKey].accrue(uint64(block.timestamp));
    }
}
