// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {IRolesCore} from "../interfaces/IRolesCore.sol";

import "./Storage.sol";

/**
 * @title Views - Reports role memberships and accrued or stored allowances.
 */
abstract contract Views is RolesStorage, IRolesCore {
    /// @dev    Returns a module's membership of a role.
    /// @return active Whether the module is enabled and within the validity
    ///         window
    /// @return start First valid timestamp
    /// @return end Last valid timestamp (uint64 max = no expiry)
    /// @return usesLeft Remaining uses (uint128 max = unlimited)
    function membership(
        bytes32 roleKey,
        address module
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
    function allowance(
        bytes32 allowanceKey
    ) external view returns (uint128 balance, uint64 timestamp) {
        return allowances[allowanceKey].accrue(uint64(block.timestamp));
    }

    /// @dev Returns the stored values in the same order as `setAllowance`,
    ///      without applying pending refills.
    function allowanceRaw(
        bytes32 allowanceKey
    )
        external
        view
        returns (
            uint128 balance,
            uint128 maxRefill,
            uint128 refill,
            uint64 period,
            uint64 timestamp
        )
    {
        Allowance storage a = allowances[allowanceKey];
        return (a.balance, a.maxRefill, a.refill, a.period, a.timestamp);
    }
}
