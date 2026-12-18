// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

/**
 * @title IRolesCore - Read-only view interface exposed by Roles Core for
 *        stateless Evaluators.
 *
 * @dev   Evaluators that use the From operand also read `avatar()` via staticcall.
 */
interface IRolesCore {
    /// @dev Returns the balance and timestamp after accruing full periods.
    function allowance(
        bytes32 allowanceKey
    ) external view returns (uint128 balance, uint64 timestamp);
}
