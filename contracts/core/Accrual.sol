// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Allowance} from "./types/CoreTypes.sol";

/**
 * @title  Accrual
 * @notice Calculates how much an allowance has refilled over time.
 *
 */
library Accrual {
    /// @dev  Calculates the accrued balance and timestamp of allowance `a`
    ///       at `blockTimestamp`.
    /// @dev  Pure: operates on an `Allowance` value and reads no storage.
    function accrue(
        Allowance memory a,
        uint64 blockTimestamp
    ) internal pure returns (uint128 balance, uint64 timestamp) {
        // No refill configured.
        if (a.period == 0) return (a.balance, a.timestamp);

        // Nothing accrues when the configured timestamp is current or in the future.
        // This also makes the elapsed-time subtraction below safe.
        if (blockTimestamp <= a.timestamp) return (a.balance, a.timestamp);

        // Calculate full periods elapsed.
        uint64 elapsedIntervals = (blockTimestamp - a.timestamp) / a.period;
        if (elapsedIntervals == 0) return (a.balance, a.timestamp);

        // Timestamp always advances, even when balance is at cap
        timestamp = a.timestamp + elapsedIntervals * a.period;

        // Already at cap, or initial balance was set above maxRefill
        if (a.balance >= a.maxRefill) return (a.balance, timestamp);

        // Add refill for each elapsed period, capping at maxRefill.
        uint256 accruedBalance =
            uint256(a.balance) + uint256(a.refill) * elapsedIntervals;
        balance =
            accruedBalance < a.maxRefill
                ? uint128(accruedBalance)
                : a.maxRefill;
    }
}
