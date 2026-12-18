// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

using AllowanceLib for Allowance global;

/**
 * @notice A spendable balance with optional periodic refills.
 *
 * @custom:member period Refill interval in seconds. Zero disables refills.
 * @custom:member balance Stored balance before pending refills.
 * @custom:member timestamp Start of the next period to accrue.
 * @custom:member refill Amount added for each full period.
 * @custom:member maxRefill Balance at which refilling stops.
 */
struct Allowance {
    uint64 period;
    uint128 balance;
    uint64 timestamp;
    uint128 refill;
    uint128 maxRefill;
}

/**
 * @title AllowanceLib - Accrues and commits packed `Allowance` storage slots.
 */
library AllowanceLib {
    /// @dev Returns the accrued balance and timestamp at `blockTimestamp`.
    function accrue(
        Allowance storage self,
        uint64 blockTimestamp
    ) internal view returns (uint128 balance, uint64 timestamp) {
        /*
         * Storage slot 0 (bits):
         *      64                128                64
         * ┌───────────┬───────────────────────┬───────────┐
         * │ timestamp │        balance        │  period   │
         * └───────────┴───────────────────────┴───────────┘
         */
        uint256 slot0;
        assembly {
            slot0 := sload(self.slot)
        }
        uint64 period = uint64(slot0);
        balance = uint128(slot0 >> 64);
        timestamp = uint64(slot0 >> 192);

        // No refill configured.
        if (period == 0) return (balance, timestamp);

        // Nothing accrues when the configured timestamp is current or in the future.
        // This also makes the elapsed-time subtraction below safe.
        if (blockTimestamp <= timestamp) return (balance, timestamp);

        // Calculate full periods elapsed.
        uint64 elapsedIntervals = (blockTimestamp - timestamp) / period;
        if (elapsedIntervals == 0) return (balance, timestamp);

        // Timestamp always advances, even when balance is at cap.
        timestamp = timestamp + elapsedIntervals * period;

        /*
         * Storage slot 1 (bits):
         *            128                     128
         * ┌───────────────────────┬───────────────────────┐
         * │       maxRefill       │        refill         │
         * └───────────────────────┴───────────────────────┘
         */
        uint256 slot1;
        assembly {
            slot1 := sload(add(self.slot, 1))
        }
        uint128 refill = uint128(slot1);
        uint128 maxRefill = uint128(slot1 >> 128);

        // Already at cap, or initial balance was set above maxRefill.
        if (balance >= maxRefill) return (balance, timestamp);

        // Add refill for each elapsed period, capping at maxRefill.
        uint256 accruedBalance =
            uint256(balance) + uint256(refill) * elapsedIntervals;
        balance =
            accruedBalance < maxRefill ? uint128(accruedBalance) : maxRefill;
    }

    /// @dev Writes `newBalance` and `newTimestamp` to slot 0, preserving `period`.
    function commit(
        Allowance storage self,
        uint128 newBalance,
        uint64 newTimestamp
    ) internal {
        uint256 slot0 =
            (uint256(newTimestamp) << 192) |
                (uint256(newBalance) << 64) |
                uint256(self.period);

        assembly {
            sstore(self.slot, slot0)
        }
    }
}
