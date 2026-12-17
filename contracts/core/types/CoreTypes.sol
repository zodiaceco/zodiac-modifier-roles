// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operation} from "@zodiaceco/core-contracts/contracts/core/Operation.sol";

/*//////////////////////////////////////////////////////////////
                       ROLES AND PERMISSIONS
//////////////////////////////////////////////////////////////*/

/**
 * @dev Selects the permission to look up for a target. If no entry
 *      matches and the call has a selector, Authorization checks the
 *      global function entry for that selector.
 *
 *      None      Skip the target lookup.
 *      Target    Look up one permission for the entire target.
 *      Function  Look up the selector on this target.
 */
enum Clearance {
    None,
    Target,
    Function
}

/// @dev `permissions` stores `Send` at bit 160 and `DelegateCall` at bit 161.
enum ExecutionOptions {
    None,
    Send,
    DelegateCall,
    Both
}

/**
 * @notice Memberships and permissions for a single role.
 *
 * @dev    `members` value (bits)
 *            64      64        128
 *         ┌───────┬───────┬────────────┐
 *         │ start │  end  │  usesLeft  │
 *         └───────┴───────┴────────────┘
 *
 *         `permissions` key (bits)
 *             160        32        63        1
 *         ┌─────────┬──────────┬────────┬──────────┐
 *         │ address │ selector │ unused │ isTarget │
 *         └─────────┴──────────┴────────┴──────────┘
 *           - `target:*`         target, 0, isTarget = 1
 *           - `target:selector`  target, selector, isTarget = 0
 *           - `*:selector`       0, selector, isTarget = 0
 *
 *         `permissions` value (bits)
 *             94        2        160
 *         ┌────────┬─────────┬─────────┐
 *         │ unused │ options │ pointer │
 *         └────────┴─────────┴─────────┘
 *
 *         A zero word means the entry is absent. Maximum `end` means
 *         no expiry and maximum `usesLeft` means unlimited uses.
 *         `pointer` is the address storing the packed condition.
 *
 * @custom:member members Validity window and remaining uses per module.
 * @custom:member clearance Permission lookup mode per target.
 * @custom:member permissions Execution options and condition pointer per
 *                target, function, or global function.
 */
struct Role {
    mapping(address => uint256) members;
    mapping(address => Clearance) clearance;
    mapping(bytes32 => uint256) permissions;
}

/*//////////////////////////////////////////////////////////////
                            ALLOWANCES
//////////////////////////////////////////////////////////////*/

/**
 * @notice A spendable balance with optional periodic refills.
 *
 * @dev    Storage slot 0 (bits)
 *                    128                     128
 *         ┌───────────────────────┬───────────────────────┐
 *         │       maxRefill       │        refill         │
 *         └───────────────────────┴───────────────────────┘
 *
 *         Storage slot 1 (bits)
 *              64                128                64
 *         ┌───────────┬───────────────────────┬───────────┐
 *         │ timestamp │        balance        │  period   │
 *         └───────────┴───────────────────────┴───────────┘
 *
 *         `Settlement._consume` updates `balance` and `timestamp` with
 *         one SSTORE, preserving `period`.
 *
 * @custom:member refill Amount added for each full period.
 * @custom:member maxRefill Balance at which refilling stops.
 * @custom:member period Refill interval in seconds. Zero disables refills.
 * @custom:member balance Stored balance before pending refills.
 * @custom:member timestamp Start of the next period to accrue.
 */
struct Allowance {
    uint128 refill;
    uint128 maxRefill;
    uint64 period;
    uint128 balance;
    uint64 timestamp;
}

/*//////////////////////////////////////////////////////////////
                           TRANSACTIONS
//////////////////////////////////////////////////////////////*/

/// @dev `Authorization` checks one transaction at a time. It takes calldata
///      separately so an unwrapped call can use a slice of the bundle.
struct Transaction {
    address to;
    uint256 value;
    Operation operation;
}
