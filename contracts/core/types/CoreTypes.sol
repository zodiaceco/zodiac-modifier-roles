// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

/**
 * @dev Selects how `Authorization` resolves a permission for a target:
 *
 *      None      Fall back to the global entry for the call's selector.
 *      Target    Use the target's single permission (no global fallback).
 *      Function  Look up the selector on this target, falling back to the
 *                global entry if unset.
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
 * @notice Validity window and remaining uses for a module's role membership.
 *
 * @dev    Packed into a single storage slot. `usesLeft == 0` means no
 *         membership. `type(uint64).max` for `end` means no expiry;
 *         `type(uint128).max` for `usesLeft` means unlimited uses.
 *
 * @custom:member start First timestamp at which the membership is valid.
 * @custom:member end Last timestamp at which the membership is valid (`type(uint64).max` = no expiry).
 * @custom:member usesLeft Remaining uses (`0` = absent, `type(uint128).max` = unlimited).
 */
struct Membership {
    uint64 start;
    uint64 end;
    uint128 usesLeft;
}

/**
 * @notice Memberships and permissions for a single role.
 *
 * @dev    `permissions` key (bits)
 *             160        32        63        1
 *         ┌─────────┬──────────┬────────┬──────────┐
 *         │ address │ selector │ unused │ isTarget │
 *         └─────────┴──────────┴────────┴──────────┘
 *           - `target:*`         target, 0, isTarget = 1
 *           - `target:selector`  target, selector, isTarget = 0
 *           - `*:selector`       0, selector, isTarget = 0
 *
 *         `permissions` value (bits)
 *             94        2             160
 *         ┌────────┬─────────┬──────────────────┐
 *         │ unused │ options │ conditionPointer │
 *         └────────┴─────────┴──────────────────┘
 *
 *         A zero word means the entry is absent. `conditionPointer` is the
 *         address storing the packed condition.
 *
 * @custom:member members Validity window and remaining uses per module.
 * @custom:member clearance Permission lookup mode per target.
 * @custom:member permissions Execution options and condition pointer per
 *                target, function, or global function.
 */
struct Role {
    mapping(address => Membership) members;
    mapping(address => Clearance) clearance;
    mapping(bytes32 => uint256) permissions;
}
