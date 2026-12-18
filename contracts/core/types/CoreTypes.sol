// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

/**
 * @notice Memberships and permissions for a single role.
 *
 * @dev    Permission words (stored in `targets` and `globalFunctions`):
 *             94         2             160
 *         ┌─────────┬─────────┬──────────────────┐
 *         │ version │ options │ conditionPointer │
 *         └─────────┴─────────┴──────────────────┘
 *
 *         A zero condition pointer means unset, even with a nonzero version.
 *         Otherwise it points to the packed condition in SSTORE2.
 *         `options` is an `ExecutionOptions` bitmask. Global permissions
 *         always have version zero.
 *
 * @custom:member members Validity window and remaining uses per module.
 * @custom:member targets Target-wide and per-function permissions by address.
 * @custom:member globalFunctions Fallback permissions by selector on any target.
 */
struct Role {
    mapping(address => Membership) members;
    mapping(address => TargetPermissions) targets;
    mapping(bytes4 => uint256) globalFunctions;
}

/**
 * @notice Target-wide and per-function permissions for one target address.
 *
 * @dev    Revoking the target increments its version, invalidating all
 *         per-function permissions without iterating over selectors.
 *
 * @custom:member permission Current version and optional target-wide permission.
 * @custom:member functions Per-selector permissions for use when the target-wide
 *                permission is unset and the stored version matches the target's.
 */
struct TargetPermissions {
    uint256 permission;
    mapping(bytes4 => uint256) functions;
}

uint256 constant PERMISSION_VERSION_MASK = type(uint256).max << 162;
uint256 constant PERMISSION_VERSION_STEP = 1 << 162;

/**
 * @notice Validity window and remaining uses for a module's role membership.
 *
 * @dev    Packed into a single storage slot.
 *
 * @custom:member start First valid timestamp.
 * @custom:member end Last valid timestamp (`type(uint64).max` = no expiry).
 * @custom:member usesLeft Remaining uses (`0` = absent, `type(uint128).max` = unlimited).
 */
struct Membership {
    uint64 start;
    uint64 end;
    uint128 usesLeft;
}

/// @dev Bitmask stored in bits 160–161 of a permission word.
enum ExecutionOptions {
    None,
    Send,
    DelegateCall,
    Both
}
