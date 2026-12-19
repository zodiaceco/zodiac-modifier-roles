// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

/**
 * @notice Memberships and permissions for a single role.
 *
 * @dev    Permission layout:
 *
 *            1      93        2            160
 *         ┌──────┬────────┬─────────┬──────────────────┐
 *         │ deny │ unused │ options │ conditionPointer │
 *         └──────┴────────┴─────────┴──────────────────┘
 *
 *         Clearing stores zero so lookup continues to the next layer.
 *         A deny stores `PERMISSION_DENIED`: non-zero, so lookup stops, with
 *         a zero pointer, so authorization fails.
 *         A grant stores an `ExecutionOptions` bitmask and a non-zero SSTORE2
 *         pointer even for an empty condition.
 *         Global entries only support allow and clear.
 *
 * @custom:member members Validity window and remaining uses per module.
 * @custom:member functions Per-selector permissions by target address.
 * @custom:member targets Target-wide permissions by address.
 * @custom:member globalFunctions Fallback permissions by selector.
 */
struct Role {
    mapping(address => Membership) members;
    mapping(address => mapping(bytes4 => uint256)) functions;
    mapping(address => uint256) targets;
    mapping(bytes4 => uint256) globalFunctions;
}

uint256 constant PERMISSION_DENIED = 1 << 255;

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

enum ExecutionOptions {
    None,
    Send,
    DelegateCall,
    Both
}
