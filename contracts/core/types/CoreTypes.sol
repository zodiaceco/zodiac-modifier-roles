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
 *            94        2            160
 *         ┌────────┬─────────┬──────────────────┐
 *         │ unused │ options │ conditionPointer │
 *         └────────┴─────────┴──────────────────┘
 *
 *         Every permission stores an `ExecutionOptions` bitmask and a non-zero
 *         SSTORE2 pointer.
 *
 *         Zero means the entry is unset and lookup continues.
 *
 * @custom:member members Validity window and remaining uses per module.
 * @custom:member functions Per-selector permissions by target address.
 * @custom:member targets Target-wide permissions by address.
 * @custom:member globalFunctions Fallback permissions by selector.
 */
struct Role {
    mapping(address module => Membership) members;
    mapping(address target => mapping(bytes4 selector => uint256 permission)) functions;
    mapping(address target => uint256 permission) targets;
    mapping(bytes4 selector => uint256 permission) globalFunctions;
}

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
