// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {ExecutionOptions} from "./CoreTypes.sol";

/**
 * @title ICoreEvent - All events emitted by the Roles Mod.
 */
interface ICoreEvent {
    /*//////////////////////////////////////////////////////////////
                             SETUP EVENTS
    //////////////////////////////////////////////////////////////*/

    /// Emitted when the Roles Mod is initialized
    event RolesModSetup(
        address indexed initiator,
        address indexed owner,
        address indexed avatar,
        address target,
        address evaluator,
        string version
    );

    /// Emitted when a role is granted to a module
    event GrantRole(
        bytes32 roleKey,
        address module,
        uint64 start,
        uint64 end,
        uint128 usesLeft
    );

    /// Emitted when a role is revoked from a module
    event RevokeRole(bytes32 roleKey, address module);

    /// Emitted when role membership is updated (e.g., uses consumed)
    event UpdateRole(
        bytes32 roleKey,
        address module,
        uint64 start,
        uint64 end,
        uint128 usesLeft
    );

    /// Emitted when the default role is set for a module
    event SetDefaultRole(bytes32 defaultRoleKey, address module);

    /// Emitted when a transaction unwrap adapter is set
    event SetUnwrapAdapter(address to, bytes4 selector, address adapter);

    /// Emitted when the condition evaluator is set
    event SetEvaluator(address evaluator);

    /*//////////////////////////////////////////////////////////////
                      FUNCTION PERMISSION EVENTS
    //////////////////////////////////////////////////////////////*/

    /// Emitted when a function is allowed for a role
    event AllowFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector,
        bytes condition,
        ExecutionOptions options
    );

    /// Emitted when a per-function entry is cleared for a role.
    event ClearFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector
    );

    /// Emitted when a function is denied on a specific target for a role.
    event DenyFunction(bytes32 roleKey, address targetAddress, bytes4 selector);

    /*//////////////////////////////////////////////////////////////
                       TARGET PERMISSION EVENTS
    //////////////////////////////////////////////////////////////*/

    /// Emitted when a target address is allowed for a role
    event AllowTarget(
        bytes32 roleKey,
        address targetAddress,
        bytes condition,
        ExecutionOptions options
    );

    /// Emitted when the target default is cleared for a role.
    event ClearTarget(bytes32 roleKey, address targetAddress);

    /// Emitted when the target default is set to deny for a role.
    event DenyTarget(bytes32 roleKey, address targetAddress);

    /*//////////////////////////////////////////////////////////////
                  GLOBAL FUNCTION PERMISSION EVENTS
    //////////////////////////////////////////////////////////////*/

    /// Emitted when a selector's global fallback is set for a role.
    event AllowFunctionGlobally(
        bytes32 roleKey,
        bytes4 selector,
        bytes condition
    );

    /// Emitted when a selector's global fallback is cleared for a role.
    event ClearFunctionGlobally(bytes32 roleKey, bytes4 selector);

    /*//////////////////////////////////////////////////////////////
                           ALLOWANCE EVENTS
    //////////////////////////////////////////////////////////////*/

    /// Emitted when an allowance is configured
    event SetAllowance(
        bytes32 allowanceKey,
        uint128 balance,
        uint128 maxRefill,
        uint128 refill,
        uint64 period,
        uint64 timestamp
    );

    /// Emitted when an allowance is consumed during execution
    event ConsumeAllowance(
        bytes32 allowanceKey,
        uint128 consumed,
        uint128 newBalance
    );
}
