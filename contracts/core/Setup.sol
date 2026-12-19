// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "./RolesStorage.sol";

import {SSTORE2} from "./libraries/SSTORE2.sol";

/**
 * @title Setup - Owner configuration of roles, permissions, allowances, and
 *        unwrappers.
 *
 * @dev   See `Authorization` for lookup order and `CoreTypes` for storage
 *        layouts.
 *
 *        ┌────────────────────────┬───────────────────────────────────┐
 *        │ Setter                 │ Effect                            │
 *        ├────────────────────────┼───────────────────────────────────┤
 *        │ allowFunction          │ set    functions[to][selector]    │
 *        │ clearFunction          │ delete functions[to][selector]    │
 *        │ denyFunction           │ deny   functions[to][selector]    │
 *        │ allowTarget            │ set    targets[to]                │
 *        │ clearTarget            │ delete targets[to]                │
 *        │ denyTarget             │ deny   targets[to]                │
 *        │ allowFunctionGlobally  │ set    globalFunctions[selector]  │
 *        │ clearFunctionGlobally  │ delete globalFunctions[selector]  │
 *        └────────────────────────┴───────────────────────────────────┘
 *
 *        Permissions are resolved from top to bottom. The first
 *        explicit allow or deny wins.
 *        Clearing an entry can widen access by exposing a less restrictive
 *        fallback.
 */
abstract contract Setup is RolesStorage {
    /*//////////////////////////////////////////////////////////////
                            INITIALIZATION
    //////////////////////////////////////////////////////////////*/

    function setUp(
        bytes memory initParams
    ) public virtual override initializer {
        (
            address _owner,
            address _avatar,
            address _target,
            address _evaluator
        ) = abi.decode(initParams, (address, address, address, address));
        _requireNonZeroAddress(_avatar);
        _requireNonZeroAddress(_target);
        _requireNonZeroAddress(_evaluator);
        _transferOwnership(_owner);
        avatar = _avatar;
        target = _target;
        evaluator = _evaluator;

        setupModules();

        emit RolesModSetup(
            msg.sender,
            _owner,
            _avatar,
            _target,
            _evaluator,
            VERSION
        );
    }

    /// @dev   Sets the stateless condition evaluator contract.
    /// @param _evaluator Evaluator contract address.
    function setEvaluator(address _evaluator) external onlyOwner {
        _requireNonZeroAddress(_evaluator);
        if (_evaluator.code.length == 0) {
            revert EvaluatorNotAContract(_evaluator);
        }
        evaluator = _evaluator;
        emit SetEvaluator(_evaluator);
    }

    /*//////////////////////////////////////////////////////////////
                           ROLE MEMBERSHIP
    //////////////////////////////////////////////////////////////*/

    /// @dev   Grants a role to a module with optional session limits.
    /// @param roleKey Role to grant.
    /// @param module Module to grant the role to.
    /// @param startTimestamp First valid timestamp (0 = immediately).
    /// @param endTimestamp Last valid timestamp (0 = never expires).
    /// @param usesLeft Remaining uses (0 = unlimited).
    function grantRole(
        bytes32 roleKey,
        address module,
        uint64 startTimestamp,
        uint64 endTimestamp,
        uint128 usesLeft
    ) public onlyOwner {
        endTimestamp = endTimestamp != 0 ? endTimestamp : type(uint64).max;
        usesLeft = usesLeft != 0 ? usesLeft : type(uint128).max;
        roles[roleKey].members[module] = Membership({
            start: startTimestamp,
            end: endTimestamp,
            usesLeft: usesLeft
        });
        if (!isModuleEnabled(module)) {
            enableModule(module);
        }
        emit GrantRole(roleKey, module, startTimestamp, endTimestamp, usesLeft);
    }

    /// @dev   Revokes a role from a module.
    /// @param roleKey Role to revoke.
    /// @param module Module to revoke the role from.
    function revokeRole(bytes32 roleKey, address module) public onlyOwner {
        delete roles[roleKey].members[module];
        emit RevokeRole(roleKey, module);
    }

    /// @dev   Allows a module to renounce its own role.
    /// @param roleKey Role to renounce.
    function renounceRole(bytes32 roleKey) external {
        delete roles[roleKey].members[msg.sender];
        emit RevokeRole(roleKey, msg.sender);
    }

    /// @dev   Batch assigns roles to a module.
    /// @param roleKeys Roles to assign.
    /// @param module Module to assign roles to.
    /// @param memberOf true to grant, false to revoke.
    function assignRoles(
        bytes32[] calldata roleKeys,
        address module,
        bool[] calldata memberOf
    ) external onlyOwner {
        for (uint256 i; i < roleKeys.length; ++i) {
            bytes32 key = roleKeys[i];
            if (memberOf[i]) {
                grantRole(key, module, 0, 0, 0);
            } else {
                revokeRole(key, module);
            }
        }
    }

    /// @dev   Sets the default role used by `execTransactionFromModule*`.
    /// @param roleKey Default role key.
    /// @param module Module address.
    function setDefaultRole(
        bytes32 roleKey,
        address module
    ) external onlyOwner {
        defaultRoles[module] = roleKey;
        emit SetDefaultRole(roleKey, module);
    }

    /*//////////////////////////////////////////////////////////////
                        FUNCTION PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @dev   Sets a per-function permission, taking precedence over
    ///        target-wide and global entries.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target of the call.
    /// @param selector Function selector.
    /// @param condition Packed with `Evaluator.pack`; assumes well-formed.
    ///        Empty bytes mean no condition check.
    /// @param options Allowed execution options (ETH send, delegatecall).
    function allowFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector,
        bytes calldata condition,
        ExecutionOptions options
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        roles[roleKey].functions[targetAddress][selector] = _storePermission(
            condition,
            options
        );

        emit AllowFunction(
            roleKey,
            targetAddress,
            selector,
            condition,
            options
        );
    }

    /// @dev   Removes a target's per-function entry; target-wide or global may
    ///        now apply.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target of the call.
    /// @param selector Function selector.
    function clearFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        delete roles[roleKey].functions[targetAddress][selector];

        emit ClearFunction(roleKey, targetAddress, selector);
    }

    /// @dev   Denies this selector on the target, preventing target-wide
    ///        and global permissions from applying.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target of the call.
    /// @param selector Function selector.
    function denyFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        roles[roleKey].functions[targetAddress][selector] = PERMISSION_DENIED;

        emit DenyFunction(roleKey, targetAddress, selector);
    }

    /*//////////////////////////////////////////////////////////////
                         TARGET PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @dev   Sets the default for empty calldata and functions without
    ///        their own permission on this target.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target to allow.
    /// @param condition Packed with `Evaluator.pack`; assumes well-formed.
    ///        Empty bytes mean no condition check.
    /// @param options Allowed execution options (ETH send, delegatecall).
    function allowTarget(
        bytes32 roleKey,
        address targetAddress,
        bytes calldata condition,
        ExecutionOptions options
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        roles[roleKey].targets[targetAddress] = _storePermission(
            condition,
            options
        );

        emit AllowTarget(roleKey, targetAddress, condition, options);
    }

    /// @dev   Removes the target-wide entry. Global function permissions
    ///        may now apply to selectors without their own entry.
    ///        Empty calldata is denied.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target to clear.
    function clearTarget(
        bytes32 roleKey,
        address targetAddress
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        delete roles[roleKey].targets[targetAddress];

        emit ClearTarget(roleKey, targetAddress);
    }

    /// @dev   Sets the target default to deny: blocks empty calldata and
    ///        every selector without its own entry, so global function
    ///        permissions no longer apply. Per-function grants on this
    ///        target stay in force; clear or deny each one to cut the
    ///        target off entirely.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target to deny by default.
    function denyTarget(
        bytes32 roleKey,
        address targetAddress
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        roles[roleKey].targets[targetAddress] = PERMISSION_DENIED;

        emit DenyTarget(roleKey, targetAddress);
    }

    /*//////////////////////////////////////////////////////////////
                     GLOBAL FUNCTION PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @dev   Sets the fallback for a selector on any target without a
    ///        matching allow or deny. ExecutionOptions.None forbids both
    ///        sending ETH and delegatecall.
    /// @param roleKey Role to configure.
    /// @param selector Function selector.
    /// @param condition Packed with `Evaluator.pack`; assumes well-formed.
    ///        Empty bytes mean no condition check.
    function allowFunctionGlobally(
        bytes32 roleKey,
        bytes4 selector,
        bytes calldata condition
    ) external onlyOwner {
        roles[roleKey].globalFunctions[selector] = _storePermission(
            condition,
            ExecutionOptions.None
        );

        emit AllowFunctionGlobally(roleKey, selector, condition);
    }

    /// @dev   Removes the global entry for a selector.
    /// @param roleKey Role to configure.
    /// @param selector Function selector.
    function clearFunctionGlobally(
        bytes32 roleKey,
        bytes4 selector
    ) external onlyOwner {
        delete roles[roleKey].globalFunctions[selector];
        emit ClearFunctionGlobally(roleKey, selector);
    }

    /*//////////////////////////////////////////////////////////////
                             ALLOWANCES
    //////////////////////////////////////////////////////////////*/

    /// @dev   Overwrites an allowance's balance and refill schedule.
    /// @param key Allowance key.
    /// @param balance Initial balance (may exceed `maxRefill`).
    /// @param maxRefill Refill cap (0 = `type(uint128).max`).
    /// @param refill Amount added per full period.
    /// @param period Refill interval in seconds (0 = no refills).
    /// @param timestamp Start of the first period (0 = now).
    function setAllowance(
        bytes32 key,
        uint128 balance,
        uint128 maxRefill,
        uint128 refill,
        uint64 period,
        uint64 timestamp
    ) external onlyOwner {
        maxRefill = maxRefill != 0 ? maxRefill : type(uint128).max;
        timestamp = timestamp != 0 ? timestamp : uint64(block.timestamp);

        allowances[key] = Allowance({
            period: period,
            balance: balance,
            timestamp: timestamp,
            refill: refill,
            maxRefill: maxRefill
        });
        emit SetAllowance(key, balance, maxRefill, refill, period, timestamp);
    }

    /// @dev   Updates an allowance's refill schedule going forward. Accrues
    ///        full periods under the old terms (preserving any balance above
    ///        the new cap).
    /// @param key Allowance key (unset keys start at zero balance).
    /// @param maxRefill Refill cap (0 = `type(uint128).max`).
    /// @param refill Amount added per full period.
    /// @param period Refill interval in seconds (0 = no refills).
    function updateAllowance(
        bytes32 key,
        uint128 maxRefill,
        uint128 refill,
        uint64 period
    ) external onlyOwner {
        maxRefill = maxRefill != 0 ? maxRefill : type(uint128).max;

        // Settle what accrued under the old terms, then restart the clock
        (uint128 balance, uint64 timestamp) = allowances[key].accrue(
            uint64(block.timestamp)
        );
        if (timestamp < block.timestamp) timestamp = uint64(block.timestamp);

        // New terms apply going forward
        allowances[key] = Allowance({
            period: period,
            balance: balance,
            timestamp: timestamp,
            refill: refill,
            maxRefill: maxRefill
        });

        emit SetAllowance(key, balance, maxRefill, refill, period, timestamp);
    }

    /*//////////////////////////////////////////////////////////////
                              ADAPTERS
    //////////////////////////////////////////////////////////////*/

    function setTransactionUnwrapper(
        address to,
        bytes4 selector,
        address adapter
    ) external onlyOwner {
        unwrappers[_unwrapperKey(to, selector)] = adapter;
        emit SetUnwrapAdapter(to, selector, adapter);
    }

    /*//////////////////////////////////////////////////////////////
                               INTERNALS
    //////////////////////////////////////////////////////////////*/

    /// @dev Stores the condition and packs its pointer with execution options.
    function _storePermission(
        bytes calldata condition,
        ExecutionOptions options
    ) private returns (uint256) {
        address conditionPointer = SSTORE2.write(condition);
        return (uint256(options) << 160) | uint160(conditionPointer);
    }

    function _requireNonZeroAddress(address targetAddress) private pure {
        if (targetAddress == address(0)) revert ZeroAddressNotAllowed();
    }
}
