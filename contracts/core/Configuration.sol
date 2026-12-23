// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "./RolesStorage.sol";

import {SSTORE2} from "./libraries/SSTORE2.sol";

/**
 * @title Configuration - Configures role membership, permissions, allowances,
 *        the evaluator, and transaction unwrappers.
 *
 * @dev   See `Authorization` for lookup order and `CoreTypes` for storage
 *        layouts.
 *
 *        ┌────────────────────────┬───────────────────────────────────┐
 *        │ Setter                 │ Effect                            │
 *        ├────────────────────────┼───────────────────────────────────┤
 *        │ allowFunction          │ set    functions[to][selector]    │
 *        │ clearFunction          │ delete functions[to][selector]    │
 *        │ allowTarget            │ set    targets[to]                │
 *        │ clearTarget            │ delete targets[to]                │
 *        │ allowFunctionGlobally  │ set    globalFunctions[selector]  │
 *        │ clearFunctionGlobally  │ delete globalFunctions[selector]  │
 *        └────────────────────────┴───────────────────────────────────┘
 *
 *        Each setter changes only its own entry. Lookup stops at the first
 *        configured entry in the order above, even if its checks fail.
 *        Clearing an entry can widen access by exposing a less restrictive
 *        fallback.
 */
abstract contract Configuration is RolesStorage {
    /*//////////////////////////////////////////////////////////////
                           ROLE MEMBERSHIP
    //////////////////////////////////////////////////////////////*/

    /// @notice Grants a role to a module with optional session limits. Enables
    ///         the module if needed.
    /// @param  roleKey Role to grant.
    /// @param  module Module to grant the role to.
    /// @param  startTimestamp First valid timestamp (0 = immediately).
    /// @param  endTimestamp Last valid timestamp (0 = never expires).
    /// @param  usesLeft Remaining uses (0 = unlimited).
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

    /// @notice Revokes a role from a module.
    /// @param  roleKey Role to revoke.
    /// @param  module Module to revoke the role from.
    function revokeRole(bytes32 roleKey, address module) public onlyOwner {
        delete roles[roleKey].members[module];
        emit RevokeRole(roleKey, module);
    }

    /// @notice Allows a module to renounce its own role.
    /// @param  roleKey Role to renounce.
    function renounceRole(bytes32 roleKey) external {
        delete roles[roleKey].members[msg.sender];
        emit RevokeRole(roleKey, msg.sender);
    }

    /// @notice Grants or revokes multiple roles for a module. Each grant
    ///         removes any existing time and usage limits on that role.
    /// @param  roleKeys Roles to grant or revoke.
    /// @param  module Module whose memberships change.
    /// @param  memberOf For each role, `true` to grant or `false` to revoke.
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

    /// @notice Sets the default role used by `execTransactionFromModule*`.
    /// @param  roleKey Default role key.
    /// @param  module Module address.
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

    /// @notice Sets a per-function permission, taking precedence over
    ///         target-wide and global entries.
    /// @param  roleKey Role to configure.
    /// @param  targetAddress Target of the call.
    /// @param  selector Function selector.
    /// @param  condition Output of `Evaluator.pack`, stored without validation.
    ///         Pass empty bytes to skip the condition check.
    /// @param  options Allowed execution options (ETH send, delegatecall).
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

    /// @notice Removes the per-function entry. The target or global function
    ///         permission may now apply.
    /// @param  roleKey Role to configure.
    /// @param  targetAddress Target of the call.
    /// @param  selector Function selector.
    function clearFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        delete roles[roleKey].functions[targetAddress][selector];

        emit ClearFunction(roleKey, targetAddress, selector);
    }

    /*//////////////////////////////////////////////////////////////
                         TARGET PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @notice Sets the default for empty calldata and functions without
    ///         their own permission on this target.
    /// @param  roleKey Role to configure.
    /// @param  targetAddress Target to allow.
    /// @param  condition Output of `Evaluator.pack`, stored without validation.
    ///         Pass empty bytes to skip the condition check.
    /// @param  options Allowed execution options (ETH send, delegatecall).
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

    /// @notice Removes the target default and leaves per-function entries
    ///         intact. Other selectors may now use global permissions. Calls
    ///         with empty calldata revert.
    /// @param  roleKey Role to configure.
    /// @param  targetAddress Target to clear.
    function clearTarget(
        bytes32 roleKey,
        address targetAddress
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        delete roles[roleKey].targets[targetAddress];

        emit ClearTarget(roleKey, targetAddress);
    }

    /*//////////////////////////////////////////////////////////////
                     GLOBAL FUNCTION PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @notice Sets the global fallback for this selector.
    ///         The fallback permits neither ETH transfers nor delegatecalls.
    /// @param  roleKey Role to configure.
    /// @param  selector Function selector.
    /// @param  condition Output of `Evaluator.pack`, stored without validation.
    ///         Pass empty bytes to skip the condition check.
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

    /// @notice Removes the global entry for a selector.
    /// @param  roleKey Role to configure.
    /// @param  selector Function selector.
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

    /// @notice Overwrites an allowance's balance and refill schedule.
    /// @param  key Allowance key.
    /// @param  balance Initial balance (may exceed `maxRefill`).
    /// @param  maxRefill Refill cap (0 = `type(uint128).max`).
    /// @param  refill Amount added per full period.
    /// @param  period Refill interval in seconds (0 = no refills).
    /// @param  timestamp Start of the first period (0 = now).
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

    /// @notice Updates an allowance's refill schedule going forward. Accrues
    ///         full periods under the old terms, preserving any balance above
    ///         the new cap.
    /// @param  key Allowance key (unset keys start at zero balance).
    /// @param  maxRefill Refill cap (0 = `type(uint128).max`).
    /// @param  refill Amount added per full period.
    /// @param  period Refill interval in seconds (0 = no refills).
    function updateAllowance(
        bytes32 key,
        uint128 maxRefill,
        uint128 refill,
        uint64 period
    ) external onlyOwner {
        maxRefill = maxRefill != 0 ? maxRefill : type(uint128).max;

        // Accrue under the old terms, then restart the clock unless the
        // schedule starts in the future.
        (uint128 balance, uint64 timestamp) = allowances[key].accrue(
            uint64(block.timestamp)
        );
        if (timestamp < block.timestamp) timestamp = uint64(block.timestamp);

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

    /// @notice Sets the stateless condition evaluator contract.
    /// @param  evaluator_ Evaluator contract address.
    function setEvaluator(address evaluator_) external onlyOwner {
        _requireNonZeroAddress(evaluator_);
        require(evaluator_.code.length != 0, EvaluatorNotAContract(evaluator_));
        evaluator = evaluator_;
        emit SetEvaluator(evaluator_);
    }

    /// @notice Sets the unwrap adapter for a target and selector.
    /// @param  to Target of the call.
    /// @param  selector Function selector.
    /// @param  adapter Unwrapper contract address (`address(0)` = remove).
    function setTransactionUnwrapper(
        address to,
        bytes4 selector,
        address adapter
    ) external onlyOwner {
        unwrappers[bytes20(to) | (bytes32(selector) >> 160)] = adapter;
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

    function _requireNonZeroAddress(address targetAddress) internal pure {
        require(targetAddress != address(0), ZeroAddressNotAllowed());
    }
}
