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
 * @dev   See `Authorization` for lookup order and `CoreTypes` for layouts.
 *
 *        ┌────────────────────────┬────────────────────────────────────────┐
 *        │ Setter                 │ Effect                                 │
 *        ├────────────────────────┼────────────────────────────────────────┤
 *        │ allowTarget            │ set    targets[to].permission          │
 *        │ revokeTarget           │ clear  targets[to].permission          │
 *        │                        │        increment the target version    │
 *        │ allowFunction          │ set    targets[to].functions[selector] │
 *        │ revokeFunction         │ delete targets[to].functions[selector] │
 *        │ allowFunctionGlobally  │ set    globalFunctions[selector]       │
 *        │ revokeFunctionGlobally │ delete globalFunctions[selector]       │
 *        └────────────────────────┴────────────────────────────────────────┘
 *
 *        `allowFunction` and `revokeFunction` revert with `TargetAlreadyAllowed`
 *        while a target-wide permission is set; call `revokeTarget` first.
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

    /// @dev   Sets the stateless condition evaluator contract used by this mod.
    /// @param _evaluator Address of the Evaluator contract.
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

    /// @dev   Grants a role to a module with optional session parameters.
    /// @param roleKey Role to grant.
    /// @param module Module to grant the role to.
    /// @param startTimestamp Start timestamp (0 = immediately valid).
    /// @param endTimestamp End timestamp (0 = never expires).
    /// @param usesLeft Number of uses (0 = unlimited).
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

    /// @dev   Sets the default role used for a module if it calls
    ///        execTransactionFromModule() or
    ///        execTransactionFromModuleReturnData().
    /// @param roleKey Role to be set as default.
    /// @param module Address of the module on which to set default role.
    function setDefaultRole(
        bytes32 roleKey,
        address module
    ) external onlyOwner {
        defaultRoles[module] = roleKey;
        emit SetDefaultRole(roleKey, module);
    }

    /*//////////////////////////////////////////////////////////////
                         TARGET PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @dev   Sets one permission for all selectors and empty calldata,
    ///        overriding any per-function or global permissions on this target.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target to allow.
    /// @param condition Packed condition; empty bytes means no condition check
    ///        (always passes). Stored without validation — validate and pack
    ///        off-chain via `Evaluator.pack`.
    /// @param options Whether calls may send ETH or use delegatecall.
    function allowTarget(
        bytes32 roleKey,
        address targetAddress,
        bytes calldata condition,
        ExecutionOptions options
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        uint256 version =
            roles[roleKey].targets[targetAddress].permission &
                PERMISSION_VERSION_MASK;

        roles[roleKey].targets[targetAddress].permission =
            version | _storePermission(condition, options);

        emit AllowTarget(roleKey, targetAddress, condition, options);
    }

    /// @dev   Removes the target-wide permission and invalidates every
    ///        per-function permission on this target. Global permissions
    ///        may still authorize calls.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target to revoke.
    function revokeTarget(
        bytes32 roleKey,
        address targetAddress
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        uint256 version =
            roles[roleKey].targets[targetAddress].permission &
                PERMISSION_VERSION_MASK;

        // Clear the target-wide permission and bump the version.
        roles[roleKey].targets[targetAddress].permission =
            version + PERMISSION_VERSION_STEP;

        emit RevokeTarget(roleKey, targetAddress);
    }

    /*//////////////////////////////////////////////////////////////
                        FUNCTION PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @dev   Sets a permission for one selector at the target's current
    ///        version. Revoke any target-wide permission first.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target of the call.
    /// @param selector Function selector.
    /// @param condition Packed condition; empty bytes means no condition check
    ///        (always passes). Stored without validation — validate and pack
    ///        off-chain via `Evaluator.pack`.
    /// @param options Whether calls may send ETH or use delegatecall.
    function allowFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector,
        bytes calldata condition,
        ExecutionOptions options
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        uint256 permission = roles[roleKey].targets[targetAddress].permission;
        if (uint160(permission) != 0) {
            revert TargetAlreadyAllowed(targetAddress);
        }

        uint256 version = permission & PERMISSION_VERSION_MASK;

        roles[roleKey].targets[targetAddress].functions[selector] =
            version | _storePermission(condition, options);

        emit AllowFunction(
            roleKey,
            targetAddress,
            selector,
            condition,
            options
        );
    }

    /// @dev   Sets the fallback for this selector across all targets.
    ///        Only zero-value `Operation.Call` transactions qualify.
    /// @param roleKey Role to configure.
    /// @param selector Function selector.
    /// @param condition Packed condition; empty bytes means no condition check
    ///        (always passes). Stored without validation — validate and pack
    ///        off-chain via `Evaluator.pack`.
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

    /// @dev   Removes the target's permission for this selector. Revoke any
    ///        target-wide permission first. A global permission for the
    ///        selector may now apply.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target of the call.
    /// @param selector Function selector.
    function revokeFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);

        TargetPermissions storage config = roles[roleKey].targets[
            targetAddress
        ];
        if (uint160(config.permission) != 0) {
            revert TargetAlreadyAllowed(targetAddress);
        }
        delete config.functions[selector];

        emit RevokeFunction(roleKey, targetAddress, selector);
    }

    /// @dev   Removes the global permission for this selector.
    /// @param roleKey Role to configure.
    /// @param selector Function selector.
    function revokeFunctionGlobally(
        bytes32 roleKey,
        bytes4 selector
    ) external onlyOwner {
        delete roles[roleKey].globalFunctions[selector];
        emit RevokeFunctionGlobally(roleKey, selector);
    }

    /*//////////////////////////////////////////////////////////////
                             ALLOWANCES
    //////////////////////////////////////////////////////////////*/

    /// @dev   Sets an allowance's balance and refill schedule, overwriting any
    ///        existing configuration.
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
    ///        the new cap), drops any partial period, and starts the new
    ///        schedule now or at the stored timestamp, whichever is later.
    /// @param key Allowance key (unset keys start with zero balance).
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

    /// @dev Stores the condition and packs its pointer with the execution options.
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
