// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "./Accrual.sol";
import "./ExtCode.sol";
import "./Storage.sol";

/**
 * @title Setup - Owner configuration of roles, permissions, allowances, and
 *        unwrappers.
 *
 * @dev   Permissions write `clearance[to]` and `scopeConfig[key]` on a role.
 *        See `Authorization` for lookup order and `CoreTypes` for layouts.
 *
 *        ┌────────────────────────┬────────────────┬──────────────────────────┐
 *        │ Setter                 │ Sets clearance │ Updates scopeConfig[key] │
 *        ├────────────────────────┼────────────────┼──────────────────────────┤
 *        │ allowTarget            │ Target         │ set    [target:*]        │
 *        │ scopeTarget            │ Function       │ —                        │
 *        │ revokeTarget           │ None           │ —                        │
 *        │ allowFunction          │ —              │ set    [target:selector] │
 *        │ revokeFunction         │ —              │ delete [target:selector] │
 *        │ allowFunctionGlobally  │ —              │ set    [*:selector]      │
 *        │ revokeFunctionGlobally │ —              │ delete [*:selector]      │
 *        └────────────────────────┴────────────────┴──────────────────────────┘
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
    /// @param module Module to grant the role to.
    /// @param roleKey Role to grant.
    /// @param startTimestamp Start timestamp (0 = immediately valid).
    /// @param endTimestamp End timestamp (0 = never expires).
    /// @param usesLeft Number of uses (0 = unlimited).
    function grantRole(
        address module,
        bytes32 roleKey,
        uint64 startTimestamp,
        uint64 endTimestamp,
        uint128 usesLeft
    ) public onlyOwner {
        endTimestamp = endTimestamp != 0 ? endTimestamp : type(uint64).max;
        usesLeft = usesLeft != 0 ? usesLeft : type(uint128).max;
        roles[roleKey].members[module] =
            (uint256(startTimestamp) << 192) |
            (uint256(endTimestamp) << 128) |
            uint256(usesLeft);
        if (!isModuleEnabled(module)) {
            enableModule(module);
        }
        emit GrantRole(roleKey, module, startTimestamp, endTimestamp, usesLeft);
    }

    /// @dev   Revokes a role from a module.
    /// @param module Module to revoke the role from.
    /// @param roleKey Role to revoke.
    function revokeRole(address module, bytes32 roleKey) public onlyOwner {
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
    /// @param module Module to assign roles to.
    /// @param roleKeys Roles to assign.
    /// @param memberOf true to grant, false to revoke.
    function assignRoles(
        address module,
        bytes32[] calldata roleKeys,
        bool[] calldata memberOf
    ) external onlyOwner {
        for (uint256 i; i < roleKeys.length; ++i) {
            bytes32 key = roleKeys[i];
            if (memberOf[i]) {
                grantRole(module, key, 0, 0, 0);
            } else {
                revokeRole(module, key);
            }
        }
    }

    /// @dev   Sets the default role used for a module if it calls
    ///        execTransactionFromModule() or
    ///        execTransactionFromModuleReturnData().
    /// @param module Address of the module on which to set default role.
    /// @param roleKey Role to be set as default.
    function setDefaultRole(
        address module,
        bytes32 roleKey
    ) external onlyOwner {
        defaultRoles[module] = roleKey;
        emit SetDefaultRole(module, roleKey);
    }

    /*//////////////////////////////////////////////////////////////
                         TARGET PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @dev   Sets one permission for all selectors and empty calldata.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target to allow.
    /// @param condition Packed condition buffer; empty bytes means no condition
    ///        check (always passes). Stored without validation — validate and
    ///        pack off-chain via `Evaluator.pack`.
    /// @param options Whether calls may send ETH or use delegatecall.
    function allowTarget(
        bytes32 roleKey,
        address targetAddress,
        bytes calldata condition,
        ExecutionOptions options
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);
        bytes32 key = bytes32(bytes20(targetAddress)) | bytes32(uint256(1));

        roles[roleKey].clearance[targetAddress] = Clearance.Target;
        roles[roleKey].scopeConfig[key] = _storeScopeConfig(condition, options);

        emit AllowTarget(roleKey, targetAddress, condition, options);
    }

    /// @dev   Switches the target to per-function permissions.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target to scope.
    function scopeTarget(
        bytes32 roleKey,
        address targetAddress
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);
        roles[roleKey].clearance[targetAddress] = Clearance.Function;
        emit ScopeTarget(roleKey, targetAddress);
    }

    /// @dev   Clears target clearance without deleting stored entries.
    ///        Global permissions can still authorize calls to this target.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target to revoke.
    function revokeTarget(
        bytes32 roleKey,
        address targetAddress
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);
        delete roles[roleKey].clearance[targetAddress];
        emit RevokeTarget(roleKey, targetAddress);
    }

    /*//////////////////////////////////////////////////////////////
                        FUNCTION PERMISSIONS
    //////////////////////////////////////////////////////////////*/

    /// @dev   Sets a permission for one selector on a target. It applies
    ///        only while `scopeTarget` is in effect.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target of the call.
    /// @param selector Function selector.
    /// @param condition Packed condition buffer; empty bytes means no condition
    ///        check (always passes). Stored without validation — validate and
    ///        pack off-chain via `Evaluator.pack`.
    /// @param options Whether calls may send ETH or use delegatecall.
    function allowFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector,
        bytes calldata condition,
        ExecutionOptions options
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);
        roles[roleKey].scopeConfig[
            _key(targetAddress, selector)
        ] = _storeScopeConfig(condition, options);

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
    /// @param condition Packed condition buffer; empty bytes means no condition
    ///        check (always passes). Stored without validation — validate and
    ///        pack off-chain via `Evaluator.pack`.
    function allowFunctionGlobally(
        bytes32 roleKey,
        bytes4 selector,
        bytes calldata condition
    ) external onlyOwner {
        roles[roleKey].scopeConfig[
            _key(address(0), selector)
        ] = _storeScopeConfig(condition, ExecutionOptions.None);

        emit AllowFunctionGlobally(roleKey, selector, condition);
    }

    /// @dev   Removes the target's permission for this selector.
    ///        A global permission for the selector may now apply.
    /// @param roleKey Role to configure.
    /// @param targetAddress Target of the call.
    /// @param selector Function selector.
    function revokeFunction(
        bytes32 roleKey,
        address targetAddress,
        bytes4 selector
    ) external onlyOwner {
        _requireNonZeroAddress(targetAddress);
        delete roles[roleKey].scopeConfig[_key(targetAddress, selector)];
        emit RevokeFunction(roleKey, targetAddress, selector);
    }

    /// @dev   Removes the global permission for this selector.
    /// @param roleKey Role to configure.
    /// @param selector Function selector.
    function revokeFunctionGlobally(
        bytes32 roleKey,
        bytes4 selector
    ) external onlyOwner {
        delete roles[roleKey].scopeConfig[_key(address(0), selector)];
        emit RevokeFunctionGlobally(roleKey, selector);
    }

    /*//////////////////////////////////////////////////////////////
                             ALLOWANCES
    //////////////////////////////////////////////////////////////*/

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
            refill: refill,
            maxRefill: maxRefill,
            period: period,
            timestamp: timestamp,
            balance: balance
        });
        emit SetAllowance(key, balance, maxRefill, refill, period, timestamp);
    }

    /// @dev   Updates an allowance's refill parameters going forward. Settles
    ///        the balance accrued under the old parameters without clamping it
    ///        to the new `maxRefill`, and resets the refill timestamp to the
    ///        current block timestamp (dropping any partial period) unless it
    ///        is already in the future. On a key that was never set, creates
    ///        the allowance with a zero balance.
    /// @param key The allowance key.
    /// @param maxRefill Cap at which refilling stops. Pass 0 to set to max uint128.
    /// @param refill Amount added to balance each period.
    /// @param period Refill interval in seconds. Pass 0 to disable refilling.
    function updateAllowance(
        bytes32 key,
        uint128 maxRefill,
        uint128 refill,
        uint64 period
    ) external onlyOwner {
        maxRefill = maxRefill != 0 ? maxRefill : type(uint128).max;

        // Settle what accrued under the old terms, then restart the clock
        (uint128 balance, uint64 timestamp) = Accrual.accrue(
            allowances[key],
            uint64(block.timestamp)
        );
        if (timestamp < block.timestamp) timestamp = uint64(block.timestamp);

        // New terms apply going forward
        allowances[key] = Allowance({
            refill: refill,
            maxRefill: maxRefill,
            period: period,
            balance: balance,
            timestamp: timestamp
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
        unwrappers[bytes32(bytes20(to)) | (bytes32(selector) >> 160)] = adapter;
        emit SetUnwrapAdapter(to, selector, adapter);
    }

    /*//////////////////////////////////////////////////////////////
                               INTERNALS
    //////////////////////////////////////////////////////////////*/

    /// @dev Writes `condition` to a pointer contract and packs it with
    ///      `options` into a `scopeConfig` word.
    function _storeScopeConfig(
        bytes calldata condition,
        ExecutionOptions options
    ) private returns (uint256) {
        address pointer = ExtCode.write(condition);
        return (uint256(options) << 160) | uint160(pointer);
    }

    function _requireNonZeroAddress(address targetAddress) private pure {
        if (targetAddress == address(0)) revert ZeroAddressNotAllowed();
    }
}
