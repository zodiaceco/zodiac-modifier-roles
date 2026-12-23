// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../interfaces/IEvaluator.sol";

import "./Authorization.sol";
import {Settlement} from "./Settlement.sol";

/**
 * @title Execution - Role-authorized transaction entrypoints.
 *
 * @dev   Every entrypoint runs the same lifecycle:
 *          1. Check that `msg.sender` is an enabled module with `moduleOnly`,
 *             which also checks the pause state and prevents reentrancy.
 *          2. Authorize via `_authorize`; reverts on membership, permission,
 *             unwrapper, or condition failure.
 *          3. Forward to `target`; if `target` reverts, the revert propagates
 *             and all state changes roll back.
 *          4. Settle allowance and membership usage only if `target` returns
 *             `true`; reverts with `AllowanceExceeded` if an allowance cannot
 *             cover its consumption.
 */
abstract contract Execution is Authorization, Settlement {
    /**
     * @notice Executes a transaction using `msg.sender`'s default role.
     *
     * @dev    Reverts with `NoDefaultRole` if `msg.sender` has no default
     *         role.
     *
     *         Returns `false` without settling if `target` returns `false`.
     *
     * @param  to Destination address.
     * @param  value Amount of ETH to send, in wei.
     * @param  data Transaction calldata.
     * @param  operation Call or delegatecall.
     * @return success Whether `target` reported success.
     */
    function execTransactionFromModule(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation
    ) public override moduleOnly returns (bool success) {
        bytes32 roleKey = defaultRoles[msg.sender];
        require(roleKey != 0, NoDefaultRole());
        Consumption[] memory consumptions = _authorize(
            roleKey,
            msg.sender,
            to,
            value,
            data,
            operation
        );
        success = IAvatar(target).execTransactionFromModule(
            to,
            value,
            data,
            operation
        );
        if (success) {
            _settle(roleKey, msg.sender, consumptions);
        }
    }

    /**
     * @notice Executes a transaction using `msg.sender`'s default role and
     *         returns data.
     *
     * @dev    Reverts with `NoDefaultRole` if `msg.sender` has no default
     *         role.
     *
     *         Returns `false` and the inner call's revert data without
     *         settling if `target` returns `false`.
     *
     * @param  to Destination address.
     * @param  value Amount of ETH to send, in wei.
     * @param  data Transaction calldata.
     * @param  operation Call or delegatecall.
     * @return success Whether `target` reported success.
     * @return returnData Data returned by `target` (revert data on failure).
     */
    function execTransactionFromModuleReturnData(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation
    )
        public
        override
        moduleOnly
        returns (bool success, bytes memory returnData)
    {
        bytes32 roleKey = defaultRoles[msg.sender];
        require(roleKey != 0, NoDefaultRole());
        Consumption[] memory consumptions = _authorize(
            roleKey,
            msg.sender,
            to,
            value,
            data,
            operation
        );
        (success, returnData) = IAvatar(target)
            .execTransactionFromModuleReturnData(to, value, data, operation);
        if (success) {
            _settle(roleKey, msg.sender, consumptions);
        }
    }

    /**
     * @notice Executes a transaction under `roleKey` for `msg.sender`.
     *
     * @dev    Reverts with `ModuleTransactionFailed` if `target` returns
     *         `false`.
     *
     * @param  to Destination address.
     * @param  value Amount of ETH to send, in wei.
     * @param  data Transaction calldata.
     * @param  operation Call or delegatecall.
     * @param  roleKey Role used to authorize the transaction.
     * @return returnData Data returned by `target` on success.
     */
    function execTransactionWithRole(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        bytes32 roleKey
    ) external moduleOnly returns (bytes memory returnData) {
        Consumption[] memory consumptions = _authorize(
            roleKey,
            msg.sender,
            to,
            value,
            data,
            operation
        );
        bool success;
        (success, returnData) = IAvatar(target)
            .execTransactionFromModuleReturnData(to, value, data, operation);
        require(success, ModuleTransactionFailed(returnData));
        _settle(roleKey, msg.sender, consumptions);
    }
}
