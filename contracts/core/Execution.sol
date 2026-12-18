// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "./Authorization.sol";
import "./Settlement.sol";

import {RoleTx} from "./libraries/RoleTx.sol";
import {Consumption} from "../IEvaluator.sol";

/**
 * @title Execution - Executes transactions under a module's default or
 *        explicitly selected role.
 */
abstract contract Execution is Authorization, Settlement {
    /*//////////////////////////////////////////////////////////////
                      STANDARD EXECUTION (IAvatar)
    //////////////////////////////////////////////////////////////*/

    /// @dev    Passes a transaction to the modifier using the caller's default
    ///         role. Returns false, without reverting, if the inner execution
    ///         fails.
    /// @param  to Destination address of module transaction
    /// @param  value Ether value of module transaction
    /// @param  data Data payload of module transaction
    /// @param  operation Operation type of module transaction
    /// @notice Can only be called by enabled modules
    function execTransactionFromModule(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation
    ) public override nonReentrant moduleOnly returns (bool success) {
        (success, ) = _exec(to, value, data, operation, _defaultRole());
    }

    /// @dev    Passes a transaction to the modifier using the caller's default
    ///         role. Returns false and the revert data, without reverting, if
    ///         the inner execution fails.
    /// @param  to Destination address of module transaction
    /// @param  value Ether value of module transaction
    /// @param  data Data payload of module transaction
    /// @param  operation Operation type of module transaction
    /// @notice Can only be called by enabled modules
    function execTransactionFromModuleReturnData(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation
    )
        public
        override
        nonReentrant
        moduleOnly
        returns (bool success, bytes memory returnData)
    {
        return _exec(to, value, data, operation, _defaultRole());
    }

    /*//////////////////////////////////////////////////////////////
                           ROLE EXECUTION
    //////////////////////////////////////////////////////////////*/

    /// @dev    Passes a transaction to the modifier assuming the specified
    ///         role. Reverts with ModuleTransactionFailed(returnData) if the
    ///         inner execution fails.
    /// @param  to Destination address of module transaction
    /// @param  value Ether value of module transaction
    /// @param  data Data payload of module transaction
    /// @param  operation Operation type of module transaction
    /// @param  roleKey Identifier of the role to assume for this transaction
    /// @return returnData Data returned by the inner execution
    /// @notice Can only be called by enabled modules
    function execTransactionWithRole(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        bytes32 roleKey
    ) external nonReentrant moduleOnly returns (bytes memory returnData) {
        return _execOrRevert(to, value, data, operation, roleKey);
    }

    /// @dev    Relayed variant of execTransactionWithRole, signed by an enabled
    ///         module (EIP-712 over RoleTx, EOA or ERC-1271). Reverts with
    ///         ModuleTransactionFailed(returnData) if the inner execution
    ///         fails, leaving the signature unconsumed.
    /// @param  roleTx The signed transaction
    /// @param  signature Signature by the module over the EIP-712 digest of
    ///         roleTx
    /// @return returnData Data returned by the inner execution
    function execTransactionWithRoleSigned(
        RoleTx calldata roleTx,
        bytes calldata signature
    )
        external
        nonReentrant
        moduleOnlySigned(roleTx.hashStruct(), signature)
        returns (bytes memory returnData)
    {
        address signer = sentOrSignedByModule();
        if (signer != roleTx.module) {
            revert NotAuthorized(signer);
        }
        if (block.timestamp > roleTx.deadline) {
            revert SignatureExpired();
        }
        return
            _execOrRevert(
                roleTx.to,
                roleTx.value,
                roleTx.data,
                roleTx.operation,
                roleTx.roleKey
            );
    }

    /*//////////////////////////////////////////////////////////////
                               INTERNALS
    //////////////////////////////////////////////////////////////*/

    function _authenticate(
        bytes32 roleKey
    ) private view returns (address module) {
        // Never authorize the zero role
        if (roleKey == 0) {
            revert NoMembership();
        }

        module = sentOrSignedByModule();
        Membership memory m = roles[roleKey].members[module];
        if (m.usesLeft == 0) {
            revert NoMembership();
        }
        if (block.timestamp < m.start) {
            revert MembershipNotYetValid();
        }
        if (block.timestamp > m.end) {
            revert MembershipExpired();
        }
    }

    /// @dev Does not revert if the inner execution fails, for IAvatar
    ///      compatibility.
    function _exec(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        bytes32 roleKey
    ) private returns (bool success, bytes memory returnData) {
        address module = _authenticate(roleKey);
        Consumption[] memory consumptions = _authorize(
            roleKey,
            to,
            value,
            data,
            operation
        );

        (success, returnData) = IAvatar(target)
            .execTransactionFromModuleReturnData(to, value, data, operation);

        if (success) {
            _settle(module, roleKey, consumptions);
        }
    }

    /// @dev Reverts if the inner execution fails.
    function _execOrRevert(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        bytes32 roleKey
    ) private returns (bytes memory returnData) {
        bool success;
        (success, returnData) = _exec(to, value, data, operation, roleKey);
        if (!success) {
            revert ModuleTransactionFailed(returnData);
        }
    }

    function _defaultRole() private view returns (bytes32 roleKey) {
        // Only direct IAvatar calls use a default role, so
        // sentOrSignedByModule() would always return msg.sender here.
        roleKey = defaultRoles[msg.sender];
        if (roleKey == 0) {
            revert NoDefaultRole();
        }
    }
}
