// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../interfaces/IEvaluator.sol";

import "./Authorization.sol";

import {RoleTx} from "./libraries/RoleTx.sol";

/**
 * @title Execution - Executes transactions under a module's default or
 *        explicitly selected role.
 */
abstract contract Execution is Authorization {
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
            _settle(roleKey, module, consumptions);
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

    /**
     * @dev   Settles allowance consumption and membership updates after a
     *        successful execution.
     */
    function _settle(
        bytes32 roleKey,
        address module,
        Consumption[] memory consumptions
    ) private {
        uint256 count = consumptions.length;
        for (uint256 i; i < count; ++i) {
            Consumption memory consumption = consumptions[i];

            Allowance storage allowance = allowances[consumption.allowanceKey];
            (uint128 balance, uint64 timestamp) = allowance.accrue(
                uint64(block.timestamp)
            );
            if (consumption.consumed > balance) {
                revert AllowanceExceeded(consumption.allowanceKey);
            }
            uint128 updatedBalance = balance - consumption.consumed;
            allowance.commit(updatedBalance, timestamp);

            emit ConsumeAllowance(
                consumption.allowanceKey,
                consumption.consumed,
                updatedBalance
            );
        }

        /*
         * Re-read membership after execution, in case the call revoked,
         * renounced or updated it.
         *
         * Nothing to settle if it was cleared or has unlimited uses.
         */
        Membership storage m = roles[roleKey].members[module];
        uint128 usesLeft = m.usesLeft;
        if (usesLeft == 0 || usesLeft == type(uint128).max) return;

        if (usesLeft > 1) {
            usesLeft -= 1;
            m.usesLeft = usesLeft;
            emit UpdateRole(roleKey, module, m.start, m.end, usesLeft);
        } else {
            delete roles[roleKey].members[module];
            emit RevokeRole(roleKey, module);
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
