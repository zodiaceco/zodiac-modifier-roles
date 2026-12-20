// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "../interfaces/IEvaluator.sol";
import "../interfaces/ITransactionUnwrapper.sol";

import "./RolesStorage.sol";

/**
 * @title Authorization - Checks membership and role permissions.
 */
abstract contract Authorization is RolesStorage {
    /// @dev Checks `module`'s membership in `roleKey` and authorizes the call
    ///      (or each unwrapped inner call), returning accumulated allowance
    ///      consumptions.
    function _authorize(
        bytes32 roleKey,
        address module,
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation
    ) internal view returns (Consumption[] memory consumptions) {
        _requireMembership(roleKey, module);

        address adapter = _unwrapper(to, data);
        if (adapter == address(0)) {
            return
                _authorizeCall(
                    roleKey,
                    Transaction(to, value, operation),
                    data,
                    consumptions
                );
        }

        // Check each inner call, tracking allowance use across the bundle.
        try
            ITransactionUnwrapper(adapter).unwrap(to, value, data, operation)
        returns (Unwrapped[] memory unwrapped) {
            require(unwrapped.length != 0, MalformedMultiEntrypoint());
            for (uint256 i; i < unwrapped.length; ++i) {
                Unwrapped memory entry = unwrapped[i];
                consumptions = _authorizeCall(
                    roleKey,
                    entry.transaction,
                    data[entry.offset:entry.offset + entry.length],
                    consumptions
                );
            }
        } catch {
            revert MalformedMultiEntrypoint();
        }
    }

    function _requireMembership(bytes32 roleKey, address module) private view {
        // Never authorize the zero role
        require(roleKey != 0, NoMembership());
        Membership memory m = roles[roleKey].members[module];
        require(m.usesLeft != 0, NoMembership());
        require(block.timestamp >= m.start, MembershipNotYetValid());
        require(block.timestamp <= m.end, MembershipExpired());
    }

    /**
     * @dev Checks one call against a single role permission.
     *
     *        1. Permission resolution — check per-function, then target-wide,
     *                                   then global entries
     *        2. Execution options     — check ETH sending and delegatecall
     *        3. Condition evaluation  — evaluate the permission's condition
     *
     *      Steps 2 and 3 use only the permission selected in step 1.
     *      If either check fails, revert without trying a fallback.
     */
    function _authorizeCall(
        bytes32 roleKey,
        Transaction memory transaction,
        bytes calldata data,
        Consumption[] memory consumptions
    ) private view returns (Consumption[] memory) {
        require(
            data.length == 0 || data.length >= 4,
            FunctionSignatureTooShort()
        );

        /**
         * Step 1. Permission resolution
         */
        uint256 permission = _resolvePermission(
            roles[roleKey],
            transaction.to,
            data
        );
        if (permission == 0) {
            revert TransactionNotAllowed(transaction.to, bytes4(data));
        }

        /**
         * Step 2. Execution options
         */
        {
            uint256 options = permission >> 160;
            if (
                transaction.value > 0 &&
                options & uint256(ExecutionOptions.Send) == 0
            ) {
                revert SendNotAllowed(transaction.to);
            }
            if (
                transaction.operation == Operation.DelegateCall &&
                options & uint256(ExecutionOptions.DelegateCall) == 0
            ) {
                revert DelegateCallNotAllowed(transaction.to);
            }
        }

        /**
         * Step 3. Condition evaluation
         */
        {
            address evaluator_ = evaluator;
            require(
                evaluator_.code.length != 0,
                EvaluatorNotAContract(evaluator_)
            );

            uint8 status;
            (status, consumptions) = IEvaluator(evaluator_).evaluate(
                address(uint160(permission)),
                transaction.to,
                transaction.value,
                data,
                consumptions
            );
            if (status != 0) {
                revert ConditionViolation(status);
            }
        }

        return consumptions;
    }

    /**
     * @dev Returns the first configured permission in this order:
     *
     *        1. Per-function  `role.functions[to][selector]`
     *        2. Per-target    `role.targets[to]`
     *        3. Global        `role.globalFunctions[selector]`
     *
     *      Empty calldata has no selector and checks only (2).
     *      Returns zero if no permission applies.
     */
    function _resolvePermission(
        Role storage role,
        address to,
        bytes calldata data
    ) private view returns (uint256 permission) {
        // Empty calldata has no selector, even if 0x00000000 is allowed.
        if (data.length < 4) return role.targets[to];

        bytes4 selector = bytes4(data);

        permission = role.functions[to][selector];
        if (permission != 0) return permission;

        permission = role.targets[to];
        if (permission != 0) return permission;

        // Global functions never apply to protected addresses.
        if (
            to == address(0) ||
            to == address(this) ||
            to == avatar ||
            to == target
        ) {
            return 0;
        }

        permission = role.globalFunctions[selector];
    }

    function _unwrapper(
        address to,
        bytes calldata data
    ) private view returns (address) {
        if (data.length < 4) return address(0);
        return unwrappers[bytes20(to) | (bytes32(bytes4(data)) >> 160)];
    }
}
