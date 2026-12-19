// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "../interfaces/IEvaluator.sol";
import "../interfaces/ITransactionUnwrapper.sol";

import "./RolesStorage.sol";

/**
 * @title Authorization - Checks each call against a single role permission.
 *
 * @dev   Runs in three steps:
 *
 *          1. Permission resolution — resolve one permission for the call
 *                                     (most specific first: per-function,
 *                                      target-wide, or global)
 *          2. Execution options     — check ETH sending and delegatecall
 *          3. Condition evaluation  — check the call against its condition
 *
 *        Steps 2 and 3 check only the single permission selected in step 1;
 *        rejection reverts without trying a less specific permission.
 */
abstract contract Authorization is RolesStorage {
    function _authorize(
        bytes32 roleKey,
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation
    ) internal view returns (Consumption[] memory consumptions) {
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
            if (unwrapped.length == 0) {
                revert MalformedMultiEntrypoint();
            }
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

    /// @dev Checks one call, either standalone or part of a bundle.
    function _authorizeCall(
        bytes32 roleKey,
        Transaction memory transaction,
        bytes calldata data,
        Consumption[] memory consumptions
    ) private view returns (Consumption[] memory) {
        if (data.length != 0 && data.length < 4) {
            revert FunctionSignatureTooShort();
        }

        /**
         * Step 1. Permission resolution
         */
        uint256 permission = _resolvePermission(
            roles[roleKey],
            transaction.to,
            data
        );
        // Both an unset permission and an explicit deny have a zero pointer.
        if (uint160(permission) == 0) {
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
            if (evaluator_.code.length == 0) {
                revert EvaluatorNotAContract(evaluator_);
            }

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
     * @dev Returns the most specific non-zero permission for a call:
     *
     *        1. Per-function  `role.functions[to][selector]`
     *        2. Per-target    `role.targets[to]`
     *        3. Global        `role.globalFunctions[selector]`
     *
     *      Empty calldata has no selector and checks only (2).
     *      A deny is non-zero and stops lookup just like a grant.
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

        // Global permissions never apply to protected addresses.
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
        return unwrappers[_unwrapperKey(to, bytes4(data))];
    }
}
