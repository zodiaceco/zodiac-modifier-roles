// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "../interfaces/IEvaluator.sol";
import "../interfaces/ITransactionUnwrapper.sol";

import "./Storage.sol";

/**
 * @title Authorization - Checks each call against a single role permission.
 *
 * @dev   Runs in three steps:
 *
 *          1. Permission resolution — resolve one `permission` for the call
 *                                     (includes options and condition)
 *          2. Execution options     — check ETH sending and delegatecall
 *          3. Condition evaluation  — check the call against its condition
 *
 *        Step 1 looks up one `permission` according to the target's configured
 *        clearance level in the following order (`*` = wildcard):
 *
 *          clearance[to]
 *            Target   ──▶ [to:*]
 *            Function ──▶ [to:selector] ──(if unset)──┐
 *            None     ────────────────────────────────┴─▶ [*:selector] (global)
 *
 *        If a `permission` is resolved in step 1 but its options (2) or
 *        condition (3) reject the call, fallback is not considered: fallback
 *        is contained within step 1, only during initial resolution.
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
        uint256 permission = _permission(roles[roleKey], transaction.to, data);
        if (permission == 0) {
            revert TransactionNotAllowed(transaction.to, bytes4(data));
        }

        /**
         * Step 2. Execution options
         */
        {
            uint256 options = permission >> 160;
            if (
                options & uint256(ExecutionOptions.Send) == 0 &&
                transaction.value > 0
            ) {
                revert SendNotAllowed(transaction.to);
            }
            if (
                options & uint256(ExecutionOptions.DelegateCall) == 0 &&
                transaction.operation == Operation.DelegateCall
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
                transaction.operation,
                consumptions
            );

            if (status != 0) {
                revert ConditionViolation(status);
            }
        }

        return consumptions;
    }

    /// @dev Returns zero when no permission applies at the current clearance.
    function _permission(
        Role storage role,
        address to,
        bytes calldata data
    ) private view returns (uint256 permission) {
        Clearance clearance = role.clearance[to];

        if (clearance == Clearance.Target) {
            return role.permissions[_targetKey(to)];
        }

        // Empty calldata has no selector, even if 0x00000000 is allowed.
        if (data.length < 4) return 0;

        bytes4 selector = bytes4(data);
        if (clearance == Clearance.Function) {
            permission = role.permissions[_functionKey(to, selector)];
        }

        if (permission == 0) {
            permission = role.permissions[_globalFunctionKey(selector)];
        }
    }

    function _unwrapper(
        address to,
        bytes calldata data
    ) private view returns (address) {
        if (data.length < 4) return address(0);
        return unwrappers[_unwrapperKey(to, bytes4(data))];
    }
}
