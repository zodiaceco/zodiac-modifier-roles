// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "./Storage.sol";

import "../IEvaluator.sol";
import "../periphery/interfaces/ITransactionUnwrapper.sol";

/**
 * @title Authorization - Checks each call against a single role permission.
 *
 * @dev   Authorization runs in three steps:
 *
 *          1. Permission lookup — resolve one `permission` for the call
 *          2. Execution options — check ETH sending and delegatecall
 *          3. Condition         — evaluate the condition, if one is set
 *
 *        In 1, `clearance[to]` determines which permission to look up.
 *        The resolved `permission` supplies options and condition for 2 and 3.
 *
 *        Lookup order:
 *        ┌───────────┬──────────────────────────────┬─────────────────────────┐
 *        │ Clearance │ First                        │ Fallback                │
 *        ├───────────┼──────────────────────────────┼─────────────────────────┤
 *        │ Target    │ permissions[target:*]        │ permissions[*:selector] │
 *        │ Function  │ permissions[target:selector] │ permissions[*:selector] │
 *        │ None      │ —                            │ permissions[*:selector] │
 *        └───────────┴──────────────────────────────┴─────────────────────────┘
 *
 *        Fallback applies only during lookup. Once a `permission` is resolved,
 *        steps 2 and 3 run and revert on failure.
 */
abstract contract Authorization is RolesStorage {
    function _authorize(
        bytes32 roleKey,
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation
    ) internal view returns (Consumption[] memory consumptions) {
        address adapter =
            data.length >= 4 ? unwrappers[_key(to, bytes4(data))] : address(0);
        if (adapter == address(0)) {
            return
                _transaction(
                    roleKey,
                    data,
                    consumptions,
                    Transaction(to, value, operation)
                );
        }

        // Check each inner call, tracking allowance use across the bundle.
        try
            ITransactionUnwrapper(adapter).unwrap(to, value, data, operation)
        returns (UnwrappedTransaction[] memory unwrapped) {
            if (unwrapped.length == 0) {
                revert MalformedMultiEntrypoint();
            }
            for (uint256 i; i < unwrapped.length; ++i) {
                UnwrappedTransaction memory entry = unwrapped[i];
                consumptions = _transaction(
                    roleKey,
                    data[
                        entry.dataLocation:entry.dataLocation + entry.dataSize
                    ],
                    consumptions,
                    Transaction(entry.to, entry.value, entry.operation)
                );
            }
        } catch {
            revert MalformedMultiEntrypoint();
        }
    }

    /// @dev Checks one call, either standalone or part of a bundle.
    function _transaction(
        bytes32 roleKey,
        bytes calldata data,
        Consumption[] memory consumptions,
        Transaction memory transaction
    ) private view returns (Consumption[] memory) {
        Role storage role = roles[roleKey];

        if (data.length != 0 && data.length < 4) {
            revert FunctionSignatureTooShort();
        }

        // 1. Permission lookup
        Clearance clearance = role.clearance[transaction.to];
        uint256 permission;
        if (clearance == Clearance.Function) {
            // Empty calldata has no selector, even if 0x00000000 is allowed.
            permission =
                data.length >= 4
                    ? role.permissions[
                        bytes32(bytes20(transaction.to)) |
                            (bytes32(bytes4(data)) >> 160)
                    ]
                    : 0;
        } else if (clearance == Clearance.Target) {
            permission = role.permissions[
                bytes32(bytes20(transaction.to)) | bytes32(uint256(1))
            ];
        }

        if (permission == 0 && data.length >= 4) {
            permission = role.permissions[bytes32(bytes4(data)) >> 160];
        }

        if (permission == 0) {
            revert TransactionNotAllowed(transaction.to, bytes4(data));
        }

        // 2. Execution options
        {
            uint256 options = permission >> 160;
            if (options & 1 == 0 && transaction.value > 0) {
                revert SendNotAllowed(transaction.to);
            }
            if (
                options & 2 == 0 &&
                transaction.operation == Operation.DelegateCall
            ) {
                revert DelegateCallNotAllowed(transaction.to);
            }
        }

        // 3. Condition
        address _evaluator = evaluator;
        if (_evaluator.code.length == 0) {
            revert EvaluatorNotAContract(_evaluator);
        }

        uint8 status;
        (status, consumptions) = IEvaluator(_evaluator).evaluate(
            permission,
            transaction.to,
            transaction.value,
            data,
            transaction.operation,
            consumptions
        );

        if (status != 0) {
            revert ConditionViolation(status);
        }

        return consumptions;
    }
}
