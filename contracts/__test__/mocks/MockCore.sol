// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operation} from "@zodiaceco/core-contracts/contracts/core/Operation.sol";

import {Consumption, IEvaluator, IRolesCore} from "../../IEvaluator.sol";

/// @dev Minimal Core mock exposing `avatar()` and `accruedAllowance()` and
///      forwarding `evaluate` to an `IEvaluator` so `msg.sender` is a Core
///      contract.
contract MockCore is IRolesCore {
    struct MockAllowance {
        uint128 balance;
        uint64 timestamp;
    }

    address public avatar;
    mapping(bytes32 => MockAllowance) private _allowances;

    constructor(address initialAvatar) {
        avatar = initialAvatar;
    }

    function setAvatar(address newAvatar) external {
        avatar = newAvatar;
    }

    function setAllowance(
        bytes32 allowanceKey,
        uint128 balance,
        uint64 timestamp
    ) external {
        _allowances[allowanceKey] = MockAllowance(balance, timestamp);
    }

    function accruedAllowance(
        bytes32 allowanceKey
    ) external view returns (uint128 balance, uint64 timestamp) {
        MockAllowance memory allowance = _allowances[allowanceKey];
        return (allowance.balance, allowance.timestamp);
    }

    function evaluate(
        IEvaluator evaluator,
        uint256 scopeConfig,
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        Consumption[] calldata consumptions
    ) external view returns (uint8 status, Consumption[] memory next) {
        return
            evaluator.evaluate(
                scopeConfig,
                to,
                value,
                data,
                operation,
                consumptions
            );
    }
}
