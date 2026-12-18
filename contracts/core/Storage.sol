// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "@zodiaceco/core-contracts/contracts/core/Modifier.sol";

import {Allowance} from "./libraries/Allowance.sol";

import "./types/CoreError.sol";
import "./types/CoreEvent.sol";
import "./types/CoreTypes.sol";

/**
 * @title RolesStorage - Defines shared storage for Zodiac Roles Mod
 */
abstract contract RolesStorage is Modifier, ICoreEvent, ICoreError {
    string public constant VERSION = "3.0.0";

    mapping(bytes32 => Role) internal roles;
    mapping(bytes32 => Allowance) public allowances;
    mapping(bytes32 => address) public unwrappers;
    mapping(address => bytes32) public defaultRoles;
    address public evaluator;

    // uint256 to force a separate slot and avoid packing with prev
    uint256 private transient _reentrancyGuard;

    modifier nonReentrant() {
        if (_reentrancyGuard != 0) {
            revert Reentrancy();
        }
        _reentrancyGuard = 1;
        _;
        _reentrancyGuard = 0;
    }

    function _unwrapperKey(
        address to,
        bytes4 selector
    ) internal pure returns (bytes32) {
        return bytes32(bytes20(to)) | (bytes32(selector) >> 160);
    }

    function _targetKey(address to) internal pure returns (bytes32) {
        return bytes32(bytes20(to)) | bytes32(uint256(1));
    }

    function _functionKey(
        address to,
        bytes4 selector
    ) internal pure returns (bytes32) {
        return bytes32(bytes20(to)) | (bytes32(selector) >> 160);
    }

    function _globalFunctionKey(
        bytes4 selector
    ) internal pure returns (bytes32) {
        return bytes32(selector) >> 160;
    }
}
