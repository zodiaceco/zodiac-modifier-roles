// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "@zodiaceco/core-contracts/contracts/core/Modifier.sol";

import {Allowance} from "./libraries/Allowance.sol";

import "./types/ICoreError.sol";
import "./types/ICoreEvent.sol";
import "./types/CoreTypes.sol";

/**
 * @title RolesStorage - Shared storage layout for the Zodiac Roles Modifier.
 */
abstract contract RolesStorage is Modifier, ICoreEvent, ICoreError {
    mapping(bytes32 roleKey => Role) internal roles;
    mapping(bytes32 allowanceKey => Allowance) internal allowances;
    /// Key is the target address followed by the selector and eight zero bytes.
    mapping(bytes32 unwrapperKey => address adapter) public unwrappers;
    mapping(address module => bytes32 roleKey) public defaultRoles;
    address public evaluator;
}
