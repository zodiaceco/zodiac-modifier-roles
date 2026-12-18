// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Setup} from "./core/Setup.sol";
import {Execution} from "./core/Execution.sol";

import {Views} from "./core/Views.sol";

/**
 * @title Zodiac Roles Mod - granular, role-based access control and policy
 *        engine for onchain accounts
 */
contract Roles is Setup, Execution, Views {
    /// @param _owner Address of the owner
    /// @param _avatar Address of the avatar (e.g. a Gnosis Safe)
    /// @param _target Address of the contract that will call exec function
    /// @param _evaluator Address of the stateless condition evaluator contract
    constructor(
        address _owner,
        address _avatar,
        address _target,
        address _evaluator
    ) {
        bytes memory initParams = abi.encode(
            _owner,
            _avatar,
            _target,
            _evaluator
        );
        setUp(initParams);
    }
}
