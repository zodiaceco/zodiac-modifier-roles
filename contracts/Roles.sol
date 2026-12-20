// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Configuration} from "./core/Configuration.sol";
import {Execution} from "./core/Execution.sol";
import {Views} from "./core/Views.sol";

/**
 * @title Zodiac Roles Mod - granular, role-based access control and policy
 *        engine for onchain accounts
 */
contract Roles is Configuration, Execution, Views {
    string public constant VERSION = "3.0.0";

    /// @dev Initializes the master copy so its `setUp` always reverts.
    constructor() initializer {}

    /**
     * @notice Initializes a proxy once.
     *
     * @dev    Reverts if already initialized, including on the master copy.
     *
     * @param  initParams ABI-encoded `(owner, avatar, target, evaluator)`
     */
    function setUp(
        bytes memory initParams
    ) public virtual override initializer {
        (
            address _owner,
            address _avatar,
            address _target,
            address _evaluator
        ) = abi.decode(initParams, (address, address, address, address));
        _requireNonZeroAddress(_owner);
        _requireNonZeroAddress(_avatar);
        _requireNonZeroAddress(_target);
        _requireNonZeroAddress(_evaluator);
        _transferOwnership(_owner);
        avatar = _avatar;
        target = _target;
        evaluator = _evaluator;

        setupModules();

        emit RolesModSetup(
            msg.sender,
            _owner,
            _avatar,
            _target,
            _evaluator,
            VERSION
        );
    }
}
