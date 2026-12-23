// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../interfaces/IEvaluator.sol";

import "./RolesStorage.sol";

/**
 * @title Settlement - Applies allowance and membership usage after successful
 *        execution.
 */
abstract contract Settlement is RolesStorage {
    /// @dev Settles allowance consumption and membership use from post-call
    ///      storage.
    function _settle(
        bytes32 roleKey,
        address module,
        Consumption[] memory consumptions
    ) internal {
        for (uint256 i; i < consumptions.length; ++i) {
            Consumption memory c = consumptions[i];
            _settleAllowance(c.allowanceKey, c.consumed);
        }
        _settleMembership(roleKey, module);
    }

    /// @dev Consumes against post-call storage so in-call allowance changes
    ///      and repeated keys are both respected. Reverts with
    ///      `AllowanceExceeded` if `consumed` exceeds the accrued balance.
    function _settleAllowance(bytes32 allowanceKey, uint128 consumed) private {
        (bool ok, uint128 remaining) = allowances[allowanceKey].consume(
            consumed
        );
        require(ok, AllowanceExceeded(allowanceKey));
        emit ConsumeAllowance(allowanceKey, consumed, remaining);
    }

    /// @dev Charges one use per top-level execution, including unwrapped
    ///      batches. Re-reads membership in case the call revoked, renounced,
    ///      or updated it; skips cleared or unlimited memberships.
    function _settleMembership(bytes32 roleKey, address module) private {
        Membership memory m = roles[roleKey].members[module];
        if (m.usesLeft == type(uint128).max || m.usesLeft == 0) return;

        if (m.usesLeft > 1) {
            m.usesLeft -= 1;
            roles[roleKey].members[module] = m;
            emit UpdateRole(roleKey, module, m.start, m.end, m.usesLeft);
        } else {
            delete roles[roleKey].members[module];
            emit RevokeRole(roleKey, module);
        }
    }
}
