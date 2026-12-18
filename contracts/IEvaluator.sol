// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operation} from "@zodiaceco/core-contracts/contracts/core/Operation.sol";

/**
 * @title IEvaluator - Stateless condition evaluator invoked via staticcall by
 *        Roles Core.
 */
interface IEvaluator {
    /**
     * @notice Evaluates the condition at `conditionPointer` against the
     *         transaction and running allowance consumptions.
     *
     * @param  conditionPointer Address storing the packed condition.
     * @param  to               Destination address of the transaction.
     * @param  value            Ether value of the transaction.
     * @param  data             Calldata of the transaction.
     * @param  operation        Call or DelegateCall.
     * @param  consumptions     Allowances consumed so far (e.g. in a bundle).
     *
     * @return status           `0` if the condition passes, otherwise an
     *                          Evaluator-defined violation code.
     * @return next             Updated consumptions on pass, empty on failure.
     */
    function evaluate(
        address conditionPointer,
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        Consumption[] calldata consumptions
    ) external view returns (uint8 status, Consumption[] memory next);
}

/**
 * @title IRolesCore - Read-only view interface exposed by Roles Core for
 *        stateless Evaluators.
 * @dev   Evaluators that use the From operand also read `avatar()` via staticcall.
 */
interface IRolesCore {
    /// @dev Returns the balance and timestamp after accruing full periods.
    function allowance(
        bytes32 allowanceKey
    ) external view returns (uint128 balance, uint64 timestamp);
}

/*//////////////////////////////////////////////////////////////
                             TYPES
//////////////////////////////////////////////////////////////*/

struct Consumption {
    bytes32 allowanceKey;
    uint128 balance;
    uint128 consumed;
}
