// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Operation} from "@gnosis-guild/zodiac-core/contracts/core/Operation.sol";

/**
 * @title IEvaluator
 * @notice Stateless condition evaluator invoked via staticcall by Roles Core.
 */
interface IEvaluator {
    /**
     * @notice Evaluates the condition tree referenced by `scopeConfig` against
     *         the transaction and running allowance consumptions.
     *
     * @param scopeConfig  Packed scope config (options << 160 | pointer).
     * @param to           Destination address of the transaction.
     * @param value        Ether value of the transaction.
     * @param data         Calldata of the transaction.
     * @param operation    Call or DelegateCall.
     * @param consumptions Allowances consumed so far (e.g. in a bundle).
     *
     * @return             Evaluation result: `status == 0` with updated
     *                     consumptions, or a violation code and location.
     */
    function evaluate(
        uint256 scopeConfig,
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        Consumption[] calldata consumptions
    ) external view returns (Result memory);
}

/**
 * @title IRolesCore
 * @notice Read-only view interface exposed by Roles Core for stateless
 *         Evaluators and custom conditions.
 */
interface IRolesCore {
    function avatar() external view returns (address);

    function accruedAllowance(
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
    uint64 timestamp;
}

/// @dev Evaluation outcome returned by an Evaluator.
///      - On pass (`status == 0`): `consumptions` holds the updated allowance
///        consumptions.
///      - On failure (`status != 0`): `status` is an Evaluator-defined
///        violation code, with `violatedNodeIndex` and `calldataOffset`
///        locating the failure (`consumptions` is empty).
struct Result {
    uint8 status;
    uint256 violatedNodeIndex;
    uint256 calldataOffset;
    Consumption[] consumptions;
}
