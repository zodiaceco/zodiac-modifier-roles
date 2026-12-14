// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operation} from "@zodiaceco/core-contracts/contracts/core/Operation.sol";

import {Consumption, IEvaluator} from "../../IEvaluator.sol";

/**
 * @dev An evaluator whose verdict is a fixed function of the transaction,
 *      for testing Core (`test/formal/*-lean.spec.ts`, mirrored by
 *      `mockEval` in `formal/DiffMultiSend.lean`).
 *
 *      Every transaction it passes appends a record to the consumptions:
 *      key `keccak256(abi.encode(to, value, keccak256(data), operation))`,
 *      nothing consumed. Core settles it as a `ConsumeAllowance` event, so the
 *      events list the transactions Core checked, in order.
 *
 *      With `scripted`: status `data[4]` if it is `0xF0` or more; and with
 *      six bytes or more, a charge of `data[5] / 3` to allowance
 *      `1 + data[5] % 3`, after the record.
 */
contract MockScriptedEvaluator is IEvaluator {
    bool private immutable scripted;

    constructor(bool _scripted) {
        scripted = _scripted;
    }

    function evaluate(
        uint256,
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        Consumption[] calldata consumptions
    ) external view returns (uint8 status, Consumption[] memory next) {
        if (scripted && data.length >= 5 && uint8(data[4]) >= 0xF0) {
            return (uint8(data[4]), next);
        }
        bool charge = scripted && data.length >= 6;
        uint256 n = consumptions.length;
        next = new Consumption[](n + (charge ? 2 : 1));
        for (uint256 i; i < n; ++i) {
            next[i] = consumptions[i];
        }
        next[n] = Consumption(
            keccak256(abi.encode(to, value, keccak256(data), operation)),
            0,
            0
        );
        if (charge) {
            uint8 d5 = uint8(data[5]);
            next[n + 1] = Consumption(
                bytes32(uint256(1 + (d5 % 3))),
                0,
                d5 / 3
            );
        }
    }
}
