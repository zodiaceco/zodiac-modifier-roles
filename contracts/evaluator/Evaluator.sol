// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operation} from "@zodiaceco/core-contracts/contracts/core/Operation.sol";

import {Consumption, IEvaluator} from "../interfaces/IEvaluator.sol";

import {Engine} from "./Engine.sol";
import {Integrity} from "./Integrity.sol";
import {Rule} from "./pointers/Rule.sol";
import {Packer} from "./serialize/Packer.sol";
import {Unpacker} from "./serialize/Unpacker.sol";

import {Context, PointerWithoutCode, Status} from "./EvaluatorTypes.sol";
import {Condition} from "./ExternalTypes.sol";

/**
 * @title Evaluator - Stateless condition evaluator and serializer for Zodiac
 *        Roles.
 *
 * @dev   Each condition has two trees. The shape tree describes the ABI layout
 *        of the calldata. The rule tree defines the constraints on the call.
 *
 *        Conditions are validated and packed ahead of time. Roles Core invokes
 *        the evaluator via `staticcall` to check whether a transaction
 *        satisfies the condition. The evaluator assumes the condition is well
 *        formed.
 *
 *        The evaluator copies the packed condition into memory once and
 *        reads its shapes, rules, operands and literals through pointers.
 *        Neither tree is reconstructed in memory.
 *
 *        A separate `Location` table, one word per shape, maps the shape tree
 *        to calldata. Rules read captured values from these locations.
 *
 *        Allowance consumptions are tracked copy-on-write.
 */
contract Evaluator is IEvaluator {
    /// @inheritdoc IEvaluator
    function evaluate(
        address conditionPointer,
        address to,
        uint256 value,
        bytes calldata data,
        Operation,
        Consumption[] calldata consumptions
    ) external view override returns (uint8, Consumption[] memory) {
        bytes memory condition = _extcodecopy(conditionPointer);

        // An empty condition allows the call without consuming allowances.
        if (condition.length == 0) {
            return (0, consumptions);
        }

        (Rule rules, Context memory ctx) = Unpacker.unpack(
            condition,
            msg.sender,
            to,
            value,
            consumptions
        );
        (Status status, Consumption[] memory next) = Engine.evaluate(
            data,
            rules,
            ctx
        );
        if (status != Status.Ok) {
            return (uint8(status), new Consumption[](0));
        }
        return (0, next);
    }

    /**
     * @notice Validates and packs a condition for Core's `allow*` setters.
     *
     * @dev    Intended for off-chain use via `eth_call`. For an unrestricted
     *         condition, pass empty bytes directly to the setter.
     *
     * @param  condition       Shape and rule trees, each in breadth-first order.
     * @return packedCondition Serialized condition for Core's setters.
     */
    function pack(
        Condition memory condition
    ) external pure returns (bytes memory packedCondition) {
        Integrity.enforce(condition);
        return Packer.pack(condition);
    }

    /**
     * @dev Reads the packed condition from the runtime code at `conditionPointer`.
     *
     *      Skips the leading `0x00` (STOP) that Core prepends to prevent
     *      execution of the stored bytes.
     *
     *      A STOP byte alone represents an unrestricted condition.
     */
    function _extcodecopy(
        address conditionPointer
    ) private view returns (bytes memory condition) {
        uint256 size = conditionPointer.code.length;
        if (size == 0) revert PointerWithoutCode();

        assembly {
            size := sub(size, 1)

            // Allocate the condition and store its length
            condition := mload(0x40)
            mstore(condition, size)

            // Advance the free memory pointer to the next word boundary
            mstore(0x40, add(add(condition, 0x20), and(add(size, 31), not(31))))

            // Copy the condition, skipping the 0x00 prefix
            extcodecopy(conditionPointer, add(condition, 0x20), 0x01, size)
        }
    }
}
