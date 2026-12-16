// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operation} from "@zodiaceco/core-contracts/contracts/core/Operation.sol";

import {Consumption, IEvaluator} from "../IEvaluator.sol";

import {Engine} from "./Engine.sol";
import {Context, PointerWithoutCode, Status} from "./EvaluatorTypes.sol";
import {Integrity} from "./Integrity.sol";
import {Condition} from "./PackTypes.sol";
import {Rule} from "./packed/Rule.sol";
import {Packer} from "./serialize/Packer.sol";
import {Unpacker} from "./serialize/Unpacker.sol";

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
 *        The packed condition is copied into memory once. The evaluator
 *        reads shapes, rules, operands and literals through pointers into
 *        that packed buffer. Neither tree is reconstructed in memory.
 *
 *        A separate `Location` table, one word per shape, maps the shape tree
 *        to calldata. Rules read captured values from these locations.
 *
 *        Allowance consumptions are tracked copy-on-write and returned on pass.
 */
contract Evaluator is IEvaluator {
    /// @inheritdoc IEvaluator
    function evaluate(
        uint256 scopeConfig,
        address to,
        uint256 value,
        bytes calldata data,
        Operation,
        Consumption[] calldata consumptions
    ) external view override returns (uint8, Consumption[] memory) {
        bytes memory buffer = _extcodecopy(address(uint160(scopeConfig)));

        /*
         *  Empty buffer means unrestricted condition.
         */
        if (buffer.length == 0) {
            return (0, consumptions);
        }

        (Rule rule, Context memory ctx) = Unpacker.unpack(
            buffer,
            msg.sender,
            to,
            value,
            consumptions
        );
        (Status status, Consumption[] memory next) = Engine.evaluate(
            data,
            rule,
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
     * @param  condition Shape and rule trees, each in breadth-first order.
     * @return buffer   Condition in the evaluator's packed format.
     */
    function pack(
        Condition memory condition
    ) external pure returns (bytes memory buffer) {
        Integrity.enforce(condition);
        return Packer.pack(condition);
    }

    /**
     * @dev Reads the packed condition from the runtime code at `pointer`.
     *
     *      Skips the leading `0x00` (STOP) that Core prepends to prevent
     *      execution of the stored bytes.
     *
     *      An empty buffer represents an unrestricted condition.
     */
    function _extcodecopy(
        address pointer
    ) private view returns (bytes memory buffer) {
        uint256 size = pointer.code.length;
        if (size == 0) revert PointerWithoutCode();

        assembly {
            size := sub(size, 1)

            // Allocate the buffer and store its length
            buffer := mload(0x40)
            mstore(buffer, size)

            // Advance the free memory pointer to the next word boundary
            mstore(0x40, add(add(buffer, 0x20), and(add(size, 31), not(31))))

            // Copy the condition, skipping the 0x00 prefix
            extcodecopy(pointer, add(buffer, 0x20), 0x01, size)
        }
    }
}
