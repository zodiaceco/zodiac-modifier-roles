// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Operation} from "@zodiaceco/core-contracts/contracts/core/Operation.sol";

import "../IEvaluator.sol";

import "./AbiLocation.sol";
import "./Engine.sol";
import "./Integrity.sol";
import "./serialize/Packer.sol";
import "./serialize/Unpacker.sol";
import "./types/EvaluatorError.sol";
import "./types/EvaluatorTypes.sol";

/**
 * @title Evaluator
 * @notice Stateless, replaceable condition evaluator and serializer for the
 *         Zodiac Roles Mod.
 *
 * @dev Invoked via staticcall by a Roles Core contract. Owns the packed
 *      condition format (integrity validation, packing, and unpacking) and has
 *      no storage of its own: reads packed condition trees from the immutable
 *      pointer encoded in `scopeConfig`, and reads dynamic Core state (avatar,
 *      accrued allowances) via view calls back to `msg.sender` (Core).
 */
contract Evaluator is IEvaluator, IEvaluatorError {
    /// @inheritdoc IEvaluator
    function evaluate(
        uint256 scopeConfig,
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation,
        Consumption[] memory consumptions
    ) external view override returns (uint8, Consumption[] memory) {
        bytes memory buffer = _extcodecopy(address(uint160(scopeConfig)));

        // Empty buffer: no payload restrictions (pass-through)
        if (buffer.length == 0) {
            return (0, consumptions);
        }

        Status status;
        {
            (Condition memory condition, uint256 maxPluckCount) = Unpacker
                .unpack(buffer, msg.sender);

            // Filled field by field: a `Context(...)` literal is stack too deep
            Context memory context;
            context.core = msg.sender;
            context.to = to;
            context.value = value;
            context.data = AbiLocation.toSpan(data);
            context.operation = operation;
            context.pluckedValues = new bytes32[](maxPluckCount);
            context.pluckedLocations = new Span[](maxPluckCount);

            (status, consumptions) = Engine.evaluate(
                condition,
                consumptions,
                context
            );
        }
        if (status != Status.Ok) {
            return (uint8(status), new Consumption[](0));
        }
        return (0, consumptions);
    }

    /**
     * @notice Validates a flat condition tree and packs it into this
     *         Evaluator's binary format, for the `allow*` setters on Core.
     *         Meant to be called off-chain (eth_call). For no payload
     *         restrictions, pass empty bytes to the setter instead.
     *
     * @param conditions Condition tree in flat BFS order.
     *
     * @return buffer    Packed condition buffer.
     */
    function pack(
        ConditionFlat[] memory conditions
    ) external pure returns (bytes memory buffer) {
        Integrity.enforce(conditions);
        return Packer.pack(conditions);
    }

    /// @dev Reads the packed condition buffer stored as runtime code at
    ///      `pointer` (SSTORE2, written by Core's `ExtCode`). Reverts with
    ///      `PointerWithoutCode` if `pointer` has no code; returns empty bytes
    ///      for an unrestricted scope. Does not validate the stored bytes.
    function _extcodecopy(
        address pointer
    ) private view returns (bytes memory buffer) {
        uint256 codeSize = pointer.code.length;
        if (codeSize == 0) revert PointerWithoutCode();

        assembly {
            let size := sub(codeSize, 1)

            buffer := mload(0x40)
            mstore(buffer, size)
            // keep the free memory pointer word-aligned
            mstore(0x40, add(add(buffer, 0x20), and(add(size, 31), not(31))))

            // skip the 0x00 prefix
            extcodecopy(pointer, add(buffer, 0x20), 0x01, size)
        }
    }
}
