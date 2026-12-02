// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Operation} from "@gnosis-guild/zodiac-core/contracts/core/Operation.sol";

import {Consumption, IEvaluator, Result} from "../IEvaluator.sol";

import {Engine} from "./Engine.sol";
import {Condition, ConditionFlat, PointerWithoutCode, Status} from "./EvaluatorTypes.sol";
import {Integrity} from "./Integrity.sol";
import {Packer} from "./serialize/Packer.sol";
import {Unpacker} from "./serialize/Unpacker.sol";

/**
 * @title Evaluator
 * @notice Stateless condition evaluator and serializer for the Zodiac Roles
 *         Mod, built on an ABI shape and a rule per condition.
 *
 * @dev Invoked via staticcall by a Roles Core contract. Owns its packed
 *      condition format, and reads packed conditions from the pointer
 *      encoded in `scopeConfig`.
 *
 *      Allowance consumptions are tracked copy-on-write and returned on pass.
 *      Violations are reported by `Status` only, without a node index or a
 *      calldata offset.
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
    ) external view override returns (Result memory) {
        bytes memory buffer = _extcodecopy(address(uint160(scopeConfig)));

        // Empty buffer: no payload restrictions (pass-through)
        if (buffer.length == 0) {
            return Result(0, 0, 0, consumptions);
        }

        (Condition memory condition, uint8 maxCaptureId) = Unpacker.unpack(
            buffer,
            msg.sender,
            to,
            value
        );
        (Status status, Consumption[] memory next) = Engine.evaluate(
            msg.sender,
            data,
            condition,
            maxCaptureId,
            consumptions
        );
        if (status != Status.Ok) {
            return Result(uint8(status), 0, 0, new Consumption[](0));
        }
        return Result(0, 0, 0, next);
    }

    /**
     * @notice Validates a flat condition and packs it into this Evaluator's
     *         binary format, for the `allow*` setters on Core. Meant to be
     *         called off-chain (eth_call). For no payload restrictions, pass
     *         empty bytes to the setter instead.
     *
     * @param condition Shape and rule, each in flat breadth-first order.
     *
     * @return buffer   Packed condition buffer.
     */
    function pack(
        ConditionFlat memory condition
    ) external pure returns (bytes memory buffer) {
        Integrity.enforce(condition);
        return Packer.pack(condition);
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
