// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Interpretation, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Operand} from "../packed/Operand.sol";

/**
 * @title Call
 * @notice Staticcalls a contract and exposes its return data to the child
 *         rule as 32-byte words.
 *
 * @dev With two operands, `callData` is sent as-is. With three or more, the
 *      calldata is ABI-encoded from a 4-byte `selector` and `arg` operands.
 *
 *      Operand layout:
 *
 *      [ target, callData ]  or  [ target, selector, arg0, arg1, ... ]
 *        └────── 2 ─────┘          └────────────── 3+ ─────────────┘
 *
 *      The target must have deployed code, the staticcall must succeed, and
 *      the return data must be one or more whole 32-byte words. The child
 *      reads word `n` through a `ReturnData` operand.
 */
library Call {
    function execute(
        Operand operands,
        uint256 operandCount,
        Captures memory captures
    ) internal view returns (Status, bytes32[] memory result) {
        (bool ok, address to, bytes memory data) = _encode(
            operands,
            operandCount,
            captures
        );
        if (!ok) return (Status.Malformed, result);
        if (to.code.length == 0) return (Status.CallNotAContract, result);

        bytes memory returnData;
        (ok, returnData) = to.staticcall(data);
        if (!ok) return (Status.CallReverted, result);

        if (returnData.length == 0 || returnData.length % 32 != 0) {
            return (Status.CallInvalidResult, result);
        }

        // Reuse as `bytes32[]`: length in words, not bytes (shr 5 = / 32)
        assembly {
            result := returnData
            mstore(result, shr(5, mload(returnData)))
        }
        return (Status.Ok, result);
    }

    /**
     * @dev Resolves `to` and `data` from `operands`, returning `ok = false` if
     *      any operand fails to resolve.
     *
     *      For 2 operands, `data` is passed through as-is. For 3+, `selector`
     *      (a 4-byte `Literal`, enforced by `Integrity`) is prefixed to
     *      ABI-encoded arguments: `Uint` / `Int` as inline 32-byte words in
     *      the head, `Raw` as dynamic `bytes` in the tail.
     */
    function _encode(
        Operand operands,
        uint256 operandCount,
        Captures memory captures
    ) private pure returns (bool ok, address to, bytes memory data) {
        (Operand target, Operand second) = operands.pair();
        (ok, to) = OperandValue.asAddress(target, captures);
        if (!ok) return (false, to, data);

        if (operandCount == 2) {
            (ok, data) = OperandValue.asBytes(second, captures);
            return (ok, to, data);
        }

        uint256 count = operandCount - 2;
        bytes32[] memory head = new bytes32[](count);
        bytes memory tail;

        Operand arg = operands.advance(2);
        for (uint256 i; i < count; ++i) {
            if (arg.interpretation() == Interpretation.Raw) {
                bytes memory buf;
                (ok, buf) = OperandValue.asBytes(arg, captures);
                head[i] = bytes32(count * 32 + tail.length);
                tail = _concat(tail, buf);
            } else {
                (ok, head[i]) = OperandValue.asWord(arg, captures);
            }
            if (!ok) return (false, to, data);
            arg = arg.next();
        }
        (, bytes memory selector) = OperandValue.asBytes(second, captures);
        data = abi.encodePacked(bytes4(selector), head, tail);
    }

    function _concat(
        bytes memory tail,
        bytes memory data
    ) private pure returns (bytes memory) {
        return
            bytes.concat(
                tail,
                bytes32(data.length),
                data,
                new bytes((32 - (data.length % 32)) % 32)
            );
    }
}
