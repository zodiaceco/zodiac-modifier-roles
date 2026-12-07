// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Interpretation, Operand, Rule, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";

/**
 * @title Call
 * @notice Staticcalls a contract and hands its return data to the child
 *         rule, as 32-byte words. The child reads word `n` through a
 *         `ReturnData` operand.
 *
 * @dev Operand layout:
 *
 *      [ target, callData ]
 *        `callData` is sent as-is.
 *
 *      [ target, selector, arg0, arg1, ... ]
 *        The calldata is ABI-encoded from the arguments:
 *          Uint, Int   a static word
 *          Raw         a dynamic `bytes`
 *
 *      The return data must be one or more whole words, otherwise
 *      `CallInvalidResult`.
 */
library Call {
    function execute(
        Rule memory rule,
        Captures memory captures
    ) internal view returns (Status, bytes32[] memory result) {
        // Resolve target and calldata from the operands
        (bool ok, address to, bytes memory data) = _encodeCalldata(
            rule.operands,
            captures
        );
        if (!ok) return (Status.Malformed, result);
        if (to.code.length == 0) return (Status.CallNotAContract, result);

        // Call the target
        bytes memory returnData;
        (ok, returnData) = to.staticcall(data);
        if (!ok) return (Status.CallReverted, result);

        // Return data must be one or more whole words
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

    function _encodeCalldata(
        Operand[] memory ops,
        Captures memory captures
    ) private pure returns (bool ok, address to, bytes memory data) {
        (ok, to) = OperandValue.asAddress(ops[0], captures);
        if (!ok) return (false, to, data);

        if (ops.length == 2) {
            (ok, data) = OperandValue.asBytes(ops[1], captures);
            return (ok, to, data);
        }

        uint256 count = ops.length - 2;
        bytes32[] memory head = new bytes32[](count);
        bytes memory tail;

        for (uint256 i; i < count; ++i) {
            Operand memory op = ops[i + 2];
            if (op.i == Interpretation.Raw) {
                bytes memory buf;
                (ok, buf) = OperandValue.asBytes(op, captures);
                head[i] = bytes32(count * 32 + tail.length);
                tail = _concat(tail, buf);
            } else {
                (ok, head[i]) = OperandValue.asWord(op, captures);
            }
            if (!ok) return (false, to, data);
        }
        data = abi.encodePacked(bytes4(ops[1].literal), head, tail);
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
