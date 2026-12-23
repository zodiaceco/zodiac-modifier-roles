// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operand} from "../pointers/Operand.sol";
import {Rule} from "../pointers/Rule.sol";

import {Captures, Context, Interpretation, Status} from "../EvaluatorTypes.sol";

/**
 * @title Call - Staticcalls a contract and exposes its return data to the child
 *        rule as 32-byte words.
 *
 * @dev   With two operands, calldata is sent as-is. With three or more, the
 *        calldata is ABI-encoded from a 4-byte `selector` and `arg` operands.
 *
 *        Operand layout:
 *        [ target, callData ]  or  [ target, selector, arg0, arg1, ... ]
 *          └────── 2 ─────┘          └────────────── 3+ ─────────────┘
 *
 *        The target must have deployed code, the staticcall must succeed, and
 *        the return data must be one or more whole 32-byte words. The child
 *        reads word `n` through a `ReturnData` operand.
 */
library Call {
    function evaluate(
        Rule rule,
        Context memory ctx,
        function(Rule, Context memory) view returns (Status) walk
    ) internal view returns (Status) {
        (bool ok, address to, bytes memory data) = _encode(rule, ctx);
        if (!ok) return Status.Malformed;

        (Status status, bytes32[] memory next) = _staticCall(to, data);
        if (status != Status.Ok) return status;

        Captures memory captures = ctx.captures;
        bytes32[] memory prev = captures.returnData;
        captures.returnData = next;
        status = walk(rule.firstChild(), ctx);
        captures.returnData = prev;
        return status;
    }

    function _staticCall(
        address to,
        bytes memory data
    ) private view returns (Status, bytes32[] memory result) {
        if (to.code.length == 0) return (Status.CallNotAContract, result);

        (bool ok, bytes memory returnData) = to.staticcall(data);
        if (!ok) return (Status.CallReverted, result);

        if (returnData.length == 0 || returnData.length % 32 != 0) {
            return (Status.CallInvalidResult, result);
        }

        // Reuse as `bytes32[]`: length in words, not bytes
        assembly {
            result := returnData
            mstore(result, shr(5, mload(returnData)))
        }
        return (Status.Ok, result);
    }

    /**
     * @dev Resolves the target address and prepares the calldata.
     *      With two operands, reads the second as complete calldata.
     *      Otherwise, encodes a four-byte selector and its arguments.
     *
     *      Returns `false` if any operand fails to resolve or the
     *      selector is not exactly four bytes.
     */
    function _encode(
        Rule rule,
        Context memory ctx
    ) private pure returns (bool ok, address to, bytes memory data) {
        (Operand operands, uint256 operandCount) = rule.operands(ctx.operands);
        Captures memory captures = ctx.captures;

        (ok, to) = operands.asAddress(captures);
        if (!ok) return (false, to, data);

        Operand operand = operands.next();
        if (operandCount == 2) {
            (ok, data) = operand.asBytes(captures);
            return (ok, to, data);
        }

        bytes4 selector;
        (ok, selector) = operand.asBytes4(captures);
        if (!ok) return (false, to, data);

        uint256 argCount = operandCount - 2;
        bytes32[] memory head = new bytes32[](argCount);
        bytes memory tail;

        for (uint256 i; i < argCount; ++i) {
            operand = operand.next();
            if (operand.interpretation() != Interpretation.Raw) {
                (ok, head[i]) = operand.asWord(captures);
                if (!ok) return (false, to, data);
                continue;
            }

            bytes memory raw;
            (ok, raw) = operand.asBytes(captures);
            if (!ok) return (false, to, data);

            head[i] = bytes32(argCount * 32 + tail.length);
            tail = bytes.concat(
                tail,
                bytes32(raw.length),
                raw,
                new bytes((32 - (raw.length % 32)) % 32) // padding
            );
        }
        return (true, to, abi.encodePacked(selector, head, tail));
    }
}
