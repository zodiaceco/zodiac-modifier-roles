// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Location} from "../pointers/Location.sol";
import {Operand} from "../pointers/Operand.sol";
import {Rule} from "../pointers/Rule.sol";

import {Captures, Context, Status} from "../EvaluatorTypes.sol";

/**
 * @title Slice - Narrows a shape's active range for the child rule.
 *
 * @dev   Operand layout:
 *        [ shape, start ]  or  [ shape, start, end ]
 *          └──── 2 ───┘          └────── 3 ──────┘
 *
 *        Restores the previous range whether the child passes or fails.
 *
 *        Start is inclusive. End is exclusive and defaults to the current
 *        length.
 *          - `Word`, `Buffer`: byte indices
 *          - `Array`         : element indices
 *
 *        Negative `Int` indices count back from the length (-1 is the last
 *        item). Out-of-bounds or inverted ranges return `Malformed`, never
 *        clamp.
 */
library Slice {
    function evaluate(
        Rule rule,
        Context memory ctx,
        function(Rule, Context memory) view returns (Status) walk
    ) internal view returns (Status) {
        // compute next location value
        (bool ok, Location location, bytes32 next) = _resolve(rule, ctx);
        if (!ok) return Status.Malformed;

        // push next, pop prev
        bytes32 prev = location.mload();
        location.mstore(next);
        Status status = walk(rule.firstChild(), ctx);
        location.mstore(prev);
        return status;
    }

    function _resolve(
        Rule rule,
        Context memory ctx
    ) private pure returns (bool, Location location, bytes32) {
        (Operand operands, uint256 operandCount) = rule.operands(ctx.operands);
        Captures memory captures = ctx.captures;

        location = captures.locations.atIndex(operands.indexOrOffset());

        (bool found, uint256 length) = location.asLength();
        if (!found) return (false, location, 0);

        // Start
        (bool ok, int256 start) = operands.atIndex(1).asInt(captures);
        if (!ok) return (false, location, 0);
        if (start < 0) start += int256(length);

        // End (optional)
        int256 end = int256(length);
        if (operandCount == 3) {
            (ok, end) = operands.atIndex(2).asInt(captures);
            if (!ok) return (false, location, 0);
            if (end < 0) end += int256(length);
        }

        // Bounds
        if (start < 0 || start > end || end > int256(length)) {
            return (false, location, 0);
        }

        return (
            true,
            location,
            location.packSlice(uint256(start), uint256(end))
        );
    }
}
