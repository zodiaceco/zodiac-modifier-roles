// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Location} from "../pointers/Location.sol";
import {Operand} from "../pointers/Operand.sol";

import {Captures, Status} from "../EvaluatorTypes.sol";

/**
 * @title Slice - Computes a shape's active range for the child rule.
 *
 * @dev   Returns the target location and its sliced value without modifying
 *        the capture. Engine applies the slice for the duration of the child.
 *
 *        Operand layout:
 *        [ shape, start ]  or  [ shape, start, end ]
 *          └──── 2 ───┘          └────── 3 ──────┘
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
        Operand operands,
        uint256 operandCount,
        Captures memory captures
    ) internal pure returns (Status, Location location, bytes32 next) {
        location = captures.locations.atIndex(operands.indexOrOffset());

        (bool found, uint256 length) = location.asLength();
        if (!found) return (Status.Malformed, location, 0);

        // Start
        (bool ok, int256 start) = operands.atIndex(1).asInt(captures);
        if (!ok) return (Status.Malformed, location, 0);
        if (start < 0) start += int256(length);

        // End (optional)
        int256 end = int256(length);
        if (operandCount == 3) {
            (ok, end) = operands.atIndex(2).asInt(captures);
            if (!ok) return (Status.Malformed, location, 0);
            if (end < 0) end += int256(length);
        }

        // Bounds
        if (start < 0 || start > end || end > int256(length)) {
            return (Status.Malformed, location, 0);
        }

        return (
            Status.Ok,
            location,
            location.packSlice(uint256(start), uint256(end))
        );
    }
}
