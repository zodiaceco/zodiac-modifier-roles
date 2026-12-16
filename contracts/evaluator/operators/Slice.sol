// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Location} from "../packed/Location.sol";
import {Operand} from "../packed/Operand.sol";

/**
 * @title Slice - Computes a narrowed [start, end) `Location` for a target
 *        shape.
 *
 * @dev   Returns the location and its next value without mutating `captures`.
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
    function narrow(
        Operand operands,
        uint256 operandCount,
        Captures memory captures
    ) internal pure returns (Status, Location location, bytes32 next) {
        location = captures.locations.atIndex(operands.indexOrOffset());

        (bool found, uint256 length) = location.asLength();
        if (!found) return (Status.Malformed, location, 0);

        // Start
        (bool ok, int256 start) = OperandValue.asInt(
            operands.atIndex(1),
            captures
        );
        if (!ok) return (Status.Malformed, location, 0);
        if (start < 0) start += int256(length);

        // End (optional)
        int256 end = int256(length);
        if (operandCount == 3) {
            (ok, end) = OperandValue.asInt(operands.atIndex(2), captures);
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
            location.slice(uint256(start), uint256(end))
        );
    }
}
