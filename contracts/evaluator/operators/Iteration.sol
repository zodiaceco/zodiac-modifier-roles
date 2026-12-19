// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {AbiScanner} from "../AbiScanner.sol";
import {Location} from "../pointers/Location.sol";
import {Operand} from "../pointers/Operand.sol";
import {Rule} from "../pointers/Rule.sol";
import {Shape} from "../pointers/Shape.sol";

import {Consumption, Context, Operator, Status} from "../EvaluatorTypes.sol";

/**
 * @title Iteration - Evaluates `Some` or `Every` over one or more Arrays.
 *
 * @dev   Operand layout:
 *        [ array0, array1, ... ]
 *          └─────── 1+ ──────┘
 *
 *        Walks the child once per index, zipping Arrays in lockstep.
 *        `Every` passes on empty Arrays and rolls back all consumptions
 *        on the first failure. `Some` passes on the first match with its
 *        updates, or reports `SomeViolation`.
 *
 *        Fails as `Malformed` if any Array has no location, for example
 *        inside a variant branch that did not match.
 *        Fails as `ArrayLengthMismatch` if the Arrays differ in element count,
 *        counted after any enclosing `Slice`.
 */
library Iteration {
    function evaluate(
        Rule rule,
        Context memory ctx,
        function(Rule, Context memory) view returns (Status) walk
    ) internal view returns (Status) {
        Location locations = ctx.captures.locations;
        (Operand operands, uint256 operandCount) = rule.operands(ctx.operands);
        (Status status, uint256 length) = _length(
            operands,
            operandCount,
            locations
        );
        if (status != Status.Ok) return status;

        bool every = rule.operator() == Operator.Every;
        Rule child = rule.firstChild();
        Consumption[] memory consumptions = ctx.consumptions;
        for (uint256 index; index < length; ++index) {
            _scan(operands, operandCount, index, ctx.shapes, locations);

            status = walk(child, ctx);
            if (every && status != Status.Ok) {
                ctx.consumptions = consumptions;
                return status;
            }
            if (!every && status == Status.Ok) {
                return Status.Ok;
            }
        }
        return every ? Status.Ok : Status.SomeViolation;
    }

    /// @dev All arrays must have a stored location and the same active length.
    function _length(
        Operand operand,
        uint256 operandCount,
        Location locations
    ) private pure returns (Status, uint256) {
        (bool found, uint256 sharedLength) = locations
            .atIndex(operand.indexOrOffset())
            .asLength();
        if (!found) return (Status.Malformed, 0);

        for (uint256 i = 1; i < operandCount; ++i) {
            operand = operand.next();
            uint256 elementCount;
            (found, elementCount) = locations
                .atIndex(operand.indexOrOffset())
                .asLength();
            if (!found) return (Status.Malformed, 0);
            if (elementCount != sharedLength) {
                return (Status.ArrayLengthMismatch, 0);
            }
        }
        return (Status.Ok, sharedLength);
    }

    /// @dev Populates the child rule's captures at `index` across all arrays.
    function _scan(
        Operand operand,
        uint256 operandCount,
        uint256 index,
        Shape shapes,
        Location locations
    ) private pure {
        for (uint256 i; i < operandCount; ++i) {
            uint256 arrayIndex = operand.indexOrOffset();
            AbiScanner.scanArrayElement(
                shapes.atIndex(arrayIndex),
                locations.atIndex(arrayIndex),
                index
            );
            operand = operand.next();
        }
    }
}
