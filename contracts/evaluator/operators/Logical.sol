// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Rule} from "../pointers/Rule.sol";

import {Consumption, Context, Operator, Status} from "../EvaluatorTypes.sol";

/**
 * @title Logical - Evaluates `And` or `Or` over a rule's children.
 *
 * @dev   `And` threads consumptions through its children, rolling them back
 *        on failure and reporting the first failing child. `Or` passes on
 *        the first passing child with its updates, or reports `OrViolation`.
 */
library Logical {
    function evaluate(
        Rule rule,
        Context memory ctx,
        function(Rule, Context memory) view returns (Status) walk
    ) internal view returns (Status) {
        bool all = rule.operator() == Operator.And;
        (Rule child, uint256 childCount) = rule.children();
        Consumption[] memory consumptions = ctx.consumptions;

        for (uint256 i; i < childCount; ++i) {
            Status status = walk(child, ctx);
            if (all && status != Status.Ok) {
                ctx.consumptions = consumptions;
                return status;
            }
            if (!all && status == Status.Ok) {
                return Status.Ok;
            }

            child = child.next();
        }
        return all ? Status.Ok : Status.OrViolation;
    }
}
