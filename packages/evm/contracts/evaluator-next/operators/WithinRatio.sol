// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Captures, Operand, Rule, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Units} from "./Units.sol";

/**
 * @title WithinRatio
 * @notice Validates that a relative amount falls within a ratio range of a
 *         reference amount, with optional decimal scaling and `IPricing`
 *         adapter conversion.
 *
 * @dev Bounds are in basis points (`10,000 = 100%`), and a bound of `0` is
 *      disabled. Both amounts are read from operands, so each is either in
 *      calldata or a constant. They are scaled to a shared precision,
 *      optionally priced via adapters, then checked against
 *      `[minRatio, maxRatio]` using exact cross-multiplied comparisons (no
 *      rounding; overflow reverts).
 *
 *      Operand layout:
 *
 *      [ ref, rel, minRatio, maxRatio | refDecimals, relDecimals | refAdapter, refParams | relAdapter, relParams ]
 *        └──────────── 4 ───────────┘
 *        └───────────────────────── 6 ─────────────────────────┘
 *        └───────────────────────────────────── 8 ─────────────────────────────────────┘
 *        └───────────────────────────────────────────────── 10 ────────────────────────────────────────────────┘
 */
library WithinRatio {
    uint256 private constant BPS = 10_000;

    function evaluate(
        Rule memory rule,
        Captures memory captures
    ) internal view returns (Status status) {
        Operand[] memory ops = rule.operands;

        (uint256 referenceAmount, bool ok) = OperandValue.asUint(
            ops[0],
            captures
        );
        if (!ok) return Status.Malformed;

        uint256 relativeAmount;
        (relativeAmount, ok) = OperandValue.asUint(ops[1], captures);
        if (!ok) return Status.Malformed;

        uint256 minRatio;
        (minRatio, ok) = OperandValue.asUint(ops[2], captures);
        if (!ok) return Status.Malformed;

        uint256 maxRatio;
        (maxRatio, ok) = OperandValue.asUint(ops[3], captures);
        if (!ok) return Status.Malformed;

        (status, referenceAmount, relativeAmount) = Units.align(
            referenceAmount,
            relativeAmount,
            ops,
            4,
            captures
        );
        if (status != Status.Ok) return status;

        /*
         *                 relativeAmount
         *   ratio (bps) = ─────────────── × 10,000   within [minRatio, maxRatio]
         *                 referenceAmount
         *
         * It is equivalent to the following, which does no truncation:
         *
         *   below min ⇔ relativeAmount × 10,000 < referenceAmount × minRatio
         *   above max ⇔ relativeAmount × 10,000 > referenceAmount × maxRatio
         *
         * A zero reference needs no special case: `0 / 0` passes both bounds,
         * nothing is below min, and any nonzero `relativeAmount` exceeds a
         * max bound.
         */
        if (
            minRatio != 0 && relativeAmount * BPS < referenceAmount * minRatio
        ) {
            return Status.RatioBelowMin;
        }
        if (
            maxRatio != 0 && relativeAmount * BPS > referenceAmount * maxRatio
        ) {
            return Status.RatioAboveMax;
        }

        return Status.Ok;
    }
}
