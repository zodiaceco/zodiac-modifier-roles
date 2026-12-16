// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Operand} from "../packed/Operand.sol";
import {Units} from "./Units.sol";

/**
 * @title WithinRatio - Checks whether the relative amount divided by the
 *        reference amount is within the configured bounds.
 *
 * @dev   Bounds are inclusive and expressed in basis points (`10,000 = 100%`).
 *        A zero bound disables that side of the check.
 *
 *        Both amounts can be converted to a common unit: scaled to the same
 *        decimals, then each optionally priced using an `IPricing` adapter.
 *
 *        Operand layout:
 *                                                (optional)                (optional)              (optional)
 *        [ ref, rel, minRatio, maxRatio | refDecimals, relDecimals | refAdapter, refParams | relAdapter, relParams ]
 *          └──────────── 4 ───────────┘
 *          └───────────────────────── 6 ─────────────────────────┘
 *          └───────────────────────────────────── 8 ─────────────────────────────────────┘
 *          └───────────────────────────────────────────────── 10 ────────────────────────────────────────────────┘
 */
library WithinRatio {
    uint256 private constant BPS = 10_000;

    function evaluate(
        Operand operands,
        uint256 operandCount,
        Captures memory captures
    ) internal view returns (Status status) {
        (bool ok, uint256 referenceAmount) = OperandValue.asUint(
            operands, // .atIndex(0)
            captures
        );
        if (!ok) return Status.Malformed;

        uint256 relativeAmount;
        (ok, relativeAmount) = OperandValue.asUint(
            operands.atIndex(1),
            captures
        );
        if (!ok) return Status.Malformed;

        uint256 minRatio;
        (ok, minRatio) = OperandValue.asUint(operands.atIndex(2), captures);
        if (!ok) return Status.Malformed;

        uint256 maxRatio;
        (ok, maxRatio) = OperandValue.asUint(operands.atIndex(3), captures);
        if (!ok) return Status.Malformed;

        (status, referenceAmount, relativeAmount) = Units.align(
            referenceAmount,
            relativeAmount,
            operands.advance(4),
            operandCount - 4,
            captures
        );
        if (status != Status.Ok) return status;

        if (referenceAmount == 0) return Status.RatioZeroReference;

        /*
         *                 relativeAmount
         *   ratio (bps) = ─────────────── × 10,000  within [minRatio, maxRatio]
         *                 referenceAmount
         *
         * With `referenceAmount > 0`, it is equivalent to the following, which
         * does no truncation:
         *
         *   below min ⇔ relativeAmount × 10,000 < referenceAmount × minRatio
         *   above max ⇔ relativeAmount × 10,000 > referenceAmount × maxRatio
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
