// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {IPricing} from "../../periphery/interfaces/IPricing.sol";
import {Captures, Source, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Operand} from "../packed/Operand.sol";

/**
 * @title Units - Converts two amounts to a common unit so they can be compared.
 */
library Units {
    uint256 private constant PRICE_DECIMALS = 18;
    uint256 private constant ONE = 10 ** PRICE_DECIMALS;

    /**
     * @dev    `a` and `b` are converted in up to two steps. Both are optional;
     *         `operandCount` selects which run (see the layout below):
     *         1. Scale up: the amount with fewer decimals is scaled to the
     *            other.
     *         2. Price: each amount is multiplied by its adapter's 18-decimal
     *            price (or `1e18` when omitted or `address(0)`).
     *
     *         With no operands, `a` and `b` are returned unchanged. Amounts
     *         only ever grow, so nothing is truncated. An overflow reverts.
     *
     *         Operand layout starting at `operands`:
     *         [ aDecimals, bDecimals | aAdapter, aParams | bAdapter, bParams ]
     *           └──────── 2 ───────┘
     *           └────────────────── 4 ─────────────────┘
     *           └──────────────────────────── 6 ───────────────────────────┘
     *
     * @param  a            First amount.
     * @param  b            Second amount.
     * @param  operands     First unit operand.
     * @param  operandCount Number of unit operands (`0`, `2`, `4`, or `6`).
     * @param  captures     Values in scope, for operands read from calldata.
     *
     * @return status `Ok`, `Malformed`, or a `PricingAdapter*` failure.
     * @return Aligned first amount.
     * @return Aligned second amount.
     */
    function align(
        uint256 a,
        uint256 b,
        Operand operands,
        uint256 operandCount,
        Captures memory captures
    ) internal view returns (Status status, uint256, uint256) {
        if (operandCount == 0) return (Status.Ok, a, b);

        /*
         * 1. Decimals
         */
        {
            (bool aOk, uint256 aDecimals) = OperandValue.asUint(
                operands,
                captures
            );
            (bool bOk, uint256 bDecimals) = OperandValue.asUint(
                operands.atIndex(1),
                captures
            );
            if (!aOk || !bOk) return (Status.Malformed, 0, 0);

            if (bDecimals > aDecimals) {
                a *= 10 ** (bDecimals - aDecimals);
            } else if (aDecimals > bDecimals) {
                b *= 10 ** (aDecimals - bDecimals);
            }
        }
        if (operandCount == 2) return (Status.Ok, a, b);

        /*
         * 2. Price
         */
        uint256 price;
        (status, price) = _price(
            operands.atIndex(2),
            operands.atIndex(3),
            captures
        );
        if (status != Status.Ok) return (status, 0, 0);
        a *= price;
        if (operandCount == 4) return (Status.Ok, a, b * ONE);

        (status, price) = _price(
            operands.atIndex(4),
            operands.atIndex(5),
            captures
        );
        if (status != Status.Ok) return (status, 0, 0);
        return (Status.Ok, a, b * price);
    }

    /**
     * @dev Reads an 18-decimal price from a configured `IPricing` adapter.
     */
    function _price(
        Operand adapterOp,
        Operand paramsOp,
        Captures memory captures
    ) private view returns (Status, uint256) {
        (bool adapterOk, address adapter) = OperandValue.asAddress(
            adapterOp,
            captures
        );
        (bool paramsOk, bytes memory params) = OperandValue.asBytes(
            paramsOp,
            captures
        );
        if (!adapterOk || !paramsOk) return (Status.Malformed, 0);

        // A `Literal` `address(0)` means unpriced and returns `ONE`. From any
        // other source `address(0)` is an adapter that was not found, and
        // fails as `PricingAdapterNotAContract`.
        if (adapter == address(0) && adapterOp.source() == Source.Literal) {
            return (Status.Ok, ONE);
        }

        /*
         * Safely invokes `IPricing(adapter).getPrice(params)` via staticcall.
         *
         *  | Scenario              | staticcall Result     | Behavior                 | Status                      |
         *  |-----------------------|-----------------------|--------------------------|-----------------------------|
         *  | No code at address    | (true, "")            | adapter.code.length == 0 | PricingAdapterNotAContract  |
         *  | Wrong interface       | (false, "")           | staticcall fails         | PricingAdapterReverted      |
         *  | Function reverts      | (false, <error data>) | staticcall fails         | PricingAdapterReverted      |
         *  | Returns wrong type    | (true, <len != 32>)   | returnData.length != 32  | PricingAdapterInvalidResult |
         *  | Returns zero price    | (true, <32 bytes>)    | price == 0               | PricingAdapterZeroPrice     |
         */
        if (adapter.code.length == 0) {
            return (Status.PricingAdapterNotAContract, 0);
        }

        (bool success, bytes memory returnData) = adapter.staticcall(
            abi.encodeCall(IPricing.getPrice, (params))
        );

        if (!success) return (Status.PricingAdapterReverted, 0);

        if (returnData.length != 32) {
            return (Status.PricingAdapterInvalidResult, 0);
        }

        uint256 price = uint256(bytes32(returnData));
        if (price == 0) return (Status.PricingAdapterZeroPrice, 0);

        return (Status.Ok, price);
    }
}
