// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {IPricing} from "../../periphery/interfaces/IPricing.sol";
import {Captures, Operand, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";

/**
 * @title Units
 * @notice Expresses two amounts in one common unit, given their decimals and
 *         an optional price adapter for each.
 */
library Units {
    uint256 private constant PRICE_DECIMALS = 18;
    uint256 private constant ONE = 10 ** PRICE_DECIMALS;

    /**
     * @notice Converts `a` and `b` to a common unit, so that one can be
     *         measured against the other.
     *
     * @dev `a` and `b` are converted in two steps:
     *      1. Scale up: the amount with fewer decimals is scaled to the other.
     *      2. Price: each amount is multiplied by its adapter's 18-decimal
     *         price (or `1e18` when omitted or `address(0)`).
     *
     *      Amounts only ever grow, so nothing is truncated. An overflow reverts.
     *
     *      Operand layout, starting at `offset`:
     *        [ aDecimals, bDecimals | aAdapter, aParams | bAdapter, bParams ]
     *          └──────── 2 ───────┘
     *          └────────────────── 4 ─────────────────┘
     *          └──────────────────────────── 6 ───────────────────────────┘
     *
     * @param a        First amount.
     * @param b        Second amount.
     * @param operands All operands of the rule.
     * @param offset   Start index in `operands`
     * @param captures Values in scope, for operands read from calldata.
     *
     * @return status `Ok`, `Malformed`, or a `PricingAdapter*` failure.
     * @return Aligned first amount.
     * @return Aligned second amount.
     */
    function align(
        uint256 a,
        uint256 b,
        Operand[] memory operands,
        uint256 offset,
        Captures memory captures
    ) internal view returns (Status status, uint256, uint256) {
        uint256 count = operands.length - offset;
        if (count == 0) return (Status.Ok, a, b);

        /*
         * 1. Decimals
         */
        {
            (bool aOk, uint256 aDecimals) = OperandValue.asUint(
                operands[offset],
                captures
            );
            (bool bOk, uint256 bDecimals) = OperandValue.asUint(
                operands[offset + 1],
                captures
            );
            if (!aOk || !bOk) return (Status.Malformed, 0, 0);

            if (bDecimals > aDecimals) {
                a *= 10 ** (bDecimals - aDecimals);
            } else if (aDecimals > bDecimals) {
                b *= 10 ** (aDecimals - bDecimals);
            }
        }
        if (count == 2) return (Status.Ok, a, b);

        /*
         * 2. Price
         */
        uint256 price;
        (status, price) = _price(
            operands[offset + 2],
            operands[offset + 3],
            captures
        );
        if (status != Status.Ok) return (status, 0, 0);
        a *= price;
        if (count == 4) return (Status.Ok, a, b * ONE);

        (status, price) = _price(
            operands[offset + 4],
            operands[offset + 5],
            captures
        );
        if (status != Status.Ok) return (status, 0, 0);
        return (Status.Ok, a, b * price);
    }

    /**
     * @dev Reads an 18-decimal price from a configured `IPricing` adapter.
     *      `address(0)` means unpriced and returns `ONE`.
     */
    function _price(
        Operand memory adapterOp,
        Operand memory paramsOp,
        Captures memory captures
    ) private view returns (Status, uint256) {
        address adapter = address(bytes20(adapterOp.literal));
        (bool ok, bytes memory params) = OperandValue.asBytes(
            paramsOp,
            captures
        );
        if (!ok) return (Status.Malformed, 0);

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
        if (adapter == address(0)) return (Status.Ok, ONE);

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
