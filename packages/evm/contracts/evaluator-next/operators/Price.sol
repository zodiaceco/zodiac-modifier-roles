// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {IPricing} from "../../periphery/interfaces/IPricing.sol";
import {Captures, Status} from "../EvaluatorTypes.sol";
import {OperandValue} from "../OperandValue.sol";
import {Operand} from "../packed/Operand.sol";

/**
 * @title Price
 * @notice Reads the 18-decimal price a `Price` rule binds for its child,
 *         from an `IPricing` adapter.
 *
 * @dev Operand layout:
 *
 *      [ adapter, params ]
 *
 *      The adapter must have deployed code, the staticcall must succeed, and
 *      it must return exactly one non-zero 32-byte word.
 */
library Price {
    function read(
        Operand operands,
        Captures memory captures
    ) internal view returns (Status, bytes32) {
        (Operand adapterOp, Operand paramsOp) = operands.pair();
        (, bytes memory adapterBytes) = OperandValue.asBytes(
            adapterOp,
            captures
        );
        address adapter = address(bytes20(adapterBytes));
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

        bytes32 price = bytes32(returnData);
        if (price == 0) return (Status.PricingAdapterZeroPrice, 0);

        return (Status.Ok, price);
    }
}
