// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Module} from "@zodiaceco/core-contracts/contracts/core/Module.sol";

import {Literal} from "../pointers/Literal.sol";
import {LocationLib} from "../pointers/Location.sol";
import {Operand} from "../pointers/Operand.sol";
import {Rule} from "../pointers/Rule.sol";
import {Shape} from "../pointers/Shape.sol";

import {Consumption} from "../../IEvaluator.sol";
import {Captures, Context, UnsupportedVersion} from "../EvaluatorTypes.sol";

/**
 * @title Unpacker - Unpacks a condition buffer into the `Context` used by
 *        `Engine`.
 *
 * @dev   Reads the extcodecopied `buffer` in place, resolving section pointers
 *        in `O(1)`. Allocates the zeroed `Location` table for `AbiScanner`;
 *        `Engine` runs directly on these pointers with no further allocations
 *        for traversal.
 *
 *        Assumes a well-formed buffer (`Integrity`, `Packer`); makes no
 *        guarantees on malformed input.
 */
library Unpacker {
    uint256 private constant FORMAT_VERSION = 1;
    uint256 private constant HEADER_BYTES = 8;
    uint256 private constant SHAPE_BYTES = 9;
    uint256 private constant RULE_BYTES = 8;
    uint256 private constant OPERAND_BYTES = 3;

    // Header flags (byte 7)
    uint8 private constant HAS_FROM = 0x01;

    function unpack(
        bytes memory buffer,
        address core,
        address to,
        uint256 value,
        Consumption[] memory consumptions
    ) internal view returns (Rule rootRule, Context memory ctx) {
        uint256 header;
        assembly {
            header := mload(add(buffer, 0x20))
        }
        if (buffer.length < HEADER_BYTES || (header >> 248) != FORMAT_VERSION) {
            revert UnsupportedVersion();
        }

        uint256 shapeCount;
        bool hasAvatar;
        Shape rootShape;
        Operand operands;
        Literal literals;
        assembly {
            /*
             * ┌───────────────────────────────────────────────────────────┐
             * │ header 64 bits, 8 bytes:                                  │
             * │   • version               8 bits  [63-56]                 │
             * │   • shapeCount           16 bits  [55-40]                 │
             * │   • ruleCount            16 bits  [39-24]                 │
             * │   • operandCount         16 bits  [23-8]                  │
             * │   • flags                 8 bits  [7-0]                   │
             * └───────────────────────────────────────────────────────────┘
             */
            shapeCount := and(shr(232, header), 0xffff)
            let ruleCount := and(shr(216, header), 0xffff)
            let operandCount := and(shr(200, header), 0xffff)
            hasAvatar := iszero(iszero(and(byte(7, header), HAS_FROM)))

            rootShape := add(buffer, add(0x20, HEADER_BYTES))
            rootRule := add(rootShape, mul(shapeCount, SHAPE_BYTES))
            operands := add(rootRule, mul(ruleCount, RULE_BYTES))
            literals := add(operands, mul(operandCount, OPERAND_BYTES))
        }

        ctx.core = core;
        ctx.rootShape = rootShape;
        ctx.operands = operands;
        ctx.consumptions = consumptions;

        Captures memory captures = ctx.captures;
        captures.locations = LocationLib.allocate(shapeCount);
        captures.literals = literals;
        if (hasAvatar) {
            captures.from = _avatar(core);
        }
        captures.to = bytes32(uint256(uint160(to)));
        captures.value = bytes32(value);
    }

    function _avatar(address core) private view returns (bytes32 word) {
        bytes4 selector = Module(core).avatar.selector;
        assembly {
            mstore(0x00, selector)
            let success := staticcall(gas(), core, 0x00, 0x04, 0x00, 0x20)
            if iszero(and(success, gt(returndatasize(), 0x1f))) {
                revert(0, 0)
            }
            word := mload(0x00)
        }
    }
}
