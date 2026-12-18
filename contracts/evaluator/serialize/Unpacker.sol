// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Literal} from "../pointers/Literal.sol";
import {LocationLib} from "../pointers/Location.sol";
import {Operand} from "../pointers/Operand.sol";
import {Rule} from "../pointers/Rule.sol";
import {Shape} from "../pointers/Shape.sol";

import {Consumption} from "../../IEvaluator.sol";
import {Captures, Context, UnsupportedVersion} from "../EvaluatorTypes.sol";

/**
 * @title Unpacker - Builds the `Context` used by `Engine` from a packed condition.
 *
 * @dev   Reads the packed condition in place, resolving section pointers
 *        in `O(1)`. Allocates the zeroed `Location` table for `AbiScanner`.
 *        `Engine` traverses the condition through these pointers without
 *        further allocations.
 *
 *        Assumes a well-formed condition produced by `Integrity` and `Packer`.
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
        bytes memory condition,
        address core,
        address to,
        uint256 value,
        Consumption[] memory consumptions
    ) internal view returns (Rule rules, Context memory ctx) {
        uint256 header;
        assembly {
            header := mload(add(condition, 0x20))
        }
        if (
            condition.length < HEADER_BYTES || (header >> 248) != FORMAT_VERSION
        ) {
            revert UnsupportedVersion();
        }

        uint256 shapeCount;
        bool hasAvatar;
        Shape shapes;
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

            shapes := add(condition, add(0x20, HEADER_BYTES))
            rules := add(shapes, mul(shapeCount, SHAPE_BYTES))
            operands := add(rules, mul(ruleCount, RULE_BYTES))
            literals := add(operands, mul(operandCount, OPERAND_BYTES))
        }

        ctx.core = core;
        ctx.shapes = shapes;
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
        assembly {
            mstore(0x00, 0x5aef7de6) // bytes4(keccak256("avatar()"))
            let success := staticcall(gas(), core, 0x1c, 0x04, 0x00, 0x20)
            if iszero(and(success, gt(returndatasize(), 0x1f))) {
                revert(0, 0)
            }
            word := mload(0x00)
        }
    }
}
