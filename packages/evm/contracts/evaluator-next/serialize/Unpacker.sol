// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Module} from "@gnosis-guild/zodiac-core/contracts/core/Module.sol";
import {Consumption} from "../../IEvaluator.sol";
import {Captures, Context, UnsupportedVersion} from "../EvaluatorTypes.sol";
import {Literal} from "../packed/Literal.sol";
import {Operand} from "../packed/Operand.sol";
import {LocationLib} from "../packed/Location.sol";
import {Rule} from "../packed/Rule.sol";
import {Shape} from "../packed/Shape.sol";

/**
 * @title Unpacker
 * @notice Opens a packed condition buffer and sets up the evaluation state
 *         for `Engine`.
 *
 * @dev Leaves shapes, rules, operands, and literals in place inside `buffer`
 *      and computes their section pointers in `O(1)`. Allocates the zeroed
 *      `Location` table for `AbiScanner` and queries `core.avatar()` only
 *      when `HAS_FROM` is set in the header.
 *
 *      Assumes a valid buffer written by `Packer`; only checks the 8-byte
 *      header length and format version.
 */
library Unpacker {
    uint256 private constant FORMAT_VERSION = 1;
    uint256 private constant HEADER_BYTES = 8;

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

        uint8 flags;
        uint256 shapeCount;
        Literal literals;
        {
            Shape rootShape;
            Operand operands;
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
                let shapesPtr := add(buffer, 0x28) // 0x20 + HEADER_BYTES
                shapeCount := and(shr(232, header), 0xffff)
                flags := byte(7, header)

                let rulesPtr := add(shapesPtr, mul(shapeCount, 9))
                let operandsPtr := add(
                    rulesPtr,
                    shl(3, and(shr(216, header), 0xffff))
                )
                literals := add(
                    operandsPtr,
                    mul(and(shr(200, header), 0xffff), 3)
                )

                rootShape := shapesPtr
                rootRule := rulesPtr
                operands := operandsPtr
            }
            ctx.core = core;
            ctx.rootShape = rootShape;
            ctx.operands = operands;
            ctx.consumptions = consumptions;
        }

        Captures memory captures = ctx.captures;
        captures.locations = LocationLib.allocate(shapeCount);
        captures.literals = literals;
        if (flags & HAS_FROM != 0) {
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
