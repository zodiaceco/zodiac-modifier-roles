// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Module} from "@gnosis-guild/zodiac-core/contracts/core/Module.sol";
import {Condition, UnsupportedVersion} from "../EvaluatorTypes.sol";

/**
 * @title Unpacker
 * @notice Rebuilds a `Condition` from a buffer in the format defined by
 *         `Packer`, resolving `From`, `To`, and `Value` operands into 32-byte
 *         `Literal`s.
 *
 * @dev Performance-critical: every evaluation unpacks the stored condition
 *      buffer. Exploits the separated, fixed-stride sections of `Packer`:
 *      - Single pass over the buffer, front to back.
 *      - The shapes stay flat: one word per shape, with room left for the
 *        pointer to where it is found (see `Shape`).
 *      - Single contiguous block for each section (`Operand`, `Rule`),
 *        avoiding throwaway struct allocations and per-rule calls.
 *      - Empty arrays and unused literals point directly to Solidity's zero
 *        slot (`0x60`).
 *      - Single `mload` per header, shape, rule node, and operand entry.
 *
 *      Assumes a valid, non-empty buffer written by `Packer` (no bounds,
 *      count, or enum range checks).
 */
library Unpacker {
    uint256 private constant FORMAT_VERSION = 1;
    uint256 private constant HEADER_BYTES = 8;
    uint256 private constant SHAPE_BYTES = 9;
    uint256 private constant RULE_BYTES = 8;
    uint256 private constant OPERAND_BYTES = 3;

    // Struct memory layouts (32 bytes per field):
    //   Rule:     [0x00 operator, 0x20 operands, 0x40 children]
    //   Operand:  [0x00 source, 0x20 i, 0x40 index, 0x60 literal]
    uint256 private constant RULE_SIZE = 0x60;
    uint256 private constant OPERAND_SIZE = 0x80;

    // Solidity `Source.Literal` ordinal (must match `Source` in EvaluatorTypes.sol).
    // Wire source blocks (see `Packer`):
    //   0..2 = Calldata, Length, ReturnData (pass through unchanged)
    //   4    = Literal
    //   8..10 = From, To, Value
    uint256 private constant SRC_LITERAL = 3;

    function unpack(
        bytes memory buffer,
        address core,
        address to,
        uint256 value
    ) internal view returns (Condition memory condition) {
        if (
            buffer.length < HEADER_BYTES || uint8(buffer[0]) != FORMAT_VERSION
        ) {
            revert UnsupportedVersion();
        }

        uint256 ptr; // read position in `buffer`
        uint256 operands; // block of all `Operand` structs
        uint256 operandCount;
        assembly {
            // Returns an array of the `count` structs, `stride` bytes apart,
            // starting at `next`, and the struct after them.
            function link(count, next, stride) -> arr, nextOut {
                arr := mload(0x40)
                let endSlot := add(add(arr, 0x20), shl(5, count))
                mstore(0x40, endSlot)
                mstore(arr, count)
                nextOut := next
                for {
                    let slot := add(arr, 0x20)
                } lt(slot, endSlot) {
                    slot := add(slot, 0x20)
                } {
                    mstore(slot, nextOut)
                    nextOut := add(nextOut, stride)
                }
            }

            /*
             * ┌───────────────────────────────────────────────────────────┐
             * │ header 64 bits, 8 bytes:                                  │
             * │   • version               8 bits  [63-56]                 │
             * │   • shapeCount           16 bits  [55-40]                 │
             * │   • ruleNodeCount        16 bits  [39-24]                 │
             * │   • operandCount         16 bits  [23-8]                  │
             * │   • flags                 8 bits  [7-0]                   │
             * └───────────────────────────────────────────────────────────┘
             */
            ptr := add(buffer, 0x20)
            let header := mload(ptr)
            ptr := add(ptr, HEADER_BYTES)
            operandCount := and(shr(200, header), 0xffff)

            // Reserved here so rules can point at their operands; filled by
            // `_operands` once `ptr` is past both trees.
            operands := mload(0x40)
            mstore(0x40, add(operands, mul(operandCount, OPERAND_SIZE)))

            // Shapes (9 bytes each: flags|encoding | leadingBytes | headWords |
            // childCount | firstChild)
            //
            // A `bytes32[]` with one word per shape (see `Shape`): the nine
            // packed bytes shifted into [231..160], then 160 zero bits for the
            // pointer to where the shape is found.
            {
                let shapes := mload(0x40)
                let shapeCount := and(shr(232, header), 0xffff)
                let end := add(add(shapes, 0x20), shl(5, shapeCount))
                mstore(0x40, end)
                mstore(condition, shapes)
                mstore(shapes, shapeCount)
                // `shape` is declared last (top of stack): cheapest to advance
                for {
                    let shape := add(shapes, 0x20)
                } lt(shape, end) {
                    shape := add(shape, 0x20)
                } {
                    mstore(shape, shl(160, shr(184, mload(ptr))))
                    ptr := add(ptr, SHAPE_BYTES)
                }
            }

            // Rule tree (8 bytes/node: flags|operator | operandCount |
            // childCount | firstOperand | firstChild)
            {
                let root := mload(0x40)
                let end := add(
                    root,
                    mul(and(shr(216, header), 0xffff), RULE_SIZE)
                )
                let nextChild := add(root, RULE_SIZE)
                let nextOperand := operands
                mstore(0x40, end)
                mstore(add(condition, 0x20), root)
                for {
                    let node := root
                } lt(node, end) {
                    node := add(node, RULE_SIZE)
                } {
                    let packed := mload(ptr)
                    ptr := add(ptr, RULE_BYTES)

                    mstore(node, and(byte(0, packed), 0x1f))

                    let ops := 0x60
                    let opCount := byte(1, packed)
                    if opCount {
                        ops, nextOperand := link(
                            opCount,
                            nextOperand,
                            OPERAND_SIZE
                        )
                    }
                    mstore(add(node, 0x20), ops)

                    let children := 0x60
                    let count := and(shr(224, packed), 0xffff)
                    if count {
                        children, nextChild := link(count, nextChild, RULE_SIZE)
                    }
                    mstore(add(node, 0x40), children)
                }
            }
        }
        _operands(ptr, operands, operandCount, core, to, value);
    }

    /// @dev Fills the `count` `Operand` structs at `blockStart` from the
    ///      entries at `opPtr` (pulling `Literal` payloads from the literal
    ///      pool immediately following the operand section), resolving
    ///      `From`, `To`, and `Value` into 32-byte `Literal`s.
    function _operands(
        uint256 opPtr,
        uint256 blockStart,
        uint256 count,
        address core,
        address to,
        uint256 value
    ) private view {
        bytes4 avatarSelector = Module(core).avatar.selector;
        assembly {
            let litBase := add(opPtr, mul(count, OPERAND_BYTES))
            let endOp := add(blockStart, mul(count, OPERAND_SIZE))
            for {
                let op := blockStart
            } lt(op, endOp) {
                op := add(op, OPERAND_SIZE)
            } {
                /*
                 * operand, 24 bits, 3 bytes:
                 *   source [23-20] | interpretation [19-16] | indexOrOffset [15-0]
                 *
                 *   0 = Calldata, 1 = Length,
                 *   2 = ReturnData                 -> indexed (shape or return word)
                 *   4 = Literal                    -> [uint16 len | bytes] at litBase + offset
                 *   8 = From, 9 = To, 10 = Value   -> 32-byte Literal
                 */
                let packed := mload(opPtr)
                opPtr := add(opPtr, OPERAND_BYTES)
                let src := shr(252, packed)
                let lit := 0x60

                if gt(src, 3) {
                    // Written in place, then allocated once `len` is known
                    lit := mload(0x40)
                    let len := 0x20
                    switch src
                    case 4 {
                        // Source.Literal
                        let entry := add(litBase, and(shr(232, packed), 0xffff))
                        len := shr(240, mload(entry))
                        mcopy(add(lit, 0x20), add(entry, 2), len)
                    }
                    case 8 {
                        // Source.From -> staticcall core.avatar() directly into bytes
                        mstore(0x00, avatarSelector)
                        let success := staticcall(
                            gas(),
                            core,
                            0x00,
                            0x04,
                            add(lit, 0x20),
                            0x20
                        )
                        if iszero(and(success, gt(returndatasize(), 0x1f))) {
                            revert(0, 0)
                        }
                    }
                    case 9 {
                        // Source.To
                        mstore(add(lit, 0x20), to)
                    }
                    default {
                        // Source.Value (10)
                        mstore(add(lit, 0x20), value)
                    }
                    mstore(lit, len)
                    mstore(0x40, and(add(add(lit, 0x3f), len), not(0x1f)))

                    // Literal and context sources all resolve to Source.Literal
                    src := SRC_LITERAL
                    // Clear indexOrOffset so unpacked Literal has index 0
                    packed := and(packed, shl(248, 0xff))
                }

                mstore(op, src)
                mstore(add(op, 0x20), and(byte(0, packed), 0x0f))
                mstore(add(op, 0x40), and(shr(232, packed), 0xffff))
                mstore(add(op, 0x60), lit)
            }
        }
    }
}
