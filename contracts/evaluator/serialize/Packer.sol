// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding} from "../../interfaces/Encoding.sol";

import {Operator, Source} from "../EvaluatorTypes.sol";
import {Condition, Operand, Rule, Shape} from "../ExternalTypes.sol";

/**
 * @title Packer - Serializes a `Condition` into the buffer `Unpacker` reads.
 *
 * @dev   Integers are big-endian. Assumes a well-formed `Condition`
 *        (`Integrity`).
 *
 * ╔════════════════════════ PACKED CONDITION BUFFER ════════════════════════╗
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ HEADER (8 bytes = 64 bits)                                          │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ • version                8 bits (byte 0, currently 1)               │ ║
 * ║ │ • shapeCount            16 bits (bytes 1–2)                         │ ║
 * ║ │ • ruleCount             16 bits (bytes 3–4)                         │ ║
 * ║ │ • operandCount          16 bits (bytes 5–6)                         │ ║
 * ║ │ • flags                  8 bits (byte 7)                            │ ║
 * ║ │     bit 0 (0x01): HAS_FROM                                          │ ║
 * ║ │     bit 1 (0x02): HAS_TO                                            │ ║
 * ║ │     bit 2 (0x04): HAS_VALUE                                         │ ║
 * ║ │     bit 3 (0x08): HAS_ALLOWANCE                                     │ ║
 * ║ │     bit 4 (0x10): HAS_CALL                                          │ ║
 * ║ │     bits 5–7:     0                                                 │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ SHAPES (shapeCount × 9 bytes each)                                  │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each shape (72 bits = 9 bytes), in BFS order:                       │ ║
 * ║ │   • flags                 4 bits  [71–68]                           │ ║
 * ║ │       bit 0 (0x1): IS_INLINE                                        │ ║
 * ║ │       bit 1 (0x2): HAS_SELF_CAPTURE                                 │ ║
 * ║ │       bit 2 (0x4): HAS_INNER_CAPTURE                                │ ║
 * ║ │       bit 3 (0x8): 0                                                │ ║
 * ║ │   • encoding              4 bits  [67–64]                           │ ║
 * ║ │   • leadingBytes         16 bits  [63–48]                           │ ║
 * ║ │   • headWords            16 bits  [47–32] (derived, see `Shape`)    │ ║
 * ║ │   • childCount           16 bits  [31–16]                           │ ║
 * ║ │   • childOffset          16 bits  [15–0]  (rel; 0 if no children)   │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ RULES (ruleCount × 8 bytes each)                                    │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each rule (64 bits = 8 bytes), in BFS order:                        │ ║
 * ║ │   • operator              8 bits  [63–56]                           │ ║
 * ║ │   • childCount           16 bits  [55–40]                           │ ║
 * ║ │   • childOffset          16 bits  [39–24] (rel; 0 if no children)   │ ║
 * ║ │   • operandCount          8 bits  [23–16]                           │ ║
 * ║ │   • operandStart         16 bits  [15–0]  (0 if operandCount == 0)  │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ OPERANDS (operandCount × 3 bytes each)                              │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each entry (24 bits = 3 bytes), in rule-then-operand order:         │ ║
 * ║ │   • source                4 bits  [23–20] (`uint8(Source)`)         │ ║
 * ║ │   • interpretation        4 bits  [19–16] (`uint8(Interpretation)`) │ ║
 * ║ │   • indexOrOffset        16 bits  [15–0] (Calldata, Length: shape;  │ ║
 * ║ │                                           ReturnData: word;         │ ║
 * ║ │                                           Literal: offset in pool;  │ ║
 * ║ │                                           0 otherwise)              │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ LITERALS (variable length)                                          │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Entries addressed by byte offset from `Operand.indexOrOffset`:      │ ║
 * ║ │   • length               16 bits                                    │ ║
 * ║ │   • data                  N bytes                                   │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ╚═════════════════════════════════════════════════════════════════════════╝
 */
library Packer {
    uint8 private constant FORMAT_VERSION = 1;

    // Header flags (byte 7)
    uint8 private constant HAS_FROM = 0x01;
    uint8 private constant HAS_TO = 0x02;
    uint8 private constant HAS_VALUE = 0x04;
    uint8 private constant HAS_ALLOWANCE = 0x08;
    uint8 private constant HAS_CALL = 0x10;

    // Shape flags (top nibble of byte 0)
    uint8 private constant SHAPE_IS_INLINE = 0x01;
    uint8 private constant SHAPE_HAS_SELF_CAPTURE = 0x02;
    uint8 private constant SHAPE_HAS_INNER_CAPTURE = 0x04;

    uint256 private constant SHAPE_BYTES = 9;
    uint256 private constant RULE_BYTES = 8;
    uint256 private constant OPERAND_BYTES = 3;

    function pack(
        Condition memory condition
    ) internal pure returns (bytes memory) {
        Shape[] memory shapes = condition.shapes;
        Rule[] memory rules = condition.rule;

        (
            bytes memory operands,
            bytes memory literals,
            bool[] memory captured,
            uint8 sourceFlags
        ) = _packOperands(rules, shapes.length);
        (bytes memory packedRules, uint8 ruleFlags) = _packRules(rules);

        return
            abi.encodePacked(
                FORMAT_VERSION,
                uint16(shapes.length),
                uint16(rules.length),
                uint16(operands.length / OPERAND_BYTES),
                sourceFlags | ruleFlags,
                _packShapes(shapes, captured),
                packedRules,
                operands,
                literals
            );
    }

    /*//////////////////////////////////////////////////////////////
                                 SHAPES
    //////////////////////////////////////////////////////////////*/

    /// @dev Fields derived from a shape's subtree before packing it.
    struct Entry {
        uint256 childCount;
        uint256 headWords;
        bool isDynamic;
        bool hasInnerCapture;
    }

    function _packShapes(
        Shape[] memory shapes,
        bool[] memory captured
    ) private pure returns (bytes memory out) {
        Entry[] memory entries = _shapeEntries(shapes, captured);

        out = new bytes(shapes.length * SHAPE_BYTES);
        uint256 nextChild = 1;
        for (uint256 i; i < shapes.length; ++i) {
            Entry memory entry = entries[i];

            uint8 flags;
            if (!entry.isDynamic) flags |= SHAPE_IS_INLINE;
            if (captured[i]) flags |= SHAPE_HAS_SELF_CAPTURE;
            if (entry.hasInnerCapture) flags |= SHAPE_HAS_INNER_CAPTURE;

            _write(
                out,
                i * SHAPE_BYTES,
                abi.encodePacked(
                    uint8((flags << 4) | uint8(shapes[i].encoding)),
                    shapes[i].leadingBytes,
                    uint16(entry.headWords),
                    uint16(entry.childCount),
                    uint16(entry.childCount > 0 ? nextChild - i : 0)
                )
            );
            nextChild += entry.childCount;
        }
    }

    function _shapeEntries(
        Shape[] memory shapes,
        bool[] memory captured
    ) private pure returns (Entry[] memory entries) {
        entries = new Entry[](shapes.length);

        // Walk backwards so each child is processed before its parent.
        for (uint256 i = shapes.length; i > 0;) {
            Entry memory entry = entries[--i];
            Encoding encoding = shapes[i].encoding;

            // A `Tuple` is dynamic if any of its children are dynamic.
            if (encoding == Encoding.Buffer || encoding == Encoding.Array) {
                entry.isDynamic = true;
            }
            // Children have already contributed to the head of a `Tuple`.
            // Every other head is one word.
            if (encoding != Encoding.Tuple) entry.headWords = 1;

            if (i == 0) break;

            Entry memory parent = entries[shapes[i].parent];
            ++parent.childCount;
            // Inline children occupy their full size in the parent's head.
            // Dynamic children contribute a one-word offset.
            parent.headWords += entry.isDynamic ? 1 : entry.headWords;
            if (entry.isDynamic) parent.isDynamic = true;
            if (captured[i] || entry.hasInnerCapture) {
                parent.hasInnerCapture = true;
            }
        }
    }

    /*//////////////////////////////////////////////////////////////
                                 RULES
    //////////////////////////////////////////////////////////////*/

    function _packRules(
        Rule[] memory rules
    ) private pure returns (bytes memory out, uint8 headerFlags) {
        uint256[] memory childCounts = new uint256[](rules.length);
        for (uint256 i = 1; i < rules.length; ++i) {
            ++childCounts[rules[i].parent];
        }

        out = new bytes(rules.length * RULE_BYTES);
        uint256 nextChild = 1;
        uint256 nextOperand;
        for (uint256 i; i < rules.length; ++i) {
            Operator operator = rules[i].operator;
            if (operator == Operator.WithinAllowance) {
                headerFlags |= HAS_ALLOWANCE;
            } else if (operator == Operator.Call) {
                headerFlags |= HAS_CALL;
            }

            uint256 childCount = childCounts[i];
            uint256 operandCount = rules[i].operands.length;

            _write(
                out,
                i * RULE_BYTES,
                abi.encodePacked(
                    uint8(operator),
                    uint16(childCount),
                    uint16(childCount > 0 ? nextChild - i : 0),
                    uint8(operandCount),
                    uint16(operandCount > 0 ? nextOperand : 0)
                )
            );
            nextChild += childCount;
            nextOperand += operandCount;
        }
    }

    /*//////////////////////////////////////////////////////////////
                          OPERANDS AND LITERALS
    //////////////////////////////////////////////////////////////*/

    function _packOperands(
        Rule[] memory rules,
        uint256 shapeCount
    )
        private
        pure
        returns (
            bytes memory operands,
            bytes memory literals,
            bool[] memory captured,
            uint8 headerFlags
        )
    {
        (uint256 operandBytes, uint256 literalBytes) = _operandSizes(rules);
        operands = new bytes(operandBytes);
        literals = new bytes(literalBytes);
        captured = new bool[](shapeCount);

        uint256 nextOperand;
        uint256 nextLiteral;
        for (uint256 i; i < rules.length; ++i) {
            Operand[] memory ruleOperands = rules[i].operands;
            for (uint256 j; j < ruleOperands.length; ++j) {
                Operand memory operand = ruleOperands[j];
                Source source = operand.source;

                uint16 indexOrOffset;
                if (source == Source.Calldata || source == Source.Length) {
                    indexOrOffset = operand.index;
                    captured[operand.index] = true;
                } else if (source == Source.ReturnData) {
                    indexOrOffset = operand.index;
                } else if (source == Source.Literal) {
                    indexOrOffset = uint16(nextLiteral);
                    nextLiteral = _write(
                        literals,
                        nextLiteral,
                        abi.encodePacked(
                            uint16(operand.literal.length),
                            operand.literal
                        )
                    );
                } else if (source == Source.From) {
                    headerFlags |= HAS_FROM;
                } else if (source == Source.To) {
                    headerFlags |= HAS_TO;
                } else if (source == Source.Value) {
                    headerFlags |= HAS_VALUE;
                }

                nextOperand = _write(
                    operands,
                    nextOperand,
                    abi.encodePacked(
                        uint8(
                            (uint8(source) << 4) | uint8(operand.interpretation)
                        ),
                        indexOrOffset
                    )
                );
            }
        }
    }

    /// @dev Byte lengths of the operands and literals sections.
    function _operandSizes(
        Rule[] memory rules
    ) private pure returns (uint256 operandBytes, uint256 literalBytes) {
        for (uint256 i; i < rules.length; ++i) {
            Operand[] memory operands = rules[i].operands;
            operandBytes += operands.length * OPERAND_BYTES;
            for (uint256 j; j < operands.length; ++j) {
                if (operands[j].source == Source.Literal) {
                    literalBytes += 2 + operands[j].literal.length;
                }
            }
        }
    }

    /*//////////////////////////////////////////////////////////////
                                 OUTPUT
    //////////////////////////////////////////////////////////////*/

    /// @dev Writes `entry` at `offset` and returns the offset after it.
    ///      Sections are allocated once and filled in place. Appending with
    ///      `abi.encodePacked` would copy the section for every entry, and
    ///      large conditions would exceed the gas cap of an `eth_call`.
    function _write(
        bytes memory out,
        uint256 offset,
        bytes memory entry
    ) private pure returns (uint256 end) {
        end = offset + entry.length;
        assert(end <= out.length);
        assembly {
            mcopy(add(add(out, 0x20), offset), add(entry, 0x20), mload(entry))
        }
    }
}
