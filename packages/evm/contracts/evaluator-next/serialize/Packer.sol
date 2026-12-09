// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding, Operator, Source} from "../EvaluatorTypes.sol";
import {Condition, Operand, Rule, Shape} from "../PackTypes.sol";

/**
 * @title Packer
 * @notice Serializes a `Condition` into the buffer `Unpacker` reads.
 *
 * @dev Byte-aligned, fixed-stride sections followed by a literal pool.
 *      Integers are big-endian. Shapes and rules keep the breadth-first
 *      order of the input: the children of an entry sit contiguously at
 *      relative offset `childOffset` (`0` when `childCount == 0`). Assumes
 *      input accepted by `Integrity`.
 *
 * ╔════════════════════════════════ BUFFER ═════════════════════════════════╗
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
 * ║ │     bits 5–7:     0 (reserved hints)                                │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ SHAPES (shapeCount × 9 bytes each)                                  │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each shape (72 bits = 9 bytes), in BFS order:                       │ ║
 * ║ │   • flags                 4 bits  [71–68]                           │ ║
 * ║ │       bit 0 (0x1): IS_INLINE                                        │ ║
 * ║ │       bit 1 (0x2): CAPTURED                                         │ ║
 * ║ │       bit 2 (0x4): SUBTREE_CAPTURED                                 │ ║
 * ║ │       bit 3 (0x8): 0 (reserved hint)                                │ ║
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
 * ║ │   • flags                 3 bits  [63–61]                           │ ║
 * ║ │       bit 0 (0x1): SUBTREE_HAS_ALLOWANCE                            │ ║
 * ║ │       bit 1 (0x2): SUBTREE_HAS_CALL                                 │ ║
 * ║ │       bit 2 (0x4): 0 (reserved hint)                                │ ║
 * ║ │   • operator              5 bits  [60–56]                           │ ║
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
 * ║ │                                           Local: slot;              │ ║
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
 *
 */
library Packer {
    uint8 internal constant FORMAT_VERSION = 1;

    // Header flags (byte 7)
    uint8 private constant HAS_FROM = 0x01;
    uint8 private constant HAS_TO = 0x02;
    uint8 private constant HAS_VALUE = 0x04;
    uint8 private constant HAS_ALLOWANCE = 0x08;
    uint8 private constant HAS_CALL = 0x10;

    // Shape flags (top nibble of byte 0)
    uint8 private constant SHAPE_IS_INLINE = 0x01;
    uint8 private constant SHAPE_CAPTURED = 0x02;
    uint8 private constant SHAPE_SUBTREE_CAPTURED = 0x04;

    // Rule flags (top 3 bits of byte 0, shifted << 5)
    uint8 private constant RULE_SUBTREE_HAS_ALLOWANCE = 0x01;
    uint8 private constant RULE_SUBTREE_HAS_CALL = 0x02;

    uint256 private constant OPERAND_BYTES = 3;

    /// @dev Subtree-derived fields for a shape entry.
    struct ShapeLayout {
        uint256 childCount;
        uint256 headWords;
        bool isDynamic;
        bool subtreeCaptured;
    }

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

    function _packShapes(
        Shape[] memory shapes,
        bool[] memory captured
    ) private pure returns (bytes memory out) {
        ShapeLayout[] memory layouts = _layoutShapes(shapes, captured);

        uint256 nextChild = 1;
        for (uint256 i; i < shapes.length; ++i) {
            ShapeLayout memory node = layouts[i];

            uint8 flags;
            if (!node.isDynamic) flags |= SHAPE_IS_INLINE;
            if (captured[i]) flags |= SHAPE_CAPTURED;
            if (node.subtreeCaptured) flags |= SHAPE_SUBTREE_CAPTURED;

            out = abi.encodePacked(
                out,
                uint8((flags << 4) | uint8(shapes[i].encoding)),
                shapes[i].leadingBytes,
                uint16(node.headWords),
                uint16(node.childCount),
                uint16(node.childCount > 0 ? nextChild - i : 0)
            );
            nextChild += node.childCount;
        }
    }

    function _layoutShapes(
        Shape[] memory shapes,
        bool[] memory captured
    ) private pure returns (ShapeLayout[] memory layouts) {
        layouts = new ShapeLayout[](shapes.length);

        // Backwards, so children finish before their parent
        for (uint256 i = shapes.length; i > 0; ) {
            ShapeLayout memory node = layouts[--i];
            Encoding encoding = shapes[i].encoding;

            // Word is inline, Buffer/Array are dynamic, Tuple is dynamic if any field is
            if (encoding == Encoding.Buffer || encoding == Encoding.Array) {
                node.isDynamic = true;
            }
            // Tuple's head is the sum of its fields' slots; every other head is 1 word
            if (encoding != Encoding.Tuple) node.headWords = 1;
            if (captured[i]) node.subtreeCaptured = true;

            if (i == 0) break;

            ShapeLayout memory parent = layouts[shapes[i].parent];
            ++parent.childCount;
            // Inline children sit whole in their parent's head; dynamic ones take a 1-word offset
            parent.headWords += node.isDynamic ? 1 : node.headWords;
            if (node.isDynamic) parent.isDynamic = true;
            if (node.subtreeCaptured) parent.subtreeCaptured = true;
        }
    }

    /*//////////////////////////////////////////////////////////////
                                 RULES
    //////////////////////////////////////////////////////////////*/

    function _packRules(
        Rule[] memory rules
    ) private pure returns (bytes memory out, uint8 headerFlags) {
        (uint256[] memory childCounts, uint8[] memory flags) = _summarizeRules(
            rules
        );

        if (flags[0] & RULE_SUBTREE_HAS_ALLOWANCE != 0) {
            headerFlags |= HAS_ALLOWANCE;
        }
        if (flags[0] & RULE_SUBTREE_HAS_CALL != 0) {
            headerFlags |= HAS_CALL;
        }

        uint256 nextChild = 1;
        uint256 nextOperand;
        for (uint256 i; i < rules.length; ++i) {
            uint256 childCount = childCounts[i];
            uint256 operandCount = rules[i].operands.length;

            out = abi.encodePacked(
                out,
                uint8((flags[i] << 5) | uint8(rules[i].operator)),
                uint16(childCount),
                uint16(childCount > 0 ? nextChild - i : 0),
                uint8(operandCount),
                uint16(operandCount > 0 ? nextOperand : 0)
            );
            nextChild += childCount;
            nextOperand += operandCount;
        }
    }

    function _summarizeRules(
        Rule[] memory rules
    )
        private
        pure
        returns (uint256[] memory childCounts, uint8[] memory flags)
    {
        childCounts = new uint256[](rules.length);
        flags = new uint8[](rules.length);

        // Backwards, so children finish before their parent
        for (uint256 i = rules.length; i > 0; ) {
            Operator operator = rules[--i].operator;
            if (operator == Operator.WithinAllowance) {
                flags[i] |= RULE_SUBTREE_HAS_ALLOWANCE;
            }
            if (operator == Operator.Call) {
                flags[i] |= RULE_SUBTREE_HAS_CALL;
            }

            if (i == 0) break;

            uint256 parent = rules[i].parent;
            ++childCounts[parent];
            flags[parent] |= flags[i];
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
        captured = new bool[](shapeCount);

        for (uint256 i; i < rules.length; ++i) {
            Operand[] memory ruleOperands = rules[i].operands;
            for (uint256 j; j < ruleOperands.length; ++j) {
                Operand memory operand = ruleOperands[j];
                Source source = operand.source;

                uint16 indexOrOffset;
                if (source == Source.Calldata || source == Source.Length) {
                    indexOrOffset = operand.index;
                    captured[operand.index] = true;
                } else if (
                    source == Source.ReturnData || source == Source.Local
                ) {
                    indexOrOffset = operand.index;
                } else if (source == Source.Literal) {
                    indexOrOffset = uint16(literals.length);
                    literals = abi.encodePacked(
                        literals,
                        uint16(operand.literal.length),
                        operand.literal
                    );
                } else if (source == Source.From) {
                    headerFlags |= HAS_FROM;
                } else if (source == Source.To) {
                    headerFlags |= HAS_TO;
                } else {
                    headerFlags |= HAS_VALUE;
                }

                operands = abi.encodePacked(
                    operands,
                    uint8((uint8(source) << 4) | uint8(operand.i)),
                    indexOrOffset
                );
            }
        }
    }
}
