// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {AbiShapeFlat, ConditionFlat, Encoding, Operand, Operator, RuleFlat, Source} from "../EvaluatorTypes.sol";

/**
 * @title Packer
 * @notice Serializes a `ConditionFlat` into the buffer `Unpacker` reads.
 *
 * @dev Byte-aligned, fixed-stride sections followed by a literal pool.
 *      Integers are big-endian. Shapes and rule nodes keep the breadth-first
 *      order of the input: the children of an entry sit contiguously starting
 *      at `firstChild` (`0` when `childCount == 0`). Assumes input accepted by
 *      `Integrity`.
 *
 * ╔════════════════════════════════ BUFFER ═════════════════════════════════╗
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ HEADER (8 bytes = 64 bits)                                          │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ • version                8 bits (byte 0, currently 1)               │ ║
 * ║ │ • shapeCount            16 bits (bytes 1–2)                         │ ║
 * ║ │ • ruleNodeCount         16 bits (bytes 3–4)                         │ ║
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
 * ║ │   • firstChild           16 bits  [15–0]  (0 if childCount == 0)    │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ RULE NODES (ruleNodeCount × 8 bytes each)                           │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each node (64 bits = 8 bytes), in BFS order:                        │ ║
 * ║ │   • flags                 3 bits  [63–61]                           │ ║
 * ║ │       bit 0 (0x1): SUBTREE_HAS_ALLOWANCE                            │ ║
 * ║ │       bit 1 (0x2): SUBTREE_HAS_CALL                                 │ ║
 * ║ │       bit 2 (0x4): 0 (reserved hint)                                │ ║
 * ║ │   • operator              5 bits  [60–56]                           │ ║
 * ║ │   • operandCount          8 bits  [55–48]                           │ ║
 * ║ │   • childCount           16 bits  [47–32]                           │ ║
 * ║ │   • firstOperand         16 bits  [31–16] (0 if operandCount == 0)  │ ║
 * ║ │   • firstChild           16 bits  [15–0]  (0 if childCount == 0)    │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ OPERANDS (operandCount × 3 bytes each)                              │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each entry (24 bits = 3 bytes), in rule-then-operand order:         │ ║
 * ║ │   • source                4 bits  [23–20] (wire blocks:             │ ║
 * ║ │                                     0–3  indexed:  0=Calldata,      │ ║
 * ║ │                                                    1=Length,        │ ║
 * ║ │                                                    2=ReturnData;    │ ║
 * ║ │                                     4–7  literal:  4=Literal;       │ ║
 * ║ │                                     8–15 context:  8=From,          │ ║
 * ║ │                                                    9=To, 10=Value)  │ ║
 * ║ │   • interpretation        4 bits  [19–16]                           │ ║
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

    // Source wire codes (4-bit blocks)
    uint8 private constant WIRE_SRC_CALLDATA = 0;
    uint8 private constant WIRE_SRC_LENGTH = 1;
    uint8 private constant WIRE_SRC_RETURN_DATA = 2;
    uint8 private constant WIRE_SRC_LITERAL = 4;
    uint8 private constant WIRE_SRC_FROM = 8;
    uint8 private constant WIRE_SRC_TO = 9;
    uint8 private constant WIRE_SRC_VALUE = 10;

    function pack(
        ConditionFlat memory condition
    ) internal pure returns (bytes memory) {
        (
            uint256 operandCount,
            uint8 operandFlags,
            bool[] memory captured,
            bytes memory operands,
            bytes memory literals
        ) = _packOperands(condition.rule, condition.shapes.length);

        (bytes memory rules, uint8 ruleFlags) = _packRules(
            condition.rule,
            operandCount
        );

        return
            abi.encodePacked(
                FORMAT_VERSION,
                uint16(condition.shapes.length),
                uint16(condition.rule.length),
                uint16(operandCount),
                operandFlags | ruleFlags,
                _packShapes(condition.shapes, captured),
                rules,
                operands,
                literals
            );
    }

    function _packShapes(
        AbiShapeFlat[] memory shapes,
        bool[] memory captured
    ) private pure returns (bytes memory out) {
        uint256[] memory childCounts = new uint256[](shapes.length);
        // Per shape, over its children: sum of their head-slot words
        // (`isInline ? headWords : 1`), plus child-derived flags (bit 0 = has
        // dynamic child, bit 2 = descendant captured).
        uint256[] memory childWords = new uint256[](shapes.length);
        uint8[] memory childFlags = new uint8[](shapes.length);
        uint256 nextChild = shapes.length;

        // Backwards, so every child is done before its parent
        for (uint256 i = shapes.length; i > 0; ) {
            AbiShapeFlat memory shape = shapes[--i];

            uint8 flags;
            bool isInline = shape.encoding == Encoding.Word ||
                (shape.encoding == Encoding.Tuple &&
                    childFlags[i] & SHAPE_IS_INLINE == 0);
            if (isInline) flags |= SHAPE_IS_INLINE;
            if (captured[i]) flags |= SHAPE_CAPTURED | SHAPE_SUBTREE_CAPTURED;
            if (childFlags[i] & SHAPE_SUBTREE_CAPTURED != 0) {
                flags |= SHAPE_SUBTREE_CAPTURED;
            }

            uint256 headWords = shape.encoding == Encoding.Tuple
                ? childWords[i]
                : 1;

            if (i > 0) {
                uint256 parent = shape.parent;
                ++childCounts[parent];
                childWords[parent] += isInline ? headWords : 1;
                if (!isInline) childFlags[parent] |= SHAPE_IS_INLINE;
                if (flags & SHAPE_SUBTREE_CAPTURED != 0) {
                    childFlags[parent] |= SHAPE_SUBTREE_CAPTURED;
                }
            }

            if (childCounts[i] > 0) nextChild -= childCounts[i];

            out = abi.encodePacked(
                uint8((flags << 4) | uint8(shape.encoding)),
                shape.leadingBytes,
                uint16(headWords),
                uint16(childCounts[i]),
                uint16(childCounts[i] > 0 ? nextChild : 0),
                out
            );
        }
    }

    function _packRules(
        RuleFlat[] memory rule,
        uint256 totalOperands
    ) private pure returns (bytes memory out, uint8 headerFlags) {
        uint256[] memory childCounts = new uint256[](rule.length);
        uint8[] memory subtreeFlags = new uint8[](rule.length);
        uint256 nextChild = rule.length;

        // Backwards, so every child is done before its parent
        for (uint256 i = rule.length; i > 0; ) {
            RuleFlat memory node = rule[--i];
            uint8 flags = subtreeFlags[i];
            if (node.operator == Operator.WithinAllowance) {
                flags |= RULE_SUBTREE_HAS_ALLOWANCE;
            } else if (node.operator == Operator.Call) {
                flags |= RULE_SUBTREE_HAS_CALL;
            }

            if (i > 0) {
                ++childCounts[node.parent];
                subtreeFlags[node.parent] |= flags;
            } else {
                subtreeFlags[0] = flags;
            }

            if (node.operands.length > 0) totalOperands -= node.operands.length;
            if (childCounts[i] > 0) nextChild -= childCounts[i];

            out = abi.encodePacked(
                uint8((flags << 5) | uint8(node.operator)),
                uint8(node.operands.length),
                uint16(childCounts[i]),
                uint16(node.operands.length > 0 ? totalOperands : 0),
                uint16(childCounts[i] > 0 ? nextChild : 0),
                out
            );
        }

        if (subtreeFlags[0] & RULE_SUBTREE_HAS_ALLOWANCE != 0) {
            headerFlags |= HAS_ALLOWANCE;
        }
        if (subtreeFlags[0] & RULE_SUBTREE_HAS_CALL != 0) {
            headerFlags |= HAS_CALL;
        }
    }

    function _packOperands(
        RuleFlat[] memory rule,
        uint256 shapeCount
    )
        private
        pure
        returns (
            uint256 count,
            uint8 headerFlags,
            bool[] memory captured,
            bytes memory operands,
            bytes memory literals
        )
    {
        captured = new bool[](shapeCount);
        for (uint256 i; i < rule.length; ++i) {
            Operand[] memory ops = rule[i].operands;
            count += ops.length;
            for (uint256 j; j < ops.length; ++j) {
                Operand memory op = ops[j];
                Source source = op.source;

                uint8 wireSource;
                uint16 indexOrOffset;
                if (source == Source.Calldata) {
                    wireSource = WIRE_SRC_CALLDATA;
                    indexOrOffset = op.index;
                    captured[op.index] = true;
                } else if (source == Source.Length) {
                    wireSource = WIRE_SRC_LENGTH;
                    indexOrOffset = op.index;
                    captured[op.index] = true;
                } else if (source == Source.ReturnData) {
                    wireSource = WIRE_SRC_RETURN_DATA;
                    indexOrOffset = op.index;
                } else if (source == Source.Literal) {
                    wireSource = WIRE_SRC_LITERAL;
                    indexOrOffset = uint16(literals.length);
                    literals = abi.encodePacked(
                        literals,
                        uint16(op.literal.length),
                        op.literal
                    );
                } else if (source == Source.From) {
                    wireSource = WIRE_SRC_FROM;
                    headerFlags |= HAS_FROM;
                } else if (source == Source.To) {
                    wireSource = WIRE_SRC_TO;
                    headerFlags |= HAS_TO;
                } else {
                    wireSource = WIRE_SRC_VALUE;
                    headerFlags |= HAS_VALUE;
                }

                operands = abi.encodePacked(
                    operands,
                    uint8((uint256(wireSource) << 4) | uint256(op.i)),
                    indexOrOffset
                );
            }
        }
    }
}
