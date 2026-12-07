// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {AbiShapeFlat, ConditionFlat, Operand, RuleFlat, Source} from "../EvaluatorTypes.sol";

/**
 * @title Packer
 * @notice Serializes a `ConditionFlat` into the buffer `Unpacker` reads.
 *
 * @dev Byte-aligned, fixed-stride sections followed by a literal pool.
 *      Integers are big-endian. Shapes and rule nodes keep the breadth-first
 *      order of the input: the children of an entry are the next `childCount`
 *      entries not yet given to a parent. Assumes input accepted by
 *      `Integrity`.
 *
 * ╔════════════════════════════════ BUFFER ═════════════════════════════════╗
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ HEADER (6 bytes = 48 bits)                                          │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ • shapeCount            16 bits (bytes 0-1)                         │ ║
 * ║ │ • ruleNodeCount         16 bits (bytes 2-3)                         │ ║
 * ║ │ • operandCount          16 bits (bytes 4-5)                         │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ SHAPES (shapeCount × 5 bytes each)                                  │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each shape (40 bits = 5 bytes), in BFS order:                       │ ║
 * ║ │   • encoding              8 bits  [39-32]                           │ ║
 * ║ │   • leadingBytes         16 bits  [31-16]                           │ ║
 * ║ │   • childCount           16 bits  [15-0]                            │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ RULE NODES (ruleNodeCount × 4 bytes each)                           │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each node (32 bits = 4 bytes), in BFS order:                        │ ║
 * ║ │   • operator              8 bits  [31-24]                           │ ║
 * ║ │   • operandCount          8 bits  [23-16]                           │ ║
 * ║ │   • childCount           16 bits  [15-0]                            │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ OPERANDS (operandCount × 3 bytes each)                              │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each entry (24 bits = 3 bytes), in rule-then-operand order:         │ ║
 * ║ │   • source                4 bits  [23-20]                           │ ║
 * ║ │   • interpretation        4 bits  [19-16]                           │ ║
 * ║ │   • index                16 bits  [15-0] (Calldata, Length: shape;  │ ║
 * ║ │                                           ReturnData: word;         │ ║
 * ║ │                                           0 otherwise)              │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ LITERALS (variable length)                                          │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ One entry per `Source.Literal` operand, in operand order:           │ ║
 * ║ │   • length               16 bits                                    │ ║
 * ║ │   • data                  N bytes                                   │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ╚═════════════════════════════════════════════════════════════════════════╝
 *
 */
library Packer {
    function pack(
        ConditionFlat memory condition
    ) internal pure returns (bytes memory) {
        (
            bytes memory rule,
            uint16 operandCount,
            bytes memory operands,
            bytes memory literals
        ) = _packRule(condition.rule);

        return
            abi.encodePacked(
                uint16(condition.shapes.length),
                uint16(condition.rule.length),
                operandCount,
                _packShapes(condition.shapes),
                rule,
                operands,
                literals
            );
    }

    function _packShapes(
        AbiShapeFlat[] memory shapes
    ) private pure returns (bytes memory out) {
        uint256[] memory childCounts = new uint256[](shapes.length);
        for (uint256 i = shapes.length; i > 0; ) {
            AbiShapeFlat memory shape = shapes[--i];
            if (i > 0) ++childCounts[shape.parent];

            out = abi.encodePacked(
                uint8(shape.encoding),
                shape.leadingBytes,
                uint16(childCounts[i]),
                out
            );
        }
    }

    function _packRule(
        RuleFlat[] memory rule
    )
        private
        pure
        returns (
            bytes memory nodes,
            uint16 operandCount,
            bytes memory operands,
            bytes memory literals
        )
    {
        uint256[] memory childCounts = new uint256[](rule.length);
        for (uint256 i = rule.length; i > 0; ) {
            RuleFlat memory node = rule[--i];
            if (i > 0) ++childCounts[node.parent];

            nodes = abi.encodePacked(
                uint8(node.operator),
                uint8(node.operands.length),
                uint16(childCounts[i]),
                nodes
            );

            for (uint256 j = node.operands.length; j > 0; ) {
                Operand memory op = node.operands[--j];
                Source source = op.source;
                ++operandCount;

                operands = abi.encodePacked(
                    uint8((uint256(source) << 4) | uint256(op.i)),
                    source == Source.Calldata ||
                        source == Source.Length ||
                        source == Source.ReturnData
                        ? op.index
                        : uint16(0),
                    operands
                );
                if (source == Source.Literal) {
                    literals = abi.encodePacked(
                        uint16(op.literal.length),
                        op.literal,
                        literals
                    );
                }
            }
        }
    }
}
