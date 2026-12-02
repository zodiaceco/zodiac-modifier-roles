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
 *      Integers are big-endian. Nodes keep the breadth-first order of the
 *      input: the children of a node are the next `childCount` nodes not yet
 *      given to a parent. Assumes input accepted by `Integrity`.
 *
 * ╔════════════════════════════════ BUFFER ═════════════════════════════════╗
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ HEADER (7 bytes = 56 bits)                                          │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ • shapeNodeCount        16 bits (bytes 0-1)                         │ ║
 * ║ │ • ruleNodeCount         16 bits (bytes 2-3)                         │ ║
 * ║ │ • operandCount          16 bits (bytes 4-5)                         │ ║
 * ║ │ • maxCaptureId           8 bits (byte 6)                            │ ║
 * ║ └─────────────────────────────────────────────────────────────────────┘ ║
 * ║ ┌─────────────────────────────────────────────────────────────────────┐ ║
 * ║ │ SHAPE NODES (shapeNodeCount × 6 bytes each)                         │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each node (48 bits = 6 bytes), in BFS order:                        │ ║
 * ║ │   • encoding              8 bits  [47-40]                           │ ║
 * ║ │   • captureId             8 bits  [39-32]                           │ ║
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
 * ║ │ OPERANDS (operandCount × 2 bytes each)                              │ ║
 * ║ ├─────────────────────────────────────────────────────────────────────┤ ║
 * ║ │ Each entry (16 bits = 2 bytes), in rule-then-operand order:         │ ║
 * ║ │   • source                4 bits  [15-12]                           │ ║
 * ║ │   • interpretation        4 bits  [11-8]                            │ ║
 * ║ │   • index                 8 bits  [7-0]  (Capture / ReturnData;     │ ║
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
        (bytes memory shape, uint8 maxCaptureId) = _packShape(condition.shape);
        (
            bytes memory rule,
            uint16 operandCount,
            bytes memory operands,
            bytes memory literals
        ) = _packRule(condition.rule);

        return
            abi.encodePacked(
                uint16(condition.shape.length),
                uint16(condition.rule.length),
                operandCount,
                maxCaptureId,
                shape,
                rule,
                operands,
                literals
            );
    }

    function _packShape(
        AbiShapeFlat[] memory shape
    ) private pure returns (bytes memory out, uint8 maxCaptureId) {
        uint256[] memory childCounts = new uint256[](shape.length);
        for (uint256 i = shape.length; i > 0; ) {
            AbiShapeFlat memory node = shape[--i];
            if (i > 0) ++childCounts[node.parent];
            if (node.captureId > maxCaptureId) maxCaptureId = node.captureId;

            out = abi.encodePacked(
                uint8(node.encoding),
                node.captureId,
                node.leadingBytes,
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
                    source == Source.Capture || source == Source.ReturnData
                        ? op.captureId
                        : uint8(0),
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
