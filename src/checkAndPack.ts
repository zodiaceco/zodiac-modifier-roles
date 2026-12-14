// SPDX-License-Identifier: LGPL-3.0-only
import { checkIntegrity, checkRanges } from "./integrity.ts";
import {
  Encoding,
  Operator,
  Source,
  type Condition,
  type Hex,
  type Operand,
  type Rule,
  type Shape,
} from "./types.ts";

/**
 * Checks a condition and packs it for Core's `allow*` setters. Same result as
 * `Evaluator.pack`, without a call: the same bytes, or an
 * `InvalidConditionError` where the contract reverts.
 *
 * Core stores these bytes unchecked, so always pack with this function. For
 * an unrestricted permission, pass empty bytes to the setter instead.
 */
export function checkAndPack(condition: Condition): Hex {
  checkRanges(condition);
  checkIntegrity(condition);
  return pack(condition);
}

const FORMAT_VERSION = 1;

// Header flags
const HAS_FROM = 0x01;
const HAS_TO = 0x02;
const HAS_VALUE = 0x04;
const HAS_ALLOWANCE = 0x08;
const HAS_CALL = 0x10;

// Shape flags
const SHAPE_IS_INLINE = 0x1;
const SHAPE_IS_CAPTURED = 0x2;
const SHAPE_HAS_CAPTURED_DESCENDANT = 0x4;

/** `Packer.pack`, which documents the format. Assumes a checked condition. */
function pack({ shapes, rule }: Condition): Hex {
  const operands = rule.flatMap((node) => node.operands);
  return `0x${[
    uint8(FORMAT_VERSION),
    uint16(shapes.length),
    uint16(rule.length),
    uint16(operands.length),
    uint8(headerFlags(rule, operands)),
    packShapes(shapes, operands),
    packRules(rule),
    packOperands(operands),
    packLiterals(operands),
  ].join("")}`;
}

function headerFlags(rule: readonly Rule[], operands: readonly Operand[]) {
  const reads = (source: Source) => operands.some((o) => o.source === source);
  const uses = (operator: Operator) =>
    rule.some((node) => node.operator === operator);
  return (
    (reads(Source.From) ? HAS_FROM : 0) |
    (reads(Source.To) ? HAS_TO : 0) |
    (reads(Source.Value) ? HAS_VALUE : 0) |
    (uses(Operator.WithinAllowance) ? HAS_ALLOWANCE : 0) |
    (uses(Operator.Call) ? HAS_CALL : 0)
  );
}

function packShapes(shapes: readonly Shape[], operands: readonly Operand[]) {
  const captured = new Set(
    operands.filter(readsShape).map((operand) => operand.index),
  );
  const layouts = layoutShapes(shapes, captured);
  const childOffsets = childOffsetsOf(layouts.map((l) => l.childCount));

  return shapes
    .map(({ encoding, leadingBytes }, i) => {
      const layout = layouts[i];
      const flags =
        (layout.isDynamic ? 0 : SHAPE_IS_INLINE) |
        (captured.has(i) ? SHAPE_IS_CAPTURED : 0) |
        (layout.hasCapturedDescendant ? SHAPE_HAS_CAPTURED_DESCENDANT : 0);
      return [
        uint8((flags << 4) | encoding),
        uint16(leadingBytes),
        uint16(layout.headWords),
        uint16(layout.childCount),
        uint16(childOffsets[i]),
      ].join("");
    })
    .join("");
}

/** Fields of a shape entry derived from its subtree. */
function layoutShapes(shapes: readonly Shape[], captured: ReadonlySet<number>) {
  const layouts = shapes.map(({ encoding }) => ({
    childCount: 0,
    // A Tuple's head is the sum of its fields' slots; every other head is one word
    headWords: encoding === Encoding.Tuple ? 0 : 1,
    // A Tuple is dynamic if any field is
    isDynamic: encoding === Encoding.Buffer || encoding === Encoding.Array,
    hasCapturedDescendant: false,
  }));
  // Backwards, so that children finish before their parent
  for (let i = shapes.length - 1; i > 0; i--) {
    const node = layouts[i];
    const parent = layouts[shapes[i].parent];
    parent.childCount++;
    if (shapes[shapes[i].parent].encoding === Encoding.Tuple) {
      // An inline field sits whole in the head; a dynamic one takes an offset
      parent.headWords += node.isDynamic ? 1 : node.headWords;
      parent.isDynamic ||= node.isDynamic;
    }
    parent.hasCapturedDescendant ||=
      captured.has(i) || node.hasCapturedDescendant;
  }
  return layouts;
}

function packRules(rule: readonly Rule[]) {
  const childCounts = rule.map(() => 0);
  rule.slice(1).forEach(({ parent }) => childCounts[parent]++);
  const childOffsets = childOffsetsOf(childCounts);

  let operandStart = 0;
  return rule
    .map(({ operator, operands }, i) => {
      const entry = [
        uint8(operator),
        uint16(childCounts[i]),
        uint16(childOffsets[i]),
        uint8(operands.length),
        uint16(operands.length > 0 ? operandStart : 0),
      ].join("");
      operandStart += operands.length;
      return entry;
    })
    .join("");
}

function packOperands(operands: readonly Operand[]) {
  let literalOffset = 0;
  return operands
    .map((operand) => {
      let indexOrOffset = 0;
      if (readsShape(operand) || operand.source === Source.ReturnData) {
        indexOrOffset = operand.index;
      } else if (operand.source === Source.Literal) {
        indexOrOffset = literalOffset;
        literalOffset += 2 + literalBytes(operand).length / 2;
      }
      return uint8((operand.source << 4) | operand.i) + uint16(indexOrOffset);
    })
    .join("");
}

const packLiterals = (operands: readonly Operand[]) =>
  operands
    .filter((operand) => operand.source === Source.Literal)
    .map(literalBytes)
    .map((bytes) => uint16(bytes.length / 2) + bytes)
    .join("");

/**
 * Relative offset of each entry's first child (`0` without children): in
 * breadth-first order, the children of all entries follow the root.
 */
function childOffsetsOf(childCounts: readonly number[]) {
  let nextChild = 1;
  return childCounts.map((childCount, i) => {
    const offset = childCount > 0 ? nextChild - i : 0;
    nextChild += childCount;
    return offset;
  });
}

const readsShape = (operand: Operand) =>
  operand.source === Source.Calldata || operand.source === Source.Length;

const literalBytes = (operand: Operand) =>
  operand.literal.slice(2).toLowerCase();

const uint8 = (value: number) => value.toString(16).padStart(2, "0");
const uint16 = (value: number) => value.toString(16).padStart(4, "0");
