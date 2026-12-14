// SPDX-License-Identifier: LGPL-3.0-only
import { checkAndPack } from "./checkAndPack.ts";
import {
  InvalidConditionError,
  Source,
  type Condition,
  type Hex,
  type Operand,
} from "./types.ts";

const HEADER_BYTES = 8;
const SHAPE_BYTES = 9;
const RULE_BYTES = 8;
const OPERAND_BYTES = 3;

/**
 * The condition in bytes `checkAndPack` returned. Throws an
 * `InvalidConditionError` with reason `packed` for all other bytes: Core stores conditions
 * unchecked, and what the evaluator makes of such bytes is undefined.
 *
 * Takes what was passed to Core's setter, without the zero byte Core puts in
 * front when it stores them. Empty bytes mean no condition: handle them
 * before calling this.
 *
 * Fields the format does not have are zero or `0x`: the parent of each root,
 * the `index` of operands that have none, and the `literal` of operands other
 * than `Literal`.
 */
export function unpack(packed: Hex): Condition {
  const condition = decode(packed);
  if (repack(condition) !== packed.toLowerCase()) {
    throw new InvalidConditionError("packed", "not the packing of a condition");
  }
  return condition;
}

/** `checkAndPack`, reporting an invalid condition as invalid packed bytes. */
function repack(condition: Condition): Hex {
  try {
    return checkAndPack(condition);
  } catch (error) {
    if (!(error instanceof InvalidConditionError)) throw error;
    throw new InvalidConditionError(
      "packed",
      `holds an invalid condition: ${error.message}`,
    );
  }
}

/** Whether `packed` is the result of `checkAndPack` for some condition. */
export function isValidPacked(packed: Hex): boolean {
  try {
    unpack(packed);
    return true;
  } catch (error) {
    if (error instanceof InvalidConditionError) return false;
    throw error;
  }
}

/**
 * Reads the fields without validating them, which packing the result again
 * does. The checks here only bound the work on bytes that declare more than
 * they hold.
 */
function decode(packed: Hex): Condition {
  const fail = (message: string) =>
    new InvalidConditionError("packed", message);

  if (!/^0x[0-9a-fA-F]*$/.test(packed) || packed.length % 2 !== 0) {
    throw fail("not a hex byte string");
  }
  const length = (packed.length - 2) / 2;
  const uint = (offset: number, bytes: number) =>
    parseInt(packed.slice(2 + 2 * offset, 2 + 2 * (offset + bytes)), 16);

  if (length < HEADER_BYTES) throw fail("shorter than the header");
  const version = uint(0, 1);
  if (version !== 1) throw fail(`unsupported format version ${version}`);
  const shapeCount = uint(1, 2);
  const ruleCount = uint(3, 2);
  const operandCount = uint(5, 2);

  const rulesStart = HEADER_BYTES + SHAPE_BYTES * shapeCount;
  const operandsStart = rulesStart + RULE_BYTES * ruleCount;
  const literalsStart = operandsStart + OPERAND_BYTES * operandCount;
  if (length < literalsStart) throw fail("truncated");

  /** The parents of breadth-first entries, from their child counts. */
  const parents = (count: number, childCount: (index: number) => number) => {
    const result = [0];
    for (let i = 0; i < count; i++) {
      const children = childCount(i);
      if (result.length + children > count) throw fail("too many children");
      for (let k = 0; k < children; k++) result.push(i);
    }
    if (result.length !== count) throw fail("too few children");
    return result;
  };

  const shapes = parents(shapeCount, (i) =>
    uint(HEADER_BYTES + SHAPE_BYTES * i + 5, 2),
  ).map((parent, i) => {
    const entry = HEADER_BYTES + SHAPE_BYTES * i;
    return {
      parent,
      encoding: uint(entry, 1) & 0x0f,
      leadingBytes: uint(entry + 1, 2),
    };
  });

  let literalBytes = 0;
  const operand = (index: number): Operand => {
    const entry = operandsStart + OPERAND_BYTES * index;
    if (entry + OPERAND_BYTES > literalsStart) throw fail("no such operand");
    const source: Source = uint(entry, 1) >> 4;
    const indexOrOffset = uint(entry + 1, 2);
    let literal: Hex = "0x";
    if (source === Source.Literal) {
      const start = literalsStart + indexOrOffset;
      if (start + 2 > length) throw fail("no such literal");
      const size = uint(start, 2);
      literalBytes += 2 + size;
      if (literalsStart + literalBytes > length) throw fail("no such literal");
      literal = `0x${packed.slice(2 + 2 * (start + 2), 2 + 2 * (start + 2 + size)).toLowerCase()}`;
    }
    return {
      source,
      i: uint(entry, 1) & 0x0f,
      index: source <= Source.ReturnData ? indexOrOffset : 0,
      literal,
    };
  };

  let operandTotal = 0;
  const rule = parents(ruleCount, (i) =>
    uint(rulesStart + RULE_BYTES * i + 1, 2),
  ).map((parent, i) => {
    const entry = rulesStart + RULE_BYTES * i;
    const count = uint(entry + 5, 1);
    const start = uint(entry + 6, 2);
    operandTotal += count;
    if (operandTotal > operandCount) throw fail("too many operands");
    return {
      parent,
      operator: uint(entry, 1),
      operands: Array.from({ length: count }, (_, j) => operand(start + j)),
    };
  });

  return { shapes, rule };
}
