// SPDX-License-Identifier: LGPL-3.0-only

// The enums mirror `contracts/evaluator-next/EvaluatorTypes.sol`.

export enum Encoding {
  Word = 0,
  Buffer,
  Tuple,
  Array,
}

export enum Operator {
  Equal = 0,
  GreaterThan,
  LessThan,
  Bitmask,
  And,
  Or,
  Some,
  Every,
  Slice,
  Call,
  WithinRatio,
  WithinAllowance,
}

export enum Source {
  Calldata = 0,
  Length,
  ReturnData,
  Literal,
  From,
  To,
  Value,
}

export enum Interpretation {
  Raw = 0,
  Uint,
  Int,
}

export type Hex = `0x${string}`;

/**
 * A condition as `Evaluator.pack` takes it: `shapes` and `rule` in
 * breadth-first order, each entry with the index of its parent. See
 * `specs/integrity.md` for the rules it must follow.
 */
export type Condition = {
  shapes: readonly Shape[];
  rule: readonly Rule[];
};

export type Shape = {
  parent: number;
  encoding: Encoding;
  leadingBytes: number;
};

export type Rule = {
  parent: number;
  operator: Operator;
  operands: readonly Operand[];
};

export type Operand = {
  source: Source;
  i: Interpretation;
  /** `Calldata`, `Length`: shape index. `ReturnData`: word index. */
  index: number;
  /** `Literal`: its bytes. */
  literal: Hex;
};

/**
 * Why a condition or packed bytes were rejected:
 * - `input`: a field does not fit its ABI type
 * - `shape`, `rule`: `Evaluator.pack` reverts with `IllFormedShape` /
 *   `IllFormedRule`
 * - `packed`: not bytes `checkAndPack` returns
 */
export type InvalidConditionReason = "input" | "shape" | "rule" | "packed";

export class InvalidConditionError extends Error {
  override readonly name = "InvalidConditionError";
  readonly reason: InvalidConditionReason;
  /** The entry of `shapes` or `rule` at fault, if it is a single one. */
  readonly index: number | undefined;

  constructor(reason: InvalidConditionReason, message: string, index?: number) {
    super(index === undefined ? message : `${reason} ${index}: ${message}`);
    this.reason = reason;
    this.index = index;
  }
}
