import type { Hex } from "viem";

/** The ABI layout and the constraints on the values it captures. */
export type Condition = {
  shape: Shape;
  rule: Rule;
};

export type Shape = {
  encoding: Encoding;
  as?: Capture;
  leadingBytes?: number;
  children?: Shape[];
};

export type Rule = {
  operator: Operator;
  operands?: Operand[];
  children?: Rule[];
};

export type Operand =
  | {
      source: Source.Calldata;
      interpretation: Interpretation;
      capture: Capture;
    }
  | { source: Source.Length; interpretation: Interpretation; capture: Capture }
  | { source: Source.ReturnData; interpretation: Interpretation; index: number }
  | { source: Source.Literal; interpretation: Interpretation; literal: Hex }
  | { source: Source.From; interpretation: Interpretation }
  | { source: Source.To; interpretation: Interpretation }
  | { source: Source.Value; interpretation: Interpretation };

const captureBrand = Symbol("Capture");

export type Capture = { readonly [captureBrand]: true };

/** Bind this handle to a shape via `as` and reuse it in each operand that reads it. */
export const capture = (): Capture => ({ [captureBrand]: true });

export const isCapture = (value: unknown): value is Capture =>
  typeof value === "object" && value !== null && captureBrand in value;

// Mirrors `contracts/interfaces/Encoding.sol`
export enum Encoding {
  Word = 0,
  Buffer,
  Tuple,
  Array,
}

// Mirrors `contracts/evaluator/EvaluatorTypes.sol`
export enum Operator {
  // Leaves Pure
  Equal = 0,
  NotEqual,
  GreaterThan,
  LessThan,
  Bitmask,
  // Containers
  And,
  Or,
  Some,
  Every,
  Slice,
  Call,
  // Leaves View
  WithinRatio,
  WithinAllowance,
}

export enum Source {
  Calldata = 0,
  Length,
  ReturnData,
  Literal,
  // Execution context
  From,
  To,
  Value,
}

export enum Interpretation {
  Raw = 0,
  Uint,
  Int,
}

export enum Status {
  Ok = 0,
  Malformed,
  OrViolation,
  NotEqual,
  Equal,
  NotGreaterThan,
  NotLessThan,
  ArrayLengthMismatch,
  SomeViolation,
  BitmaskViolation,
  RatioZeroReference,
  RatioBelowMin,
  RatioAboveMax,
  PricingAdapterNotAContract,
  PricingAdapterReverted,
  PricingAdapterInvalidResult,
  PricingAdapterZeroPrice,
  AllowanceExceeded,
  CallNotAContract,
  CallReverted,
  CallInvalidResult,
}
