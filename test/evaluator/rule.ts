/** Builders for the rule half of a condition. */
import { maxInt256, minInt256, numberToHex } from "viem";
import type { Hex } from "viem";

import type { Capture } from "./shape.ts";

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
  // Patched to Literal on unpack
  From,
  To,
  Value,
}

export enum Interpretation {
  Raw = 0,
  Uint,
  Int,
}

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

export const from: Operand = {
  source: Source.From,
  interpretation: Interpretation.Raw,
};
export const to: Operand = {
  source: Source.To,
  interpretation: Interpretation.Raw,
};
export const value: Operand = {
  source: Source.Value,
  interpretation: Interpretation.Raw,
};
export const avatar: Operand = from;
export const etherValue: Operand = value;
export const ret = (index = 0): Operand => ({
  source: Source.ReturnData,
  interpretation: Interpretation.Raw,
  index,
});
/**
 * The length of an `Array` (element count) or `Buffer` (byte length) capture,
 * as one unsigned word. Wrap with `int()` or `raw()` to read it otherwise.
 */
export const len = (capture: Capture): Operand => ({
  source: Source.Length,
  interpretation: Interpretation.Uint,
  capture,
});

export type Rule = {
  operator: Operator;
  operands?: Operand[];
  children?: Rule[];
};

const isCapture = (v: unknown): v is Capture =>
  typeof v === "object" && v !== null && "__capture" in v;

const isOperand = (v: unknown): v is Operand =>
  typeof v === "object" && v !== null && "source" in v;

export type OperandInput = Capture | Operand | Hex | bigint | number;

/** Interprets an operand as `Interpretation.Uint` (encoding numbers as one unsigned word). */
export const uint = (v: OperandInput): Operand => {
  if (isOperand(v)) return { ...v, interpretation: Interpretation.Uint };
  if (isCapture(v)) {
    return {
      source: Source.Calldata,
      interpretation: Interpretation.Uint,
      capture: v,
    };
  }
  const literal =
    typeof v === "string" ? v : numberToHex(BigInt(v), { size: 32 });
  return {
    source: Source.Literal,
    interpretation: Interpretation.Uint,
    literal,
  };
};

/** Interprets an operand as `Interpretation.Int` (encoding numbers as one two's-complement word). */
export const int = (v: OperandInput): Operand => {
  if (isOperand(v)) return { ...v, interpretation: Interpretation.Int };
  if (isCapture(v)) {
    return {
      source: Source.Calldata,
      interpretation: Interpretation.Int,
      capture: v,
    };
  }
  if (typeof v !== "string") {
    const n = BigInt(v);
    if (n < minInt256 || n > maxInt256) {
      throw new Error(`Value ${n} is out of int256 range`);
    }
  }
  const literal =
    typeof v === "string"
      ? v
      : numberToHex(BigInt.asUintN(256, BigInt(v)), { size: 32 });
  return {
    source: Source.Literal,
    interpretation: Interpretation.Int,
    literal,
  };
};

const isNumeric = (v: OperandInput): v is bigint | number =>
  typeof v === "bigint" || typeof v === "number";

const explicitInterpretation = (
  v: OperandInput,
): Interpretation | undefined => {
  if (isOperand(v) && v.interpretation !== Interpretation.Raw)
    return v.interpretation;
  if (isNumeric(v) && BigInt(v) < 0n) return Interpretation.Int;
  return undefined;
};

const toEqualOperand = (v: OperandInput, peer?: Interpretation): Operand => {
  if (isOperand(v)) return v;
  if (isCapture(v)) {
    return {
      source: Source.Calldata,
      interpretation: Interpretation.Raw,
      capture: v,
    };
  }
  if (typeof v === "string") {
    return {
      source: Source.Literal,
      interpretation: Interpretation.Raw,
      literal: v,
    };
  }
  const n = BigInt(v);
  if (n < 0n || peer === Interpretation.Int) return int(n);
  return uint(n);
};

/** Defaults raw operands to `Interpretation.Uint` (or `Interpretation.Int` for signed numbers). */
const toOrderOperand = (v: OperandInput, peer?: Interpretation): Operand => {
  if (isOperand(v)) {
    return v.interpretation === Interpretation.Raw
      ? { ...v, interpretation: Interpretation.Uint }
      : v;
  }
  if (isCapture(v) || typeof v === "string") return uint(v);
  const n = BigInt(v);
  if (n < 0n || peer === Interpretation.Int) return int(n);
  return uint(n);
};

const toCaptureOperand = (c: Capture): Operand => ({
  source: Source.Calldata,
  interpretation: Interpretation.Raw,
  capture: c,
});

const toSliceBound = (v: OperandInput): Operand => {
  if (isOperand(v)) {
    return v.interpretation === Interpretation.Raw
      ? { ...v, interpretation: Interpretation.Int }
      : v;
  }
  if (isCapture(v)) {
    return {
      source: Source.Calldata,
      interpretation: Interpretation.Int,
      capture: v,
    };
  }
  const literal =
    typeof v === "string"
      ? v
      : numberToHex(BigInt.asUintN(256, BigInt(v)), { size: 32 });
  return {
    source: Source.Literal,
    interpretation: Interpretation.Int,
    literal,
  };
};

export const and = (...children: Rule[]): Rule => ({
  operator: Operator.And,
  children,
});

export const or = (...children: Rule[]): Rule => ({
  operator: Operator.Or,
  children,
});

/**
 * Compares two operands with matching `Interpretation`: `Raw` for exact bytes,
 * `Uint` for unsigned integers, or `Int` for signed integers.
 */
const equality = (
  operator: Operator.Equal | Operator.NotEqual,
  left: OperandInput,
  right: OperandInput,
): Rule => {
  const a = toEqualOperand(left, explicitInterpretation(right));
  const b = toEqualOperand(right, explicitInterpretation(left));
  if (a.interpretation !== b.interpretation) {
    throw new Error(
      "eq/neq require matching Interpretation on both operands; wrap with uint() or int()",
    );
  }
  return { operator, operands: [a, b] };
};

export const eq = (left: OperandInput, right: OperandInput): Rule =>
  equality(Operator.Equal, left, right);

export const neq = (left: OperandInput, right: OperandInput): Rule =>
  equality(Operator.NotEqual, left, right);

const order = (
  operator: Operator.GreaterThan | Operator.LessThan,
  left: OperandInput,
  right: OperandInput,
): Rule => {
  const a = toOrderOperand(left, explicitInterpretation(right));
  const b = toOrderOperand(right, explicitInterpretation(left));
  if (a.interpretation !== b.interpretation) {
    throw new Error(
      "gt/lt require matching Interpretation on both operands; wrap with uint() or int()",
    );
  }
  return { operator, operands: [a, b] };
};

export const gt = (left: OperandInput, right: OperandInput): Rule =>
  order(Operator.GreaterThan, left, right);

export const lt = (left: OperandInput, right: OperandInput): Rule =>
  order(Operator.LessThan, left, right);

const toArrayOperands = (arrays: Capture | Capture[]): Operand[] =>
  (Array.isArray(arrays) ? arrays : [arrays]).map(toCaptureOperand);

export const some = (arrays: Capture | Capture[], child: Rule): Rule => ({
  operator: Operator.Some,
  operands: toArrayOperands(arrays),
  children: [child],
});

export const every = (arrays: Capture | Capture[], child: Rule): Rule => ({
  operator: Operator.Every,
  operands: toArrayOperands(arrays),
  children: [child],
});

const isRule = (v: unknown): v is Rule =>
  typeof v === "object" && v !== null && "operator" in v;

export function slice(target: Capture, start: OperandInput, child: Rule): Rule;
export function slice(
  target: Capture,
  start: OperandInput,
  end: OperandInput,
  child: Rule,
): Rule;
export function slice(
  target: Capture,
  start: OperandInput,
  endOrChild: OperandInput | Rule,
  maybeChild?: Rule,
): Rule {
  if (isRule(endOrChild)) {
    return {
      operator: Operator.Slice,
      operands: [toCaptureOperand(target), toSliceBound(start)],
      children: [endOrChild],
    };
  }
  return {
    operator: Operator.Slice,
    operands: [
      toCaptureOperand(target),
      toSliceBound(start),
      toSliceBound(endOrChild),
    ],
    children: [maybeChild!],
  };
}

/** Interprets an operand as `Interpretation.Raw`. */
export const raw = (v: OperandInput): Operand => {
  if (isOperand(v)) return { ...v, interpretation: Interpretation.Raw };
  if (isCapture(v)) return toCaptureOperand(v);
  const literal =
    typeof v === "string" ? v : numberToHex(BigInt(v), { size: 32 });
  return {
    source: Source.Literal,
    interpretation: Interpretation.Raw,
    literal,
  };
};

/** `(value & mask) == expected` across all bytes (same non-zero length). */
export const bitmask = (
  value: OperandInput,
  mask: OperandInput,
  expected: OperandInput,
): Rule => ({
  operator: Operator.Bitmask,
  operands: [raw(value), raw(mask), raw(expected)],
});

/** A pricing adapter as a `Uint` address word: one zero byte when there is none. */
const toAdapter = (adapter?: OperandInput): Operand => uint(adapter ?? "0x00");

export type WithinRatioOptions = {
  minBps?: OperandInput;
  maxBps?: OperandInput;
  refDecimals?: OperandInput;
  relDecimals?: OperandInput;
  refAdapter?: OperandInput;
  refParams?: OperandInput;
  relAdapter?: OperandInput;
  relParams?: OperandInput;
};

/**
 * Checks that `rel` is within `[minBps, maxBps]` basis points of `ref`, with
 * optional decimal scaling (6 operands) and `IPricing` adapters (8 or 10
 * operands).
 */
export const withinRatio = (
  ref: OperandInput,
  rel: OperandInput,
  options: WithinRatioOptions,
): Rule => {
  const base: Operand[] = [
    uint(ref),
    uint(rel),
    uint(options.minBps ?? 0),
    uint(options.maxBps ?? 0),
  ];

  const hasRelPricing =
    options.relAdapter !== undefined || options.relParams !== undefined;
  const hasRefPricing =
    options.refAdapter !== undefined || options.refParams !== undefined;

  if (hasRelPricing) {
    return {
      operator: Operator.WithinRatio,
      operands: [
        ...base,
        uint(options.refDecimals ?? 0),
        uint(options.relDecimals ?? 0),
        toAdapter(options.refAdapter),
        raw(options.refParams ?? "0x"),
        toAdapter(options.relAdapter),
        raw(options.relParams ?? "0x"),
      ],
    };
  }

  if (hasRefPricing) {
    return {
      operator: Operator.WithinRatio,
      operands: [
        ...base,
        uint(options.refDecimals ?? 0),
        uint(options.relDecimals ?? 0),
        toAdapter(options.refAdapter),
        raw(options.refParams ?? "0x"),
      ],
    };
  }

  if (options.refDecimals !== undefined || options.relDecimals !== undefined) {
    return {
      operator: Operator.WithinRatio,
      operands: [
        ...base,
        uint(options.refDecimals ?? 0),
        uint(options.relDecimals ?? 0),
      ],
    };
  }

  return { operator: Operator.WithinRatio, operands: base };
};

export type WithinAllowanceOptions = {
  balanceDecimals?: OperandInput;
  inputDecimals?: OperandInput;
  adapter?: OperandInput;
  params?: OperandInput;
};

/**
 * Checks that `amount` fits within the allowance at `allowanceKey` and
 * consumes it, with optional decimal scaling (4 operands) and an `IPricing`
 * adapter (6 operands).
 */
export const withinAllowance = (
  allowanceKey: OperandInput,
  amount: OperandInput,
  options: WithinAllowanceOptions = {},
): Rule => {
  const base: Operand[] = [raw(allowanceKey), uint(amount)];

  const hasPricing =
    options.adapter !== undefined || options.params !== undefined;

  if (hasPricing) {
    return {
      operator: Operator.WithinAllowance,
      operands: [
        ...base,
        uint(options.inputDecimals ?? 0),
        uint(options.balanceDecimals ?? 0),
        toAdapter(options.adapter),
        raw(options.params ?? "0x"),
      ],
    };
  }

  if (
    options.balanceDecimals !== undefined ||
    options.inputDecimals !== undefined
  ) {
    return {
      operator: Operator.WithinAllowance,
      operands: [
        ...base,
        uint(options.inputDecimals ?? 0),
        uint(options.balanceDecimals ?? 0),
      ],
    };
  }

  return { operator: Operator.WithinAllowance, operands: base };
};

// `from` and `to` are `Raw` by default; a target is always read as `Uint`
const toCallTarget = (v: OperandInput): Operand =>
  isOperand(v) && v.interpretation !== Interpretation.Raw ? v : uint(v);

const toCallArg = (v: OperandInput): Operand => {
  if (isOperand(v)) return v;
  if (isCapture(v)) return toCaptureOperand(v);
  if (typeof v === "string") {
    return {
      source: Source.Literal,
      interpretation: Interpretation.Raw,
      literal: v,
    };
  }
  const n = BigInt(v);
  return n < 0n ? int(n) : uint(n);
};

/**
 * Staticcalls `target` and runs `child` with the returned 32-byte words in
 * scope via `ret(index)`.
 *
 * - 2 operands: `staticcall(target, callData, child)` sends `callData` as-is.
 * - 3+ operands: `staticcall(target, selector, args, child)` ABI-encodes
 *   `args` (`Uint`/`Int` as static words, `Raw` as dynamic `bytes`).
 */
export function staticcall(
  target: OperandInput,
  callData: OperandInput,
  child: Rule,
): Rule;
export function staticcall(
  target: OperandInput,
  selector: OperandInput,
  args: OperandInput[],
  child: Rule,
): Rule;
export function staticcall(
  target: OperandInput,
  callDataOrSelector: OperandInput,
  argsOrChild: OperandInput[] | Rule,
  maybeChild?: Rule,
): Rule {
  if (Array.isArray(argsOrChild)) {
    return {
      operator: Operator.Call,
      operands: [
        toCallTarget(target),
        raw(callDataOrSelector),
        ...argsOrChild.map(toCallArg),
      ],
      children: [maybeChild!],
    };
  }
  return {
    operator: Operator.Call,
    operands: [toCallTarget(target), raw(callDataOrSelector)],
    children: [argsOrChild],
  };
}
