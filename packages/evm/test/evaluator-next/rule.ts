/** Builders for the rule half of a condition. */
import { maxInt256, minInt256, numberToHex } from "viem";
import type { Address, Hex } from "viem";

import type { Capture } from "./shape.ts";

// Mirrors `contracts/evaluator-next/EvaluatorTypes.sol`
export enum Operator {
  // Leaves Pure
  Equal = 0,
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
  // Values
  Add,
  Sub,
  Mul,
  DivUp,
  Abs,
  Price,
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
  Local,
}

export enum Interpretation {
  Raw = 0,
  Uint,
  Int,
}

/** The value a value operator binds for its child. */
export type Local = { readonly __local: true };

export type Operand =
  | { source: Source.Calldata; i: Interpretation; capture: Capture }
  | { source: Source.Length; i: Interpretation; capture: Capture }
  | { source: Source.ReturnData; i: Interpretation; index: number }
  | { source: Source.Local; i: Interpretation; local: Local }
  | { source: Source.Literal; i: Interpretation; literal: Hex }
  | { source: Source.From; i: Interpretation }
  | { source: Source.To; i: Interpretation }
  | { source: Source.Value; i: Interpretation };

export const from: Operand = {
  source: Source.From,
  i: Interpretation.Raw,
};
export const to: Operand = {
  source: Source.To,
  i: Interpretation.Raw,
};
export const value: Operand = {
  source: Source.Value,
  i: Interpretation.Raw,
};
export const avatar: Operand = from;
export const etherValue: Operand = value;
export const ret = (index = 0): Operand => ({
  source: Source.ReturnData,
  i: Interpretation.Raw,
  index,
});
/**
 * The length of an `Array` (element count) or `Buffer` (byte length) capture,
 * as one unsigned word. Wrap with `int()` or `raw()` to read it otherwise.
 */
export const len = (capture: Capture): Operand => ({
  source: Source.Length,
  i: Interpretation.Uint,
  capture,
});

export type Rule = {
  operator: Operator;
  operands?: Operand[];
  children?: Rule[];
  /** Set on a value operator: the handle its child reads the result through. */
  binds?: Local;
};

const isCapture = (v: unknown): v is Capture =>
  typeof v === "object" && v !== null && "__capture" in v;

const isOperand = (v: unknown): v is Operand =>
  typeof v === "object" && v !== null && "source" in v;

export type OperandInput = Capture | Operand | Hex | bigint | number;

/** Interprets an operand as `Interpretation.Uint` (encoding numbers as one unsigned word). */
export const uint = (v: OperandInput): Operand => {
  if (isOperand(v)) return { ...v, i: Interpretation.Uint };
  if (isCapture(v)) {
    return { source: Source.Calldata, i: Interpretation.Uint, capture: v };
  }
  const literal =
    typeof v === "string" ? v : numberToHex(BigInt(v), { size: 32 });
  return { source: Source.Literal, i: Interpretation.Uint, literal };
};

/** Interprets an operand as `Interpretation.Int` (encoding numbers as one two's-complement word). */
export const int = (v: OperandInput): Operand => {
  if (isOperand(v)) return { ...v, i: Interpretation.Int };
  if (isCapture(v)) {
    return { source: Source.Calldata, i: Interpretation.Int, capture: v };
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
  return { source: Source.Literal, i: Interpretation.Int, literal };
};

const isNumeric = (v: OperandInput): v is bigint | number =>
  typeof v === "bigint" || typeof v === "number";

const explicitInterpretation = (
  v: OperandInput,
): Interpretation | undefined => {
  if (isOperand(v) && v.i !== Interpretation.Raw) return v.i;
  if (isNumeric(v) && BigInt(v) < 0n) return Interpretation.Int;
  return undefined;
};

const toEqualOperand = (v: OperandInput, peer?: Interpretation): Operand => {
  if (isOperand(v)) return v;
  if (isCapture(v)) {
    return { source: Source.Calldata, i: Interpretation.Raw, capture: v };
  }
  if (typeof v === "string") {
    return { source: Source.Literal, i: Interpretation.Raw, literal: v };
  }
  const n = BigInt(v);
  if (n < 0n || peer === Interpretation.Int) return int(n);
  return uint(n);
};

/** Defaults raw operands to `Interpretation.Uint` (or `Interpretation.Int` for signed numbers). */
const toOrderOperand = (v: OperandInput, peer?: Interpretation): Operand => {
  if (isOperand(v)) {
    return v.i === Interpretation.Raw ? { ...v, i: Interpretation.Uint } : v;
  }
  if (isCapture(v) || typeof v === "string") return uint(v);
  const n = BigInt(v);
  if (n < 0n || peer === Interpretation.Int) return int(n);
  return uint(n);
};

const toCaptureOperand = (c: Capture): Operand => ({
  source: Source.Calldata,
  i: Interpretation.Raw,
  capture: c,
});

const toSliceBound = (v: OperandInput): Operand => {
  if (isOperand(v)) {
    return v.i === Interpretation.Raw ? { ...v, i: Interpretation.Int } : v;
  }
  if (isCapture(v)) {
    return { source: Source.Calldata, i: Interpretation.Int, capture: v };
  }
  const literal =
    typeof v === "string"
      ? v
      : numberToHex(BigInt.asUintN(256, BigInt(v)), { size: 32 });
  return { source: Source.Literal, i: Interpretation.Int, literal };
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
export const eq = (left: OperandInput, right: OperandInput): Rule => {
  const a = toEqualOperand(left, explicitInterpretation(right));
  const b = toEqualOperand(right, explicitInterpretation(left));
  if (a.i !== b.i) {
    throw new Error(
      "eq requires matching Interpretation on both operands; wrap with uint() or int()",
    );
  }
  return { operator: Operator.Equal, operands: [a, b] };
};

const order = (
  operator: Operator.GreaterThan | Operator.LessThan,
  left: OperandInput,
  right: OperandInput,
): Rule => {
  const a = toOrderOperand(left, explicitInterpretation(right));
  const b = toOrderOperand(right, explicitInterpretation(left));
  if (a.i !== b.i) {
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
  if (isOperand(v)) return { ...v, i: Interpretation.Raw };
  if (isCapture(v)) return toCaptureOperand(v);
  const literal =
    typeof v === "string" ? v : numberToHex(BigInt(v), { size: 32 });
  return { source: Source.Literal, i: Interpretation.Raw, literal };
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

/*//////////////////////////////////////////////////////////////
                            VALUE OPERATORS
//////////////////////////////////////////////////////////////*/

/** Builds the child of a value operator from the value it binds. */
export type Body = (result: Operand) => Rule;

const bind = (
  operator: Operator,
  operands: Operand[],
  body: Body,
  i: Interpretation = Interpretation.Uint,
): Rule => {
  const local: Local = { __local: true };
  const result: Operand = { source: Source.Local, i, local };
  return { operator, operands, binds: local, children: [body(result)] };
};

/** Binds `a + b`. */
export const add = (a: OperandInput, b: OperandInput, body: Body): Rule =>
  bind(Operator.Add, [uint(a), uint(b)], body);

/**
 * Binds `a - b`, failing as `ValueOutOfRange` when the result does not fit.
 * Operands are unsigned unless wrapped with `int()` (or negative numbers).
 * The result is signed when both are, and unsigned otherwise.
 */
export const sub = (a: OperandInput, b: OperandInput, body: Body): Rule => {
  const operands = [toOrderOperand(a), toOrderOperand(b)];
  const signed = operands.every(({ i }) => i === Interpretation.Int);
  return bind(
    Operator.Sub,
    operands,
    body,
    signed ? Interpretation.Int : Interpretation.Uint,
  );
};

/** Binds `a × b`. */
export const mul = (a: OperandInput, b: OperandInput, body: Body): Rule =>
  bind(Operator.Mul, [uint(a), uint(b)], body);

/** Binds `⌈a / b⌉`. */
export const divUp = (a: OperandInput, b: OperandInput, body: Body): Rule =>
  bind(Operator.DivUp, [uint(a), uint(b)], body);

/** Binds `|value|` of a signed integer. */
export const abs = (value: OperandInput, body: Body): Rule =>
  bind(Operator.Abs, [int(value)], body);

/** Binds the 18-decimal price `IPricing(adapter).getPrice(params)`. */
export const price = (
  adapter: Address,
  params: OperandInput,
  body: Body,
): Rule => bind(Operator.Price, [raw(adapter), raw(params)], body);

/*//////////////////////////////////////////////////////////////
                         RATIOS AND ALLOWANCES
//////////////////////////////////////////////////////////////*/

const ONE = 10n ** 18n;

/** `10 ** (to - from)`, or `1` when `from` already has as many decimals. */
const scaleUp = (from: number, to: number): bigint =>
  10n ** BigInt(Math.max(to - from, 0));

type Pricing = { adapter?: Address; params?: OperandInput };

/** Binds `amount × factor × price`, with no rule for a step that changes nothing. */
const convert = (
  amount: OperandInput,
  factor: bigint,
  { adapter, params = "0x" }: Pricing,
  body: (result: OperandInput) => Rule,
): Rule => {
  const priced = (scaled: OperandInput) =>
    adapter === undefined
      ? body(scaled)
      : price(adapter, params, (p) => mul(scaled, p, body));
  return factor === 1n ? priced(amount) : mul(amount, factor, priced);
};

export type WithinRatioOptions = {
  minBps?: OperandInput;
  maxBps?: OperandInput;
  refDecimals?: number;
  relDecimals?: number;
  refAdapter?: Address;
  refParams?: OperandInput;
  relAdapter?: Address;
  relParams?: OperandInput;
};

/**
 * Checks that `rel` is within `[minBps, maxBps]` basis points of `ref`.
 *
 * `WithinRatio` compares two amounts in the same unit. With decimals or
 * `IPricing` adapters, `Mul` and `Price` rules around it convert them first:
 * the side with fewer decimals is scaled up to the other, then each side is
 * multiplied by its 18-decimal price (`1e18` for a side with no adapter).
 */
export const withinRatio = (
  ref: OperandInput,
  rel: OperandInput,
  options: WithinRatioOptions,
): Rule => {
  const { refDecimals = 0, relDecimals = 0, refAdapter, relAdapter } = options;
  const priced = refAdapter !== undefined || relAdapter !== undefined;
  const unpriced = priced ? ONE : 1n;

  return convert(
    ref,
    scaleUp(refDecimals, relDecimals) * (refAdapter ? 1n : unpriced),
    { adapter: refAdapter, params: options.refParams },
    (reference) =>
      convert(
        rel,
        scaleUp(relDecimals, refDecimals) * (relAdapter ? 1n : unpriced),
        { adapter: relAdapter, params: options.relParams },
        (relative) => ({
          operator: Operator.WithinRatio,
          operands: [
            uint(reference),
            uint(relative),
            uint(options.minBps ?? 0),
            uint(options.maxBps ?? 0),
          ],
        }),
      ),
  );
};

export type WithinAllowanceOptions = {
  balanceDecimals?: number;
  inputDecimals?: number;
  adapter?: Address;
  params?: OperandInput;
};

/**
 * Checks that `amount` fits within the allowance at `allowanceKey` and
 * consumes it.
 *
 * `WithinAllowance` takes an amount in the unit of the balance. With decimals
 * or an `IPricing` adapter, `Mul`, `Price` and `DivUp` rules around it
 * convert the amount first, rounding up once at the end.
 */
export const withinAllowance = (
  allowanceKey: OperandInput,
  amount: OperandInput,
  options: WithinAllowanceOptions = {},
): Rule => {
  const { balanceDecimals = 0, inputDecimals = 0, adapter, params } = options;
  const divisor =
    scaleUp(balanceDecimals, inputDecimals) * (adapter ? ONE : 1n);

  const consume = (spent: OperandInput): Rule => ({
    operator: Operator.WithinAllowance,
    operands: [raw(allowanceKey), uint(spent)],
  });

  return convert(
    amount,
    scaleUp(inputDecimals, balanceDecimals),
    { adapter, params },
    (spent) =>
      divisor === 1n ? consume(spent) : divUp(spent, divisor, consume),
  );
};

const toCallTarget = (v: OperandInput): Operand => {
  if (isOperand(v)) {
    return v.i === Interpretation.Raw ? { ...v, i: Interpretation.Uint } : v;
  }
  return uint(v);
};

const toCallArg = (v: OperandInput): Operand => {
  if (isOperand(v)) return v;
  if (isCapture(v)) return toCaptureOperand(v);
  if (typeof v === "string") {
    return { source: Source.Literal, i: Interpretation.Raw, literal: v };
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
  selector: Hex,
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
