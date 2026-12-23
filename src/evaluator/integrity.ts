import { hexToBytes, maxInt256, maxUint160, size } from "viem";

import {
  Encoding,
  Interpretation,
  Operator,
  Source,
  type Capture,
  type Condition,
  type Operand,
  type Rule,
  type Shape,
} from "./types.js";

/** Validate the shape tree first, then the rule tree. See specs/integrity.md. */
export default function checkIntegrity({ shape, rule }: Condition): void {
  const captures = checkShapes(shape);
  checkPacking(rule);
  walk(rule, { captures, calls: 0 });
}

// S-01–07. Parents and BFS ordering are implicit in the nested input.
function checkShapes(root: Shape) {
  requireShape(root?.encoding === Encoding.Buffer, "Expected a Buffer root");
  const captures = new Map<Capture, ShapeInfo>();
  const queue = [new ShapeInfo(root)];
  for (const info of queue) {
    const { as, children = [] } = info.shape;
    requireShape(
      queue.length + children.length <= MAX_UINT16,
      "Too many shapes",
    );
    if (as) {
      requireShape(!captures.has(as), "Capture bound to multiple shapes");
      captures.set(as, info);
    }
    for (const child of children) {
      const entry = new ShapeInfo(child, info);
      info.children.push(entry);
      queue.push(entry);
    }
  }

  // Children's layouts must be known before computing their parent's.
  for (let i = queue.length - 1; i >= 0; --i) {
    queue[i].lengths = layout(queue[i]);
  }
  return captures;
}

// R-01–07, O-01–03. Literal offsets follow breadth-first serialization order.
function checkPacking(root: Rule) {
  requireRule(!!root, "Missing root rule");
  const queue = [root];
  let operandCount = 0;
  let literalOffset = 0;
  for (const { operator, operands = [], children = [] } of queue) {
    requireRule(queue.length + children.length <= MAX_UINT16, "Too many rules");
    for (const child of children) queue.push(child);
    operandCount += operands.length;
    requireRule(
      operands.length <= 255 && operandCount <= MAX_UINT16,
      "Too many operands",
    );
    requireRule(
      signature(operator, children.length, operands.length),
      `Invalid signature for ${Operator[operator]}`,
    );

    for (const operand of operands) {
      if (operand.source === Source.ReturnData) {
        requireRule(isUint16(operand.index), "Invalid ReturnData index");
      } else if ("index" in operand) {
        requireRule(operand.index === 0, "Unexpected operand index");
      }

      if (operand.source === Source.Literal) {
        const { literal } = operand;
        requireRule(
          /^0x[0-9a-fA-F]*$/.test(literal) && literal.length % 2 === 0,
          "Invalid literal bytes",
        );
        const length = size(literal);
        requireRule(
          length <= MAX_UINT16 && literalOffset <= MAX_UINT16,
          "Literal length or offset exceeds 16 bits",
        );
        literalOffset += 2 + length;
      } else if ("literal" in operand) {
        requireRule(operand.literal === "0x", "Unexpected literal");
      }
    }
  }
}

// C-04, C-06–09. Enter only after checking every operand, and exit before siblings.
// An explicit stack also handles trees deeper than the JS call stack.
function walk(root: Rule, scope: Scope) {
  const stack = [{ rule: root, entering: true }];
  while (stack.length) {
    const { rule, entering } = stack.pop()!;
    if (entering) checkRule(rule, scope);
    if (!rule.children?.length) continue;

    const { operator, operands = [] } = rule;
    if (operator === Operator.Call) {
      scope.calls += entering ? 1 : -1;
    } else if (operator === Operator.Slice) {
      target(operands[0], scope).slices += entering ? 1 : -1;
    } else if (operator === Operator.Some || operator === Operator.Every) {
      for (const operand of operands) {
        const array = target(operand, scope);
        if (entering) {
          requireRule(!array.iterating, "Array already being iterated");
        }
        array.iterating = entering;
      }
    }
    if (entering) {
      stack.push({ rule, entering: false });
      for (const child of rule.children) {
        stack.push({ rule: child, entering: true });
      }
    }
  }
}

function layout({ shape, children }: ShapeInfo): Lengths {
  const { encoding, leadingBytes = 0 } = shape;
  if (encoding === Encoding.Buffer && children.length === 1) {
    const child = children[0];
    requireShape(
      child.shape.encoding === Encoding.Word ||
        child.shape.encoding === Encoding.Tuple,
      "A Buffer payload must be a Word or Tuple",
    );
    requireShape(isUint16(leadingBytes), "Invalid leadingBytes");
    return {
      min: leadingBytes + child.lengths.min,
      max: leadingBytes + child.lengths.max,
    };
  }

  requireShape(
    leadingBytes === 0,
    "Only a single-child Buffer can have leading bytes",
  );
  switch (encoding) {
    case Encoding.Word:
      requireShape(children.length === 0, "Word cannot have children");
      return word;
    case Encoding.Array:
      requireShape(children.length === 1, "Array requires one element shape");
      return { min: 32, max: Infinity };
    case Encoding.Buffer:
      requireShape(
        children.every((child) => child.shape.encoding === Encoding.Buffer),
        "Expected Buffer variants",
      );
      return anyBytes;
    case Encoding.Tuple: {
      requireShape(children.length > 0, "Empty Tuple");
      let head = 0;
      let dynamic = false;
      for (const child of children) {
        // Even a Buffer with a fixed payload is dynamic in its parent's ABI.
        if (
          child.shape.encoding === Encoding.Buffer ||
          child.lengths.min !== child.lengths.max
        ) {
          head += 32;
          dynamic = true;
        } else {
          head += child.lengths.min;
        }
      }
      return dynamic ? { min: head + 32, max: Infinity } : fixed(head);
    }
    default:
      throw new Error("IllFormedShape: Unknown encoding");
  }
}

function signature(op: Operator, children: number, operands: number): boolean {
  switch (op) {
    case Operator.Equal:
    case Operator.NotEqual:
    case Operator.GreaterThan:
    case Operator.LessThan:
      return children === 0 && operands === 2;
    case Operator.Bitmask:
      return children === 0 && operands === 3;
    case Operator.And:
    case Operator.Or:
      return children > 0 && operands === 0;
    case Operator.Some:
    case Operator.Every:
      return children === 1 && operands > 0;
    case Operator.Slice:
      return children === 1 && (operands === 2 || operands === 3);
    case Operator.Call:
      return children === 1 && operands >= 2;
    case Operator.WithinAllowance:
      return children === 0 && [2, 4, 6].includes(operands);
    case Operator.WithinRatio:
      return children === 0 && [4, 6, 8, 10].includes(operands);
    default:
      return false;
  }
}

function checkRule({ operator, operands = [] }: Rule, scope: Scope) {
  const lengths = operands.map((operand, j) => {
    const reader = slotReader(
      operator,
      j,
      operands.length,
      operand.interpretation,
    );
    return checkOperand(operand, reader, scope);
  });

  if (operator <= Operator.LessThan) {
    requireRule(
      operands[0].interpretation === operands[1].interpretation,
      "Comparison interpretations differ",
    );
    // Uint and Int are widened to a word, so their lengths may differ.
    if (operands[0].interpretation === Interpretation.Raw) {
      checkCommonLength(lengths, 0);
    }
  } else if (operator === Operator.Bitmask) {
    checkBitmask(operands, lengths);
  } else if (operator === Operator.Slice) {
    checkSlice(operands, lengths[0]);
  } else if (operator === Operator.WithinRatio) {
    checkRatio(operands);
    checkDecimals(operands[4], operands[5]);
  } else if (operator === Operator.WithinAllowance) {
    checkDecimals(operands[2], operands[3]);
  }
}

function target(operand: Operand, scope: Scope) {
  requireRule(
    operand.source === Source.Calldata || operand.source === Source.Length,
    "Expected a shape reference",
  );
  const info = scope.captures.get(operand.capture);
  requireRule(!!info, "Unbound capture");
  return info;
}

// T-OP. Resolve wordOrBytes slots before checking source and width.
function slotReader(
  op: Operator,
  j: number,
  count: number,
  interpretation: Interpretation,
): Reader {
  const raw = interpretation === Interpretation.Raw;
  switch (op) {
    case Operator.Equal:
    case Operator.NotEqual:
      return raw ? "bytes" : "word";
    case Operator.GreaterThan:
    case Operator.LessThan:
      requireRule(!raw, "Ordered comparisons require numeric operands");
      return "word";
    case Operator.Bitmask:
      return "bytes";
    case Operator.Some:
    case Operator.Every:
      return "array";
    case Operator.Slice:
      return j === 0 ? "slice" : "int";
    case Operator.Call:
      if (j === 0) return "address";
      if (j === 1) return count === 2 ? "bytes" : "selector";
      return raw ? "bytes" : "word";
    case Operator.WithinAllowance:
      if (j === 0) return "word";
      if (j < 4) return "uint";
      return j === 4 ? "address" : "bytes";
    case Operator.WithinRatio:
      if (j < 6) return "uint";
      return j % 2 === 0 ? "address" : "bytes";
    default:
      throw new Error("IllFormedRule: Unexpected operand");
  }
}

// O-04–06, C-01–07
function checkOperand(operand: Operand, reader: Reader, scope: Scope): Lengths {
  const { source, interpretation } = operand;
  requireRule(
    Number.isInteger(source) &&
      source >= Source.Calldata &&
      source <= Source.Value,
    "Unknown source",
  );
  requireRule(
    Number.isInteger(interpretation) &&
      interpretation >= Interpretation.Raw &&
      interpretation <= Interpretation.Int,
    "Unknown interpretation",
  );

  const location = reader === "array" || reader === "slice";
  if (location || reader === "bytes" || reader === "selector") {
    requireRule(
      interpretation === Interpretation.Raw,
      `Expected Raw for ${reader}`,
    );
  }
  if (location) {
    requireRule(source === Source.Calldata, "Expected a Calldata target");
  }
  if (reader === "selector") {
    requireRule(
      source === Source.Calldata || source === Source.Literal,
      "Invalid selector source",
    );
  }

  if (source === Source.Literal) {
    checkLiteral(operand, reader);
    return fixed(size(operand.literal));
  }
  if (source === Source.ReturnData) {
    requireRule(scope.calls > 0, "ReturnData outside Call");
  }
  if (source !== Source.Calldata && source !== Source.Length) return word;

  const info = target(operand, scope);
  // Iterating the nearest array already requires its own ancestors in scope.
  requireRule(
    !info.enclosingArray || info.enclosingArray.iterating,
    "Array element outside iteration",
  );
  const { encoding } = info.shape;
  if (source === Source.Length) {
    requireRule(
      encoding === Encoding.Array || encoding === Encoding.Buffer,
      "Length requires Array or Buffer",
    );
    return word;
  }

  const lengths = info.possibleLengths();
  if (reader === "array") {
    requireRule(encoding === Encoding.Array, "Iteration requires an Array");
  } else if (reader === "slice") {
    requireRule(encoding !== Encoding.Tuple, "Cannot slice a Tuple");
  } else if (reader === "bytes") {
    requireRule(
      encoding !== Encoding.Array || !info.slices,
      "Cannot read sliced Array as bytes",
    );
  } else {
    requireRule(
      encoding === Encoding.Word || encoding === Encoding.Buffer,
      "Expected Word or Buffer",
    );
    // All scalar layouts admitting any 1..32-byte value also admit 32.
    requireRule(
      contains(lengths, reader === "selector" ? 4 : 32),
      "Incompatible calldata length",
    );
  }
  return lengths;
}

// C-11–15. Non-literal bounds are left for the evaluator.
function checkCommonLength(lengths: Lengths[], min: number) {
  // All positive minima are fixed or advance by 32. A residue mismatch
  // at the largest minimum cannot be resolved by trying a larger size.
  const length = Math.max(min, ...lengths.map((l) => l.min));
  requireRule(
    lengths.every((l) => contains(l, length)),
    "Operands have no common length",
  );
}

function checkBitmask([, mask, expected]: Operand[], lengths: Lengths[]) {
  checkCommonLength(lengths, 1);
  if (mask.source === Source.Literal && expected.source === Source.Literal) {
    const bits = hexToBytes(mask.literal);
    requireRule(
      hexToBytes(expected.literal).every(
        (byte, i) => (byte & bits[i]) === byte,
      ),
      "Expected bits outside mask",
    );
  }
}

function checkSlice(operands: Operand[], { min, max }: Lengths) {
  function bound(operand?: Operand) {
    const n = numeric(operand);
    if (n === undefined || min !== max) return n;
    const length = BigInt(min);
    requireRule(-length <= n && n <= length, "Slice bound out of range");
    return n < 0n ? n + length : n;
  }

  const start = bound(operands[1]);
  const end = bound(operands[2]);
  if (start === undefined || end === undefined) return;
  // Mixed signs require a known length to compare the normalized offsets.
  if (start < 0n === end < 0n) {
    requireRule(start <= end, "Inverted Slice bounds");
  }
}

function checkRatio([reference, , minRatio, maxRatio]: Operand[]) {
  requireRule(numeric(reference) !== 0n, "Zero reference amount");
  const min = numeric(minRatio);
  const max = numeric(maxRatio);
  if (min === undefined || max === undefined) return;
  // Zero disables that side of the ratio check, but not both.
  requireRule(min !== 0n || max !== 0n, "No ratio bound set");
  requireRule(max === 0n || min <= max, "Inverted ratio bounds");
}

function checkDecimals(left?: Operand, right?: Operand) {
  const a = numeric(left);
  const b = numeric(right);
  if (a !== undefined && b !== undefined) {
    requireRule(
      (a > b ? a - b : b - a) <= 77n,
      "Decimal difference exceeds 77",
    );
  }
}

function checkLiteral(
  operand: Extract<Operand, { source: Source.Literal }>,
  reader: Reader,
) {
  const length = size(operand.literal);
  if (reader === "bytes") return;
  if (reader === "selector") {
    requireRule(length === 4, "Expected a four-byte selector");
    return;
  }
  const raw = operand.interpretation === Interpretation.Raw;
  requireRule(
    raw ? length === 32 : length > 0 && length <= 32,
    "Invalid word length",
  );
  if (reader === "word") return;

  const value = numeric(operand)!;
  if (reader === "uint") {
    requireRule(value >= 0n, "Negative unsigned literal");
  } else if (reader === "int") {
    requireRule(value <= maxInt256, "Literal exceeds int256");
  } else {
    requireRule(value >= 0n && value <= maxUint160, "Invalid address literal");
  }
}

function requireShape(valid: boolean, reason: string): asserts valid {
  if (!valid) throw new Error(`IllFormedShape: ${reason}`);
}

function requireRule(valid: boolean, reason: string): asserts valid {
  if (!valid) throw new Error(`IllFormedRule: ${reason}`);
}

const MAX_UINT16 = 65535;

function isUint16(n: number) {
  return Number.isInteger(n) && n >= 0 && n <= MAX_UINT16;
}

function numeric(operand?: Operand) {
  if (operand?.source !== Source.Literal) return undefined;
  const n = BigInt(operand.literal);
  return operand.interpretation === Interpretation.Int
    ? BigInt.asIntN(8 * size(operand.literal), n)
    : n;
}

// Possible byte lengths are fixed, unrestricted within [0, max], or min + 32*n.
type Lengths = { min: number; max: number };
const fixed = (n: number): Lengths => ({ min: n, max: n });
const anyBytes: Lengths = { min: 0, max: Infinity };
const word = fixed(32);

function contains({ min, max }: Lengths, n: number) {
  return min <= n && n <= max && (min === 0 || (n - min) % 32 === 0);
}

// Keep scope state per occurrence, even if a subtree is reused.
class ShapeInfo {
  readonly shape: Shape;
  readonly enclosingArray?: ShapeInfo;
  readonly children: ShapeInfo[] = [];
  lengths: Lengths = anyBytes;
  iterating = false;
  slices = 0;

  constructor(shape: Shape, parent?: ShapeInfo) {
    this.shape = shape;
    this.enclosingArray =
      parent?.shape.encoding === Encoding.Array
        ? parent
        : parent?.enclosingArray;
  }

  possibleLengths(): Lengths {
    if (this.slices > 0) {
      if (this.shape.encoding === Encoding.Word) return { min: 0, max: 32 };
      if (this.shape.encoding === Encoding.Buffer) return anyBytes;
    }
    return this.lengths;
  }
}

type Scope = { captures: Map<Capture, ShapeInfo>; calls: number };

type Reader =
  | "array"
  | "slice"
  | "bytes"
  | "selector"
  | "word"
  | "uint"
  | "int"
  | "address";
