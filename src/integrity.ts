// SPDX-License-Identifier: LGPL-3.0-only
import {
  Encoding,
  Interpretation,
  InvalidConditionError,
  Operator,
  Source,
  type Condition,
  type Operand,
  type Rule,
  type Shape,
} from "./types.ts";

const UINT16_MAX = 0xffff;
const UINT8_MAX = 0xff;
const MAX_ARRAYS = 256;

/**
 * Throws unless every field fits its ABI type, which ABI encoding enforces
 * for `Evaluator.pack`.
 */
export function checkRanges({ shapes, rule }: Condition) {
  shapes.forEach((shape, index) => {
    const uint = (name: string, value: number, max: number) =>
      checkUint("shape", index, name, value, max);
    uint("parent", shape.parent, UINT16_MAX);
    uint("encoding", shape.encoding, Encoding.Array);
    uint("leadingBytes", shape.leadingBytes, UINT16_MAX);
  });

  rule.forEach((node, index) => {
    const uint = (name: string, value: number, max: number) =>
      checkUint("rule", index, name, value, max);
    uint("parent", node.parent, UINT16_MAX);
    uint("operator", node.operator, Operator.WithinAllowance);
    node.operands.forEach((operand, j) => {
      uint(`operand ${j} source`, operand.source, Source.Value);
      uint(`operand ${j} interpretation`, operand.i, Interpretation.Int);
      uint(`operand ${j} index`, operand.index, UINT16_MAX);
      if (
        typeof operand.literal !== "string" ||
        operand.literal.length % 2 !== 0 ||
        !/^0x[0-9a-fA-F]*$/.test(operand.literal)
      ) {
        throw new InvalidConditionError(
          "input",
          `rule ${index}: operand ${j} literal is not a hex byte string`,
        );
      }
    });
  });
}

function checkUint(
  tree: "shape" | "rule",
  index: number,
  name: string,
  value: number,
  max: number,
) {
  if (!Number.isInteger(value) || value < 0 || value > max) {
    throw new InvalidConditionError(
      "input",
      `${tree} ${index}: ${name} is not an integer from 0 to ${max}: ${value}`,
    );
  }
}

/** `Integrity.enforce`: throws where the contract reverts. */
export function checkIntegrity({ shapes, rule }: Condition) {
  checkRule(rule, checkShapes(shapes));
}

/** What the rule check needs to know about a shape. */
type ShapeInfo = {
  encoding: Encoding;
  /** Indices of its enclosing `Array`s. */
  arrays: readonly number[];
};

function checkShapes(nodes: readonly Shape[]): ShapeInfo[] {
  if (nodes.length === 0 || nodes.length > UINT16_MAX) {
    throw new InvalidConditionError(
      "shape",
      `a condition has 1 to ${UINT16_MAX} shapes, not ${nodes.length}`,
    );
  }
  const children = countChildren("shape", nodes);

  const infos: ShapeInfo[] = [];
  let arrayCount = 0;
  nodes.forEach(({ encoding, parent }, index) => {
    const check = (ok: boolean, message: string) => {
      if (!ok) throw new InvalidConditionError("shape", message, index);
    };
    const n = children[index];
    check(encoding !== Encoding.Word || n === 0, "a Word has no children");
    check(encoding !== Encoding.Tuple || n > 0, "a Tuple has children");
    check(encoding !== Encoding.Array || n === 1, "an Array has one child");

    if (index === 0) {
      check(encoding === Encoding.Buffer, "the root is a Buffer");
    } else if (nodes[parent].encoding === Encoding.Buffer) {
      if (children[parent] === 1) {
        check(
          encoding === Encoding.Tuple || encoding === Encoding.Word,
          "the only child of a Buffer is a Tuple or a Word",
        );
      } else {
        check(
          encoding === Encoding.Buffer && n <= 1,
          "the branches of a variant Buffer are Buffers with at most one child",
        );
      }
    }

    if (encoding === Encoding.Array) {
      arrayCount++;
      check(arrayCount <= MAX_ARRAYS, `more than ${MAX_ARRAYS} Arrays`);
    }

    let arrays: readonly number[] = [];
    if (index > 0) {
      const above = infos[parent];
      arrays =
        above.encoding === Encoding.Array
          ? [...above.arrays, parent]
          : above.arrays;
    }
    infos.push({ encoding, arrays });
  });
  return infos;
}

/** What a rule node receives from its parent. */
type Scope = {
  /** `Array`s iterated by `Some` / `Every`. */
  iterated: ReadonlySet<number>;
  /** `Array`s narrowed by `Slice`. */
  sliced: ReadonlySet<number>;
  /** Inside the child of a `Call`. */
  returnData: boolean;
};

function checkRule(nodes: readonly Rule[], shapes: readonly ShapeInfo[]) {
  if (nodes.length === 0 || nodes.length > UINT16_MAX) {
    throw new InvalidConditionError(
      "rule",
      `a condition has 1 to ${UINT16_MAX} rules, not ${nodes.length}`,
    );
  }
  const children = countChildren("rule", nodes);

  // The scope each node hands to its children
  const scopes: Scope[] = [];
  const root: Scope = {
    iterated: new Set(),
    sliced: new Set(),
    returnData: false,
  };
  let operandCount = 0;
  let literalOffset = 0;
  nodes.forEach((node, index) => {
    scopes.push(
      checkNode(
        node,
        index,
        children[index],
        shapes,
        index === 0 ? root : scopes[node.parent],
      ),
    );
    operandCount += node.operands.length;
    for (const operand of node.operands) {
      if (operand.source !== Source.Literal) continue;
      if (literalOffset > UINT16_MAX) {
        throw new InvalidConditionError(
          "rule",
          `the literals before this one exceed ${UINT16_MAX} bytes`,
          index,
        );
      }
      literalOffset += 2 + byteLength(operand);
    }
  });
  if (operandCount > UINT16_MAX) {
    throw new InvalidConditionError(
      "rule",
      `a condition has at most ${UINT16_MAX} operands, not ${operandCount}`,
    );
  }
}

/** Checks one node and returns the scope it hands to its children. */
function checkNode(
  { operator, operands: ops }: Rule,
  index: number,
  children: number,
  shapes: readonly ShapeInfo[],
  scope: Scope,
): Scope {
  const n = ops.length;
  const check = (ok: boolean, message: string) => {
    if (!ok) {
      throw new InvalidConditionError(
        "rule",
        `${Operator[operator]}: ${message}`,
        index,
      );
    }
  };
  const is = (op: Operand, kind: string) => isKind(op, kind, shapes, scope);
  const matches = (pattern: string) => matchOperands(ops, pattern, is);

  check(n <= UINT8_MAX, `more than ${UINT8_MAX} operands`);
  ops.forEach((op, j) => {
    const problem = scopeProblem(op, shapes, scope);
    check(problem === undefined, `operand ${j} ${problem}`);
  });

  switch (operator) {
    case Operator.And:
    case Operator.Or:
      check(n === 0, "takes no operands");
      check(children > 0, "needs children");
      return scope;

    case Operator.Some:
    case Operator.Every:
      // [array, ...]
      check(children === 1, "needs one child");
      check(n > 0, "needs an Array operand");
      for (const op of ops) {
        check(
          is(op, "c") && shapes[op.index].encoding === Encoding.Array,
          "takes Calldata (Raw) operands on Arrays not iterated yet",
        );
      }
      return {
        ...scope,
        iterated: new Set([...scope.iterated, ...ops.map((op) => op.index)]),
      };

    case Operator.Slice: {
      // [target, start | end]
      check(children === 1, "needs one child");
      check(
        matches("cn|n") && shapes[ops[0].index].encoding !== Encoding.Tuple,
        "takes a Calldata (Raw) target that is no Tuple, a start and an optional end (Uint or Int)",
      );
      const target = ops[0].index;
      return shapes[target].encoding === Encoding.Array
        ? { ...scope, sliced: new Set([...scope.sliced, target]) }
        : scope;
    }

    case Operator.Call:
      // [target, callData] or [target, selector, arg, ...]
      check(children === 1, "needs one child");
      check(
        n >= 2 &&
          is(ops[0], "u") &&
          is(ops[1], "b") &&
          ops.slice(2).every((op) => is(op, "v")),
        "takes a target (Uint), calldata or a selector (Raw), and arguments",
      );
      return { ...scope, returnData: true };

    case Operator.Equal:
    case Operator.GreaterThan:
    case Operator.LessThan:
      // [left, right]
      check(children === 0, "takes no children");
      check(
        matches("vv") && ops[0].i === ops[1].i,
        "takes two operands with the same interpretation",
      );
      check(
        operator === Operator.Equal || ops[0].i !== Interpretation.Raw,
        "compares Uint or Int operands",
      );
      return scope;

    case Operator.Bitmask:
      // [value, mask, expected]
      check(children === 0, "takes no children");
      check(
        matches("bbb"),
        "takes a value, a mask and an expected value (Raw)",
      );
      return scope;

    case Operator.WithinRatio:
      // [ref, rel, minRatio, maxRatio | refDecimals, relDecimals |
      //  refAdapter, refParams | relAdapter, relParams]
      check(children === 0, "takes no children");
      check(
        matches("uuuu|uu|ub|ub"),
        "takes 4, 6, 8 or 10 operands: Uint, and Raw adapter parameters",
      );
      check(
        !isZeroLiteral(ops[2]) || !isZeroLiteral(ops[3]),
        "needs a minimum or a maximum ratio",
      );
      return scope;

    case Operator.WithinAllowance:
      // [allowanceKey, amount | inputDecimals, balanceDecimals |
      //  adapter, params]
      check(children === 0, "takes no children");
      check(
        matches("wu|uu|ub") && ops[0].i === Interpretation.Raw,
        "takes 2, 4 or 6 operands: a Raw key, Uint, and Raw adapter parameters",
      );
      return scope;
  }
}

/**
 * Operand kinds:
 *
 *   b  byte operand: `Raw`, and not a sliced `Array`
 *   w  word operand: not a `Tuple` or an `Array`
 *   u  word operand with `Uint`
 *   n  word operand with `Uint` or `Int`
 *   v  byte operand, or word operand with `Uint` or `Int`
 *   c  `Calldata` (`Raw`), and not an `Array` being iterated
 */
function isKind(
  op: Operand,
  kind: string,
  shapes: readonly ShapeInfo[],
  scope: Scope,
): boolean {
  const raw = op.i === Interpretation.Raw;
  const isCalldata = op.source === Source.Calldata;
  const encoding = isCalldata ? shapes[op.index].encoding : Encoding.Word;
  const isArray = encoding === Encoding.Array;

  const isBytes = raw && !(isArray && scope.sliced.has(op.index));
  const isWord = encoding === Encoding.Word || encoding === Encoding.Buffer;

  switch (kind) {
    case "b":
      return isBytes;
    case "w":
      return isWord;
    case "u":
      return isWord && op.i === Interpretation.Uint;
    case "n":
      return isWord && !raw;
    case "v":
      return raw ? isBytes : isWord;
    case "c":
      return isCalldata && raw && !(isArray && scope.iterated.has(op.index));
    default:
      return false;
  }
}

/**
 * Whether `ops` match `pattern`: one kind letter per operand, with `|`
 * marking where the operands may end.
 */
function matchOperands(
  ops: readonly Operand[],
  pattern: string,
  is: (op: Operand, kind: string) => boolean,
): boolean {
  let i = 0;
  for (const kind of pattern) {
    if (kind === "|") {
      if (i === ops.length) return true;
    } else if (i === ops.length || !is(ops[i++], kind)) {
      return false;
    }
  }
  return i === ops.length;
}

/** Why `op` can not be read in `scope`, if it can not. */
function scopeProblem(
  op: Operand,
  shapes: readonly ShapeInfo[],
  scope: Scope,
): string | undefined {
  switch (op.source) {
    case Source.Calldata:
    case Source.Length: {
      if (op.index >= shapes.length) return `reads no shape: ${op.index}`;
      const { encoding, arrays } = shapes[op.index];
      if (
        op.source === Source.Length &&
        encoding !== Encoding.Array &&
        encoding !== Encoding.Buffer
      ) {
        return "reads the length of a shape that is no Array or Buffer";
      }
      return arrays.every((array) => scope.iterated.has(array))
        ? undefined
        : "reads inside an Array that is not iterated";
    }
    case Source.Literal:
      return byteLength(op) <= UINT16_MAX
        ? undefined
        : `is a literal of more than ${UINT16_MAX} bytes`;
    case Source.ReturnData:
      return scope.returnData ? undefined : "reads return data outside a Call";
    default:
      return undefined;
  }
}

/**
 * The number of children per node. Throws unless the nodes are in
 * breadth-first order: every parent precedes its children, and parents do
 * not decrease.
 */
function countChildren(
  tree: "shape" | "rule",
  nodes: readonly { parent: number }[],
): number[] {
  const children = nodes.map(() => 0);
  for (let i = 1; i < nodes.length; i++) {
    const { parent } = nodes[i];
    if (parent >= i || (i > 1 && parent < nodes[i - 1].parent)) {
      throw new InvalidConditionError(tree, "not in breadth-first order", i);
    }
    children[parent]++;
  }
  return children;
}

const isZeroLiteral = (op: Operand) =>
  op.source === Source.Literal && /^0x0*$/.test(op.literal);

const byteLength = (op: Operand) => (op.literal.length - 2) / 2;
