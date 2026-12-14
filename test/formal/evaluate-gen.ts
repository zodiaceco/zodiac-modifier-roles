/**
 * Random conditions (shape + rule) for the differential test of the
 * evaluator model (`formal/Evaluate`, driver `evaluate-model`), and the
 * driver's query format.
 *
 * Rules are generated to satisfy `Integrity` (scope, operand kinds), with
 * literals often taken from what the calldata holds so that comparisons
 * pass as well as fail. `mutateRule` breaks one rule for the Integrity
 * comparison.
 */
import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import { join } from "node:path";
import { createInterface } from "node:readline";

import { numberToHex, size, type Hex } from "viem";

import {
  Interpretation as I,
  Operator as Op,
  Source as Src,
} from "../../src/index.ts";
import { Encoding, flatten, type Rng, type Sh } from "./abi.ts";

/*//////////////////////////////////////////////////////////////
                               DRIVER
//////////////////////////////////////////////////////////////*/

const binary = join(
  import.meta.dirname,
  "../../formal/.lake/build/bin/evaluate-model",
);

export const hasEvaluateModel = existsSync(binary);

export function startModel() {
  const child = spawn(binary, [], { stdio: ["pipe", "pipe", "inherit"] });
  const lines = createInterface({ input: child.stdout });
  const waiting: ((line: string) => void)[] = [];
  lines.on("line", (line) => waiting.shift()?.(line));
  child.stdin.on("error", () => {});
  return {
    query: (line: string) =>
      new Promise<string>((resolve) => {
        waiting.push(resolve);
        child.stdin.write(line + "\n");
      }),
    close: () => child.kill(),
  };
}

/*//////////////////////////////////////////////////////////////
                                TYPES
//////////////////////////////////////////////////////////////*/

export {
  Interpretation as I,
  Operator as Op,
  Source as Src,
} from "../../src/index.ts";

export type Operand = { source: Src; i: I; index: number; literal: Hex };
export type RuleNode = {
  operator: Op;
  operands: Operand[];
  children: RuleNode[];
};
export type FlatRule = { parent: number; operator: Op; operands: Operand[] };

export function flattenRule(root: RuleNode): FlatRule[] {
  const out: { node: RuleNode; parent: number }[] = [{ node: root, parent: 0 }];
  for (let i = 0; i < out.length; i++) {
    for (const c of out[i].node.children) out.push({ node: c, parent: i });
  }
  return out.map(({ node, parent }) => ({
    parent,
    operator: node.operator,
    operands: node.operands,
  }));
}

export type FlatShape = ReturnType<typeof flatten>[number];

/** The query parts for shapes and rules. */
export function showShapes(shapes: FlatShape[]): string {
  return [
    shapes.length,
    ...shapes.map((n) => `${n.encoding} ${n.parent} ${n.leadingBytes}`),
  ].join(" ");
}

export function showRules(rules: FlatRule[]): string {
  return [
    rules.length,
    ...rules.map((r) =>
      [
        r.parent,
        r.operator,
        r.operands.length,
        ...r.operands.map(
          (o) =>
            `${o.source}.${o.i}.${o.index}.${o.literal === "0x" ? "_" : o.literal.slice(2)}`,
        ),
      ].join(" "),
    ),
  ].join(" ");
}

/*//////////////////////////////////////////////////////////////
                             GENERATOR
//////////////////////////////////////////////////////////////*/

export type Addresses = {
  echo: Hex;
  reverting: Hex;
  wrong: Hex;
  prices: Hex[];
  noCode: Hex;
};

type Scope = {
  iterated: Set<number>;
  sliced: Set<number>;
  returnData: boolean;
  /** Element nodes of the Arrays the nearest `Some` / `Every` iterates. */
  focus?: number[];
};

const word = (n: bigint | number): Hex => numberToHex(BigInt(n), { size: 32 });
const lit = (i: I, literal: Hex): Operand => ({
  source: Src.Literal,
  i,
  index: 0,
  literal,
});

/** Two's complement of `x` in `n` bytes. */
function intBytes(x: bigint, n: number): Hex {
  const m = 1n << BigInt(8 * n);
  return numberToHex(((x % m) + m) % m, { size: n });
}

export function makeGenerator(
  r: Rng,
  shapes: FlatShape[],
  /** Byte strings shape `j` was seen to hold (whole calldata scans and elements). */
  seen: Hex[][],
  addrs: Addresses,
) {
  const n = shapes.length;
  const enclosing: number[][] = shapes.map(() => []);
  for (let j = 1; j < n; j++) {
    const p = shapes[j].parent;
    enclosing[j] = [
      ...(shapes[p].encoding === Encoding.Array ? [p] : []),
      ...enclosing[p],
    ];
  }
  const chance = (p: number) => r.next() < p;
  const inScope = (sc: Scope, j: number) =>
    enclosing[j].every((a) => sc.iterated.has(a));
  const shapesWhere = (sc: Scope, f: (j: number) => boolean) =>
    Array.from({ length: n }, (_, j) => j).filter(
      (j) => inScope(sc, j) && f(j),
    );
  const enc = (j: number) => shapes[j].encoding;
  const isWordShape = (j: number) =>
    enc(j) === Encoding.Word || enc(j) === Encoding.Buffer;
  /** In-scope candidates, preferring the elements being iterated. */
  const prefer = (sc: Scope, cands: number[]) => {
    const f = (sc.focus ?? []).filter((j) => cands.includes(j));
    return f.length > 0 && chance(0.75) ? f : cands;
  };
  const focusOf = (sc: Scope, arrays: number[]) =>
    Array.from({ length: n }, (_, j) => j).filter(
      (j) => enclosing[j].some((a) => arrays.includes(a)) && inScope(sc, j),
    );
  const seenOf = (j: number): Hex =>
    seen[j].length > 0 && chance(0.8)
      ? r.pick(seen[j])
      : r.bytes(r.pick([0, 4, 32]));

  /** Bytes a byte operand could read: calldata, or a literal. */
  function byteOperand(sc: Scope): { op: Operand; sample: Hex } {
    const cands = shapesWhere(
      sc,
      (j) => !(enc(j) === Encoding.Array && sc.sliced.has(j)),
    );
    const k = r.int(10);
    if ((k < 6 || (sc.focus?.length && k < 8)) && cands.length > 0) {
      const j = r.pick(prefer(sc, cands));
      return {
        op: { source: Src.Calldata, i: I.Raw, index: j, literal: "0x" },
        sample: seenOf(j),
      };
    }
    if (k === 6 && sc.returnData) {
      return {
        op: {
          source: Src.ReturnData,
          i: I.Raw,
          index: r.int(3),
          literal: "0x",
        },
        sample: r.bytes(32),
      };
    }
    if (k === 7) {
      const src = r.pick([Src.To, Src.Value, Src.From]);
      return {
        op: { source: src, i: I.Raw, index: 0, literal: "0x" },
        sample: word(0),
      };
    }
    const lens = shapesWhere(
      sc,
      (j) => enc(j) === Encoding.Array || enc(j) === Encoding.Buffer,
    );
    if (k === 8 && lens.length > 0) {
      return {
        op: {
          source: Src.Length,
          i: I.Raw,
          index: r.pick(lens),
          literal: "0x",
        },
        sample: word(r.int(4)),
      };
    }
    const b = r.bytes(r.pick([0, 1, 4, 20, 32, 32, 33, 64]));
    return { op: lit(I.Raw, b), sample: b };
  }

  /** A word operand with interpretation `i`. */
  function wordOperand(sc: Scope, i: I): { op: Operand; sample: Hex } {
    const cands = shapesWhere(sc, isWordShape);
    const k = r.int(10);
    if ((k < 5 || (sc.focus?.length && k < 8)) && cands.length > 0) {
      const j = r.pick(prefer(sc, cands));
      return {
        op: { source: Src.Calldata, i, index: j, literal: "0x" },
        sample: seenOf(j),
      };
    }
    if (k === 5 && sc.returnData) {
      return {
        op: { source: Src.ReturnData, i, index: r.int(3), literal: "0x" },
        sample: r.bytes(32),
      };
    }
    if (k === 6) {
      return {
        op: {
          source: r.pick([Src.To, Src.Value, Src.From]),
          i,
          index: 0,
          literal: "0x",
        },
        sample: word(0),
      };
    }
    const lens = shapesWhere(
      sc,
      (j) => enc(j) === Encoding.Array || enc(j) === Encoding.Buffer,
    );
    if (k === 7 && lens.length > 0) {
      return {
        op: { source: Src.Length, i, index: r.pick(lens), literal: "0x" },
        sample: word(r.int(4)),
      };
    }
    const b =
      i === I.Raw
        ? r.bytes(r.pick([32, 32, 31]))
        : r.bytes(r.pick([1, 2, 8, 20, 32, 32, 0, 33]));
    return { op: lit(i, b), sample: b };
  }

  /** A literal close to `sample`: equal, or nudged, as `i` reads it. */
  function near(sample: Hex, i: I): Hex {
    const len = size(sample);
    if (i === I.Raw) return chance(0.7) ? sample : r.bytes(len);
    const take = len === 0 || len > 32 ? 32 : len;
    const v = len === 0 ? 0n : BigInt(`0x${sample.slice(2, 2 + 2 * take)}`);
    const w = r.pick([v, v, v + 1n, v - 1n, 0n, (1n << BigInt(8 * take)) - 1n]);
    const m = 1n << BigInt(8 * take);
    const k = chance(0.3) ? r.pick([1, 4, 32]) : take;
    const mk = 1n << BigInt(8 * k);
    return numberToHex((((w % m) + m) % m) % mk, { size: k });
  }

  function compare(sc: Scope): RuleNode {
    const operator = r.pick([Op.Equal, Op.Equal, Op.GreaterThan, Op.LessThan]);
    const i =
      operator === Op.Equal
        ? r.pick([I.Raw, I.Raw, I.Uint, I.Int])
        : r.pick([I.Uint, I.Int]);
    const left = i === I.Raw ? byteOperand(sc) : wordOperand(sc, i);
    let right: Operand;
    if (chance(0.15)) right = left.op;
    else if (chance(0.7)) right = lit(i, near(left.sample, i));
    else right = (i === I.Raw ? byteOperand(sc) : wordOperand(sc, i)).op;
    const ops = chance(0.5) ? [left.op, right] : [right, left.op];
    return { operator, operands: ops, children: [] };
  }

  function bitmask(sc: Scope): RuleNode {
    const v = byteOperand(sc);
    const len = chance(0.85) ? size(v.sample) : r.pick([0, 1, 32]);
    const m = r.bytes(len);
    const e = chance(0.6)
      ? (`0x${Array.from({ length: len }, (_, k) => {
          const a = parseInt(v.sample.slice(2 + 2 * k, 4 + 2 * k) || "0", 16);
          const b = parseInt(m.slice(2 + 2 * k, 4 + 2 * k), 16);
          return (a & b).toString(16).padStart(2, "0");
        }).join("")}` as Hex)
      : r.bytes(len);
    return {
      operator: Op.Bitmask,
      operands: [v.op, lit(I.Raw, m), lit(I.Raw, e)],
      children: [],
    };
  }

  const uintLit = (x: bigint | number, k = 32) =>
    lit(I.Uint, numberToHex(BigInt(x) % (1n << BigInt(8 * k)), { size: k }));
  const addrLit = (a: Hex) => lit(I.Uint, a);

  /** `[aDecimals, bDecimals | aAdapter, aParams | ...]`. */
  function units(sc: Scope, max: number): Operand[] {
    const k = r.int(max + 1);
    const out: Operand[] = [];
    if (k >= 1) {
      const dec = () =>
        chance(0.75)
          ? uintLit(r.int(25), 1)
          : chance(0.5)
            ? wordOperand(sc, I.Uint).op
            : uintLit(r.pick([58, 77, 78, 90]));
      out.push(dec(), dec());
    }
    for (let p = 2; p <= k; p++) {
      const adapter = chance(0.8)
        ? addrLit(
            r.pick([
              "0x0000000000000000000000000000000000000000",
              ...addrs.prices,
              ...addrs.prices,
              addrs.reverting,
              addrs.wrong,
              addrs.noCode,
              addrs.echo,
            ] as Hex[]),
          )
        : wordOperand(sc, I.Uint).op;
      out.push(adapter, byteOperand(sc).op);
    }
    return out;
  }

  function withinAllowance(sc: Scope): RuleNode {
    const key = chance(0.85)
      ? lit(I.Raw, word(1 + r.int(3)))
      : wordOperand(sc, I.Raw).op;
    const amount = chance(0.6)
      ? uintLit(r.pick([0, 1, 5, 100, 1000, 10 ** 6]), r.pick([1, 4, 32]))
      : wordOperand(sc, I.Uint).op;
    return {
      operator: Op.WithinAllowance,
      operands: [key, amount, ...units(sc, 3)],
      children: [],
    };
  }

  function withinRatio(sc: Scope): RuleNode {
    const amt = () =>
      chance(0.6)
        ? uintLit(r.pick([0, 1, 3, 100, 1000, 10 ** 9]))
        : wordOperand(sc, I.Uint).op;
    const bound = () =>
      chance(0.8)
        ? uintLit(r.pick([0, 5000, 10000, 20000, 1]))
        : wordOperand(sc, I.Uint).op;
    const k = r.int(4);
    const ops = [amt(), amt(), bound(), bound()];
    if (k >= 1) {
      const dec = () =>
        chance(0.8) ? uintLit(r.int(25), 1) : uintLit(r.pick([60, 78]));
      ops.push(dec(), dec());
    }
    for (let p = 2; p <= k; p++) {
      const adapter = chance(0.8)
        ? addrLit(
            r.pick([
              "0x0000000000000000000000000000000000000000",
              ...addrs.prices,
              addrs.reverting,
              addrs.noCode,
            ] as Hex[]),
          )
        : wordOperand(sc, I.Uint).op;
      ops.push(adapter, byteOperand(sc).op);
    }
    // both bounds literal zero is rejected by Integrity
    if (
      ops[2].source === Src.Literal &&
      ops[3].source === Src.Literal &&
      /^0x0*$/.test(ops[2].literal) &&
      /^0x0*$/.test(ops[3].literal)
    ) {
      ops[3] = uintLit(10000);
    }
    return { operator: Op.WithinRatio, operands: ops, children: [] };
  }

  function leaf(sc: Scope): RuleNode {
    const k = r.int(20);
    if (k < 11) return compare(sc);
    if (k < 14) return bitmask(sc);
    if (k < 17) return withinAllowance(sc);
    return withinRatio(sc);
  }

  function rule(sc: Scope, depth: number): RuleNode {
    const arrays = shapesWhere(
      sc,
      (j) => enc(j) === Encoding.Array && !sc.iterated.has(j),
    );
    const sliceable = shapesWhere(
      sc,
      (j) =>
        enc(j) !== Encoding.Tuple &&
        !(enc(j) === Encoding.Array && sc.iterated.has(j)),
    );
    if (depth <= 0) return leaf(sc);
    const k = r.int(20);
    if (k < 5) return leaf(sc);
    if (k < 10) {
      return {
        operator: r.pick([Op.And, Op.Or]),
        operands: [],
        children: Array.from({ length: 1 + r.int(3) }, () =>
          rule(sc, depth - 1),
        ),
      };
    }
    if (k < 14 && arrays.length > 0) {
      const ops = [r.pick(arrays)];
      if (chance(0.3)) ops.push(r.pick(arrays));
      const next0 = { ...sc, iterated: new Set([...sc.iterated, ...ops]) };
      const next = { ...next0, focus: focusOf(next0, ops) };
      return {
        operator: r.pick([Op.Some, Op.Every]),
        operands: ops.map((j) => ({
          source: Src.Calldata,
          i: I.Raw,
          index: j,
          literal: "0x" as Hex,
        })),
        children: [rule(next, depth - 1)],
      };
    }
    if (k < 17 && sliceable.length > 0) {
      const sliceArrays = sliceable.filter((j) => enc(j) === Encoding.Array);
      const t =
        sliceArrays.length > 0 && chance(0.6)
          ? r.pick(sliceArrays)
          : r.pick(sliceable);
      const bound = (): Operand => {
        if (chance(0.15)) return wordOperand(sc, r.pick([I.Uint, I.Int])).op;
        const small = enc(t) === Encoding.Array || chance(0.5);
        if (chance(0.4))
          return lit(
            I.Int,
            intBytes(BigInt(-1 - r.int(small ? 3 : 40)), r.pick([1, 32])),
          );
        return lit(
          r.pick([I.Uint, I.Int]),
          numberToHex(r.int(small ? 4 : 70), { size: r.pick([1, 32]) }),
        );
      };
      const ops: Operand[] = [
        { source: Src.Calldata, i: I.Raw, index: t, literal: "0x" },
        bound(),
      ];
      if (chance(0.6)) ops.push(bound());
      const next =
        enc(t) === Encoding.Array
          ? { ...sc, sliced: new Set([...sc.sliced, t]) }
          : sc;
      if (enc(t) === Encoding.Array && chance(0.6)) {
        // iterate the window right away
        const inner0 = { ...next, iterated: new Set([...next.iterated, t]) };
        const inner = { ...inner0, focus: focusOf(inner0, [t]) };
        return {
          operator: Op.Slice,
          operands: ops,
          children: [
            {
              operator: r.pick([Op.Some, Op.Every]),
              operands: [
                { source: Src.Calldata, i: I.Raw, index: t, literal: "0x" },
              ],
              children: [
                chance(0.6) ? leaf(inner) : rule(inner, Math.max(depth - 2, 0)),
              ],
            },
          ],
        };
      }
      return {
        operator: Op.Slice,
        operands: ops,
        children: [rule(next, depth - 1)],
      };
    }
    if (k < 20) {
      const target = chance(0.85)
        ? addrLit(
            r.pick([
              addrs.echo,
              addrs.echo,
              addrs.echo,
              addrs.reverting,
              addrs.wrong,
              addrs.noCode,
            ]),
          )
        : wordOperand(sc, I.Uint).op;
      const ops: Operand[] = [target];
      if (chance(0.3)) ops.push(byteOperand(sc).op);
      else {
        ops.push(
          lit(
            I.Raw,
            chance(0.9)
              ? r.pick(["0x12345678", "0xff000000", "0xabcdef01"] as Hex[])
              : r.bytes(r.pick([3, 5])),
          ),
        );
        const count = r.int(4);
        for (let a = 0; a < count; a++) {
          ops.push(
            chance(0.5)
              ? byteOperand(sc).op
              : wordOperand(sc, r.pick([I.Uint, I.Int])).op,
          );
        }
      }
      const next = { ...sc, returnData: true };
      return {
        operator: Op.Call,
        operands: ops,
        children: [callChild(next, depth - 1)],
      };
    }
    return leaf(sc);
  }

  /** Inside a `Call`: mostly reads of the return data. */
  function callChild(sc: Scope, depth: number): RuleNode {
    if (chance(0.5)) return rule(sc, depth);
    const i = r.pick([I.Raw, I.Uint, I.Int]);
    const k = r.int(3);
    const ret: Operand = { source: Src.ReturnData, i, index: k, literal: "0x" };
    const other = chance(0.4)
      ? ret
      : lit(i, i === I.Raw ? r.bytes(32) : numberToHex(r.int(3), { size: 32 }));
    return {
      operator:
        i === I.Raw
          ? Op.Equal
          : r.pick([Op.Equal, Op.GreaterThan, Op.LessThan]),
      operands: [ret, other],
      children: [],
    };
  }

  /** `Slice(a, start[, end]) { Some|Every(a) { leaf on its elements } }`. */
  function sliceIter(a: number): RuleNode {
    const sc0: Scope = {
      iterated: new Set(),
      sliced: new Set([a]),
      returnData: false,
    };
    const idx = (): Operand =>
      chance(0.5)
        ? lit(I.Int, intBytes(BigInt(-1 - r.int(3)), r.pick([1, 32])))
        : lit(
            r.pick([I.Uint, I.Int]),
            numberToHex(r.int(4), { size: r.pick([1, 32]) }),
          );
    const ops: Operand[] = [
      { source: Src.Calldata, i: I.Raw, index: a, literal: "0x" },
      idx(),
    ];
    if (chance(0.5)) ops.push(idx());
    const inner0 = { ...sc0, iterated: new Set([a]) };
    const inner = { ...inner0, focus: focusOf(inner0, [a]) };
    return {
      operator: Op.Slice,
      operands: ops,
      children: [
        {
          operator: r.pick([Op.Some, Op.Every]),
          operands: [
            { source: Src.Calldata, i: I.Raw, index: a, literal: "0x" },
          ],
          children: [r.pick([compare, compare, bitmask])(inner)],
        },
      ],
    };
  }

  return {
    rule: (depth: number) =>
      rule(
        { iterated: new Set(), sliced: new Set(), returnData: false },
        depth,
      ),
    sliceIter,
  };
}

/** One random change that `Integrity` may reject. */
export function mutateRule(
  r: Rng,
  rules: FlatRule[],
  shapeCount: number,
): FlatRule[] {
  const out = rules.map((x) => ({
    ...x,
    operands: x.operands.map((o) => ({ ...o })),
  }));
  const node = r.pick(out);
  switch (r.int(8)) {
    case 0:
      node.operator = r.int(12);
      break;
    case 1:
      if (node.operands.length > 0) node.operands.pop();
      break;
    case 2:
      node.operands.push(
        lit(r.pick([I.Raw, I.Uint, I.Int]), r.bytes(r.pick([0, 1, 32]))),
      );
      break;
    case 3: {
      if (node.operands.length === 0) break;
      const o = r.pick(node.operands);
      o.i = r.int(3);
      break;
    }
    case 4: {
      if (node.operands.length === 0) break;
      const o = r.pick(node.operands);
      o.source = r.pick([Src.Calldata, Src.Length, Src.ReturnData]);
      o.index = r.int(shapeCount + 1);
      break;
    }
    case 5: {
      if (node.operands.length === 0) break;
      const o = r.pick(node.operands);
      if (o.source === Src.Calldata || o.source === Src.Length)
        o.index = r.int(shapeCount + 1);
      break;
    }
    case 6:
      // a child added, or the tree's order broken
      if (r.next() < 0.5)
        out.push({
          parent: r.int(out.length),
          operator: Op.Equal,
          operands: [lit(I.Raw, "0x"), lit(I.Raw, "0x")],
        });
      else if (out.length > 1) out[out.length - 1].parent = out.length - 1;
      break;
    default: {
      if (node.operands.length === 0) break;
      const o = r.pick(node.operands);
      o.source = Src.Literal;
      o.literal = r.bytes(r.pick([0, 1, 32]));
      break;
    }
  }
  return out;
}
