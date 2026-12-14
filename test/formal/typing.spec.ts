/**
 * Differential test of `formal/Typing` (driver `typing-model`, root
 * `formal/DiffTyping.lean`) against the real `Evaluator` (`EvaluatorNext`
 * through `MockCore`).
 *
 * 1. **Static check.** Conditions drawn to pass the static check (word
 *    operands of fixed width, literal addresses and selectors, no operand
 *    below a variant branch, `ReturnData` word 0, `Slice` of a `Word` with
 *    literal bounds), and random conditions from `evaluate-gen.ts`. Whenever
 *    the Lean `staticOK` (and `integrityOK`) says yes, the contract never
 *    returns `Malformed` on canonical calldata: the one the literals were
 *    drawn from and other canonical encodings of random values, with random
 *    `to`, `value` and incoming records (`static_never_malformed`).
 * 2. **Where a `Malformed` comes from.** Random conditions from
 *    `evaluate-gen.ts` on canonical calldata. The driver runs the rule walk
 *    on the contract's table and reports, at every node whose own step is
 *    `Malformed`, the `Fault` disjuncts that hold. Checked: the walk's status
 *    is the contract's; every such node has a disjunct (`local_fault`); a
 *    `Malformed` from the contract has such a node (`malformed_cause`).
 *
 * Skips unless the driver is built (`cd formal && lake build typing-model`).
 * `TYPING_SEEDS`, `TYPING_CASES` scale the run.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import { join } from "node:path";
import { createInterface } from "node:readline";
import { after, describe, it } from "node:test";
import { hexToBigInt, numberToHex, size, type Hex } from "viem";

import { network } from "../network.ts";
import {
  setup,
  type flattenCondition,
  type Consumption,
} from "../evaluator-next/helpers.ts";
import {
  Encoding,
  flatten,
  randomContent,
  randomRoot,
  rng,
  type Rng,
  type Sh,
} from "./abi.ts";
import {
  flattenRule,
  I,
  makeGenerator,
  Op,
  showRules,
  showShapes,
  Src,
  type Addresses,
  type FlatShape,
  type Operand,
  type RuleNode,
} from "./evaluate-gen.ts";
import { extractRevertData } from "../assertions.ts";

type FlatCondition = ReturnType<typeof flattenCondition>;

const SEEDS = Number(process.env.TYPING_SEEDS ?? 3);
const PER_SEED = Number(process.env.TYPING_CASES ?? 100);
const TIMEOUT = 3_600_000;
const PANIC_ARITHMETIC =
  "0x4e487b710000000000000000000000000000000000000000000000000000000000000011";

const binary = join(
  import.meta.dirname,
  "../../formal/.lake/build/bin/typing-model",
);
const hasModel = existsSync(binary);

function startModel() {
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

const word = (n: bigint | number): Hex => numberToHex(BigInt(n), { size: 32 });
const lit = (i: I, literal: Hex): Operand => ({
  source: Src.Literal,
  i,
  index: 0,
  literal,
});
const cd = (i: I, index: number): Operand => ({
  source: Src.Calldata,
  i,
  index,
  literal: "0x",
});

type Scope = {
  iterated: Set<number>;
  /** Nodes a `Slice` above narrows (`W`). */
  sliced: Set<number>;
  returnData: boolean;
};

/**
 * Rules the static check accepts (it is the Lean `staticOK` that decides;
 * this only makes them likely).
 */
function staticGenerator(
  r: Rng,
  shapes: FlatShape[],
  seen: Hex[][],
  addrs: Addresses,
) {
  const n = shapes.length;
  const enc = (j: number) => shapes[j].encoding;
  const kids = (p: number) =>
    shapes.flatMap((s, j) => (j > 0 && s.parent === p ? [j] : []));
  const enclosing: number[][] = shapes.map(() => []);
  const underVariant: boolean[] = shapes.map(() => false);
  for (let j = 1; j < n; j++) {
    const p = shapes[j].parent;
    enclosing[j] = [...(enc(p) === Encoding.Array ? [p] : []), ...enclosing[p]];
    underVariant[j] =
      underVariant[p] || (enc(p) === Encoding.Buffer && kids(p).length >= 2);
  }
  const chance = (p: number) => r.next() < p;
  const where = (sc: Scope, f: (j: number) => boolean) =>
    Array.from({ length: n }, (_, j) => j).filter(
      (j) =>
        enclosing[j].every((a) => sc.iterated.has(a)) &&
        !underVariant[j] &&
        f(j),
    );
  const words = (sc: Scope) =>
    where(sc, (j) => enc(j) === Encoding.Word && !sc.sliced.has(j));
  const sample = (j: number): Hex =>
    seen[j].length > 0 ? r.pick(seen[j]) : r.bytes(32);
  const uint = (x: bigint | number, k: number) =>
    lit(I.Uint, numberToHex(BigInt(x) % (1n << BigInt(8 * k)), { size: k }));

  /** A word operand of fixed width, with a sample of what it reads. */
  function wordOp(sc: Scope, i: I): { op: Operand; sample: Hex } {
    const ws = words(sc);
    const k = r.int(10);
    if (k < 6 && ws.length > 0) {
      const j = r.pick(ws);
      return { op: cd(i, j), sample: sample(j) };
    }
    if (k === 6) {
      const src = r.pick([Src.To, Src.Value, Src.From]);
      return {
        op: { source: src, i, index: 0, literal: "0x" },
        sample: word(0),
      };
    }
    const lens = where(
      sc,
      (j) => enc(j) === Encoding.Array || enc(j) === Encoding.Buffer,
    );
    if (k === 7 && lens.length > 0)
      return {
        op: { source: Src.Length, i, index: r.pick(lens), literal: "0x" },
        sample: word(r.int(3)),
      };
    if (k === 8 && sc.returnData)
      return {
        op: { source: Src.ReturnData, i, index: 0, literal: "0x" },
        sample: r.bytes(32),
      };
    const b = r.bytes(i === I.Raw ? 32 : r.pick([1, 2, 4, 20, 32]));
    return { op: lit(i, b), sample: b };
  }

  /** A byte operand (any length is fine where bytes are read). */
  function byteOp(sc: Scope): { op: Operand; sample: Hex } {
    const nodes = where(
      sc,
      (j) => !(enc(j) === Encoding.Array && sc.sliced.has(j)),
    );
    if (chance(0.6) && nodes.length > 0) {
      const j = r.pick(nodes);
      return { op: cd(I.Raw, j), sample: sample(j) };
    }
    if (chance(0.3)) return wordOp(sc, I.Raw);
    const b = r.bytes(r.pick([0, 1, 4, 32, 33]));
    return { op: lit(I.Raw, b), sample: b };
  }

  function near(s: Hex, i: I): Hex {
    if (i === I.Raw) return chance(0.7) ? s : r.bytes(size(s));
    const len = size(s);
    if (len === 0) return word(0);
    const v = BigInt(s);
    const m = 1n << BigInt(8 * len);
    return numberToHex(((r.pick([v, v, v + 1n, v - 1n, 0n]) % m) + m) % m, {
      size: len,
    });
  }

  function compare(sc: Scope): RuleNode {
    const operator = r.pick([Op.Equal, Op.Equal, Op.GreaterThan, Op.LessThan]);
    const i =
      operator === Op.Equal
        ? r.pick([I.Raw, I.Uint, I.Int])
        : r.pick([I.Uint, I.Int]);
    const left = i === I.Raw ? byteOp(sc) : wordOp(sc, i);
    const right = chance(0.75)
      ? lit(i, near(left.sample, i))
      : (i === I.Raw ? byteOp(sc) : wordOp(sc, i)).op;
    return {
      operator,
      operands: chance(0.5) ? [left.op, right] : [right, left.op],
      children: [],
    };
  }

  function bitmask(sc: Scope): RuleNode {
    const ws = words(sc);
    let v: { op: Operand; sample: Hex };
    if (chance(0.7) && ws.length > 0) {
      const j = r.pick(ws);
      v = { op: cd(I.Raw, j), sample: sample(j) };
    } else if (chance(0.5)) {
      v = {
        op: {
          source: r.pick([Src.To, Src.Value]),
          i: I.Raw,
          index: 0,
          literal: "0x",
        },
        sample: word(0),
      };
    } else {
      const b = r.bytes(1 + r.int(33));
      v = { op: lit(I.Raw, b), sample: b };
    }
    const len = size(v.sample) === 0 ? 32 : size(v.sample);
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

  const adapter = () =>
    lit(
      I.Uint,
      r.pick([
        "0x0000000000000000000000000000000000000000",
        ...addrs.prices,
        addrs.reverting,
        addrs.wrong,
        addrs.noCode,
      ] as Hex[]),
    );

  function units(sc: Scope, max: number): Operand[] {
    const k = r.int(max + 1);
    const out: Operand[] = [];
    if (k >= 1) out.push(uint(r.int(20), 1), uint(r.int(20), 1));
    for (let p = 2; p <= k; p++) out.push(adapter(), byteOp(sc).op);
    return out;
  }

  function withinAllowance(sc: Scope): RuleNode {
    const amount = chance(0.5)
      ? uint(r.pick([0, 1, 5, 100, 1000, 10 ** 6]), r.pick([1, 4, 32]))
      : wordOp(sc, I.Uint).op;
    return {
      operator: Op.WithinAllowance,
      operands: [lit(I.Raw, word(1 + r.int(3))), amount, ...units(sc, 3)],
      children: [],
    };
  }

  function withinRatio(sc: Scope): RuleNode {
    const amt = () =>
      chance(0.5)
        ? uint(r.pick([0, 1, 3, 100, 1000, 10 ** 9]), 32)
        : wordOp(sc, I.Uint).op;
    const ops = [
      amt(),
      amt(),
      uint(r.pick([0, 5000, 10000, 1]), 32),
      uint(r.pick([5000, 10000, 20000]), 32),
    ];
    return {
      operator: Op.WithinRatio,
      operands: [...ops, ...units(sc, 3)],
      children: [],
    };
  }

  function leaf(sc: Scope): RuleNode {
    const k = r.int(20);
    if (k < 11) return compare(sc);
    if (k < 15) return bitmask(sc);
    if (k < 17) return withinAllowance(sc);
    return withinRatio(sc);
  }

  function rule(sc: Scope, depth: number): RuleNode {
    if (depth <= 0) return leaf(sc);
    const k = r.int(20);
    if (k < 5) return leaf(sc);
    if (k < 9)
      return {
        operator: r.pick([Op.And, Op.Or]),
        operands: [],
        children: Array.from({ length: 1 + r.int(3) }, () =>
          rule(sc, depth - 1),
        ),
      };
    const arrays = where(
      sc,
      (j) => enc(j) === Encoding.Array && !sc.iterated.has(j),
    );
    if (k < 13 && arrays.length > 0) {
      const ops = [r.pick(arrays)];
      if (chance(0.3)) ops.push(r.pick(arrays));
      return {
        operator: r.pick([Op.Some, Op.Every]),
        operands: ops.map((j) => cd(I.Raw, j)),
        children: [
          rule(
            { ...sc, iterated: new Set([...sc.iterated, ...ops]) },
            depth - 1,
          ),
        ],
      };
    }
    const ws = words(sc);
    if (k < 16 && ws.length > 0) {
      const t = r.pick(ws);
      const start = r.int(32);
      const ops: Operand[] = [
        cd(I.Raw, t),
        chance(0.3)
          ? lit(I.Int, numberToHex(256 - (32 - start), { size: 1 }))
          : lit(r.pick([I.Uint, I.Int]), numberToHex(start, { size: 1 })),
      ];
      if (chance(0.5))
        ops.push(
          lit(I.Uint, numberToHex(start + r.int(33 - start), { size: 32 })),
        );
      const inner = { ...sc, sliced: new Set([...sc.sliced, t]) };
      return {
        operator: Op.Slice,
        operands: ops,
        children: [
          chance(0.5)
            ? {
                operator: Op.Equal,
                operands: [cd(I.Raw, t), lit(I.Raw, r.bytes(r.int(33)))],
                children: [],
              }
            : rule(inner, depth - 1),
        ],
      };
    }
    if (k < 19) {
      const ops: Operand[] = [lit(I.Uint, addrs.echo), lit(I.Raw, r.bytes(4))];
      for (let a = r.int(3); a > 0; a--)
        ops.push(
          chance(0.5) ? byteOp(sc).op : wordOp(sc, r.pick([I.Uint, I.Int])).op,
        );
      const inner = { ...sc, returnData: true };
      const i = r.pick([I.Raw, I.Uint]);
      return {
        operator: Op.Call,
        operands: ops,
        children: [
          chance(0.6)
            ? {
                operator: Op.Equal,
                operands: [
                  { source: Src.ReturnData, i, index: 0, literal: "0x" },
                  lit(i, r.bytes(32)),
                ],
                children: [],
              }
            : rule(inner, depth - 1),
        ],
      };
    }
    return leaf(sc);
  }

  return {
    rule: (depth: number) =>
      rule(
        { iterated: new Set(), sliced: new Set(), returnData: false },
        depth,
      ),
  };
}

const showList = (c: readonly Consumption[]) =>
  c.length === 0
    ? "-"
    : c
        .map((e) => `${hexToBigInt(e.allowanceKey)}.${e.balance}.${e.consumed}`)
        .join(",");

describe("Typing against the Evaluator", { skip: !hasModel }, () => {
  const connection = hasModel ? network.create() : undefined;
  const model = hasModel ? startModel() : undefined;
  after(async () => {
    model?.close();
    await (await connection)?.close();
  });

  for (let seed = 1; seed <= SEEDS; seed++) {
    it(
      `static check and fault classification (seed ${seed})`,
      { timeout: TIMEOUT },
      async () => {
        const conn = (await connection)!;
        const { viem } = conn;
        const { evaluator, core, storeBuffer } = await setup(conn);
        const storeFlatScopeConfig = async (flat: FlatCondition) =>
          storeBuffer(await evaluator.read.pack([flat]));
        const echo = (await viem.deployContract("MockEvalEcho")).address;
        const reverting = (await viem.deployContract("MockPricingReverting"))
          .address;
        const wrong = (await viem.deployContract("MockPricingWrongReturn"))
          .address;
        const priceValues = [10n ** 18n, 2n * 10n ** 18n, 1n, 0n];
        const prices: Hex[] = [];
        for (const p of priceValues)
          prices.push((await viem.deployContract("MockPricing", [p])).address);
        const addrs: Addresses = {
          echo,
          reverting,
          wrong,
          prices,
          noCode: "0x00000000000000000000000000000000000000ab",
        };
        const codeTable = [
          `${hexToBigInt(echo)}:e`,
          `${hexToBigInt(reverting)}:r`,
          `${hexToBigInt(wrong)}:w`,
          ...prices.map((a, k) => `${hexToBigInt(a)}:p${priceValues[k]}`),
        ].join(",");
        const accrued = [5n, 1000n, 10n ** 6n];
        for (let k = 0; k < 3; k++)
          await core.write.setAllowance([
            `0x${(k + 1).toString(16).padStart(64, "0")}`,
            accrued[k],
            0n,
          ]);
        const accStr = accrued.map((b, k) => `${k + 1}:${b}`).join(",");
        const q = model!.query;
        const r = rng(seed * 6007);

        const stats = {
          staticConditions: 0,
          staticEvaluations: 0,
          staticFromRandom: 0,
          nonStaticMalformed: 0,
          nonStaticEvaluations: 0,
          faultEvaluations: 0,
          malformed: 0,
          localMalformedNodes: 0,
        };
        const staticStatuses: Record<string, number> = {};
        const kinds: Record<string, number> = {};
        const failures: string[] = [];

        const evaluate = async (
          pointer: Hex,
          data: Hex,
          to: bigint,
          value: bigint,
          cons: Consumption[],
        ) => {
          try {
            const [status] = await core.read.evaluate([
              evaluator.address,
              hexToBigInt(pointer),
              `0x${to.toString(16).padStart(40, "0")}`,
              value,
              data,
              0,
              cons,
            ]);
            return String(status);
          } catch (e) {
            const d = extractRevertData(e);
            if (d === undefined) throw e;
            return d === PANIC_ARITHMETIC ? "panic" : `revert:${d}`;
          }
        };

        for (let c = 0; c < PER_SEED; c++) {
          const arrayRoot = r.next() < 0.3;
          const root: Sh = arrayRoot
            ? {
                kind: "normal",
                lead: 4,
                params: {
                  kind: "tuple",
                  fields: [
                    {
                      kind: "array",
                      element: r.pick<Sh>([
                        { kind: "word" },
                        {
                          kind: "tuple",
                          fields: [{ kind: "word" }, { kind: "word" }],
                        },
                        { kind: "opaque" },
                      ]),
                    },
                    { kind: "word" },
                  ],
                },
              }
            : randomRoot(r, 3);
          const shapes = flatten(root);
          const shapeStr = showShapes(shapes);
          const canonical = randomContent(r, root);
          const seen: Hex[][] = shapes.map(() => []);
          const record = (data: Hex, answer: string) =>
            answer
              .split(" ")
              .slice(1)
              .forEach((slot, j) => {
                const m = slot.match(/^[pa]:(\d+):(\d+)/);
                if (!m) return;
                const off = Number(m[1]);
                const len = Number(m[2]);
                seen[j].push(
                  `0x${data.slice(2 + 2 * off, 2 + 2 * (off + len))}`,
                );
              });
          const scanned = await q(`sc ${shapeStr} ${canonical}`);
          record(canonical, scanned);
          for (const [j, slot] of scanned.split(" ").slice(1).entries()) {
            const m = slot.match(/^a:\d+:\d+:\d+:(\d+)$/);
            if (!m) continue;
            for (let idx = 0; idx < Number(m[1]); idx++)
              record(
                canonical,
                await q(`se ${shapeStr} ${canonical} ${j} ${idx}`),
              );
          }
          const datas = [
            canonical,
            randomContent(r, root),
            randomContent(r, root),
          ];
          const env = () => ({
            to: r.pick([0n, 7n, hexToBigInt(echo)]),
            value: r.pick([0n, 1n, 10n ** 18n]),
            cons:
              r.next() < 0.7
                ? []
                : [
                    {
                      allowanceKey:
                        `0x${(1 + r.int(3)).toString(16).padStart(64, "0")}` as Hex,
                      balance: r.pick([10n, 1000n]),
                      consumed: r.pick([0n, 3n, 2000n]),
                    },
                  ],
          });

          // 1. static check
          const sgen = staticGenerator(r, shapes, seen, addrs);
          const rgen = makeGenerator(r, shapes, seen, addrs);
          for (const [origin, node] of [
            ["static", sgen.rule(1 + r.int(3))],
            ["random", rgen.rule(1 + r.int(3))],
          ] as const) {
            const rules = flattenRule(node);
            const [ok, st] = (
              await q(`st ${shapeStr} ${showRules(rules)}`)
            ).split(" ");
            if (ok !== "1") continue;
            let pointer: Hex;
            try {
              pointer = await storeFlatScopeConfig({
                shapes,
                rule: rules as never,
              });
            } catch (e) {
              failures.push(
                `pack failed though Integrity accepts: ${String(e).slice(0, 200)}`,
              );
              continue;
            }
            if (st === "1") {
              stats.staticConditions++;
              if (origin === "random") stats.staticFromRandom++;
            }
            for (const data of datas) {
              const { to, value, cons } = env();
              const got = await evaluate(pointer, data, to, value, cons);
              if (st === "1") {
                stats.staticEvaluations++;
                staticStatuses[got] = (staticStatuses[got] ?? 0) + 1;
                if (got === "1")
                  failures.push(
                    `static but Malformed: shapes ${shapeStr} rules ${showRules(rules)} data ${data} to ${to} value ${value}`,
                  );
              } else {
                stats.nonStaticEvaluations++;
                if (got === "1") stats.nonStaticMalformed++;
              }
            }
          }

          // 2. where a Malformed comes from
          const node = rgen.rule(1 + r.int(3));
          const rules = flattenRule(node);
          const [ok] = (await q(`st ${shapeStr} ${showRules(rules)}`)).split(
            " ",
          );
          if (ok !== "1") continue;
          let pointer: Hex;
          try {
            pointer = await storeFlatScopeConfig({
              shapes,
              rule: rules as never,
            });
          } catch {
            continue;
          }
          for (const data of datas) {
            const { to, value, cons } = env();
            const got = await evaluate(pointer, data, to, value, cons);
            const query = [
              "ft",
              shapeStr,
              showRules(rules),
              `${to}.${value}.${0xaaaa}`,
              accStr,
              codeTable,
              size(data) === 0 ? "0x" : data,
              showList(cons),
            ].join(" ");
            const ans = await q(query);
            const [status, found] = ans.split(" ");
            stats.faultEvaluations++;
            if (status === "mismatch" || status !== got) {
              failures.push(`${query}\n  contract ${got}\n  lean ${ans}`);
              continue;
            }
            const nodes = found === "-" ? [] : found.split(",");
            stats.localMalformedNodes += nodes.length;
            for (const k of nodes) kinds[k] = (kinds[k] ?? 0) + 1;
            if (nodes.includes("none"))
              failures.push(
                `${query}\n  a Malformed node without a Fault: ${ans}`,
              );
            if (got === "1") {
              stats.malformed++;
              if (nodes.length === 0)
                failures.push(
                  `${query}\n  Malformed without a Malformed node: ${ans}`,
                );
            }
          }
        }
        console.log(
          `seed ${seed}:`,
          stats,
          "statuses (static conditions)",
          staticStatuses,
          "fault kinds per Malformed node",
          kinds,
        );
        assert.deepEqual(failures.slice(0, 5), []);
        assert.ok(
          stats.staticEvaluations > PER_SEED,
          `only ${stats.staticEvaluations} static evaluations`,
        );
      },
    );
  }
});
