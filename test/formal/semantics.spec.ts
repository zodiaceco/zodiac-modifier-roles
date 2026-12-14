/**
 * Differential test of `narrows` (`formal/Semantics`, driver
 * `semantics-model`, root `formal/DiffSemantics.lean`) against the real
 * `Evaluator` (`EvaluatorNext` through `MockCore`).
 *
 * For random pairs of conditions over the same shapes (c₂ a weakening of
 * c₁: a word comparison loosened, an `Or` branch added, an `And` child dropped; or
 * unrelated), whenever the Lean check says `narrows (compile c₁) (compile
 * c₂)` and both pass `Integrity` and c₂ has no allowance, no calldata may
 * pass c₁ and fail c₂ (a panic of c₂ is allowed: `narrows_evaluate`).
 * Calldata: the canonical encoding the literals were drawn from, and other
 * canonical encodings of random values.
 *
 * Skips unless the driver is built (`cd formal && lake build semantics-model`).
 * `SEMANTICS_SEEDS`, `SEMANTICS_CASES` scale the run.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import { join } from "node:path";
import { createInterface } from "node:readline";
import { after, describe, it } from "node:test";
import { hexToBigInt, numberToHex, size, type Hex } from "viem";

import { network } from "../network.ts";
import { setup, type flattenCondition } from "../evaluator-next/helpers.ts";
import {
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
  type Operand,
  type RuleNode,
} from "./evaluate-gen.ts";
import { extractRevertData } from "../assertions.ts";

type FlatCondition = ReturnType<typeof flattenCondition>;

const SEEDS = Number(process.env.SEMANTICS_SEEDS ?? 3);
const PER_SEED = Number(process.env.SEMANTICS_CASES ?? 100);
const TIMEOUT = 3_600_000;

const binary = join(
  import.meta.dirname,
  "../../formal/.lake/build/bin/semantics-model",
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

/*//////////////////////////////////////////////////////////////
                           WEAKENINGS
//////////////////////////////////////////////////////////////*/

const lit = (i: I, literal: Hex): Operand => ({
  source: Src.Literal,
  i,
  index: 0,
  literal,
});

function hasAllowance(n: RuleNode): boolean {
  return (
    n.operator === Op.WithinAllowance || n.children.some((c) => hasAllowance(c))
  );
}

/** The literal's value as `i` reads it (`Uint` / `Int`, 1..32 bytes). */
function litValue(l: Operand): bigint | undefined {
  const k = size(l.literal);
  if (k === 0 || k > 32) return undefined;
  const u = hexToBigInt(l.literal);
  if (l.i === I.Int && u >= 1n << BigInt(8 * k - 1))
    return u - (1n << BigInt(8 * k));
  return u;
}

function encodeValue(i: I, k: number, v: bigint): Hex | undefined {
  const lo = i === I.Int ? -(1n << BigInt(8 * k - 1)) : 0n;
  const hi =
    i === I.Int ? (1n << BigInt(8 * k - 1)) - 1n : (1n << BigInt(8 * k)) - 1n;
  if (v < lo || v > hi) return undefined;
  const m = 1n << BigInt(8 * k);
  return numberToHex(((v % m) + m) % m, { size: k });
}

/** A leaf the original implies (or `undefined`). */
function loosen(r: Rng, n: RuleNode): RuleNode | undefined {
  if (
    ![Op.Equal, Op.GreaterThan, Op.LessThan].includes(n.operator) ||
    n.operands.length !== 2
  )
    return undefined;
  const [a, b] = n.operands;
  const litRight = b.source === Src.Literal;
  const litLeft = !litRight && a.source === Src.Literal;
  if (!litRight && !litLeft) return undefined;
  const subject = litRight ? a : b;
  const l = litRight ? b : a;
  // a `Raw` equality fixes the bytes only up to a keccak256 collision:
  // `narrows` has no rule to a `Bitmask` (see `perturb`)
  if (l.i === I.Raw) return undefined;
  const v = litValue(l);
  if (v === undefined) return undefined;
  const k = size(l.literal);
  const d = BigInt(r.pick([0, 1, 1, 5]));
  // the constraint on the subject: "= v", "> v", "< v"
  const rel =
    n.operator === Op.Equal
      ? "eq"
      : (n.operator === Op.GreaterThan) === litRight
        ? "gt"
        : "lt";
  let newRel: "gt" | "lt";
  let nv: bigint;
  if (rel === "eq") {
    newRel = r.pick(["gt", "lt"] as const);
    nv = newRel === "gt" ? v - 1n - d : v + 1n + d;
  } else if (rel === "gt") {
    newRel = "gt";
    nv = v - d;
  } else {
    newRel = "lt";
    nv = v + d;
  }
  const enc = encodeValue(l.i, k, nv);
  if (enc === undefined) return undefined;
  const nl = lit(l.i, enc);
  // literal on the same side as before
  const operator =
    (newRel === "gt") === litRight ? Op.GreaterThan : Op.LessThan;
  return {
    operator,
    operands: litRight ? [subject, nl] : [nl, subject],
    children: [],
  };
}

/** A leaf against a nearby literal: tighter, looser or unrelated. */
function perturb(r: Rng, n: RuleNode): RuleNode | undefined {
  if (
    ![Op.Equal, Op.GreaterThan, Op.LessThan].includes(n.operator) ||
    n.operands.length !== 2
  )
    return undefined;
  const [a, b] = n.operands;
  const litRight = b.source === Src.Literal;
  if (!litRight && a.source !== Src.Literal) return undefined;
  const subject = litRight ? a : b;
  const l = litRight ? b : a;
  if (l.i === I.Raw) {
    const k = size(l.literal);
    if (k === 0) return undefined;
    const mask = r.bytes(k);
    const e =
      r.next() < 0.5
        ? numberToHex(hexToBigInt(l.literal) & hexToBigInt(mask), { size: k })
        : r.bytes(k);
    return {
      operator: Op.Bitmask,
      operands: [subject, lit(I.Raw, mask), lit(I.Raw, e)],
      children: [],
    };
  }
  const v = litValue(l);
  if (v === undefined) return undefined;
  const enc = encodeValue(
    l.i,
    size(l.literal),
    v + BigInt(r.pick([0, 0, 1, -1, 2, -2])),
  );
  if (enc === undefined) return undefined;
  const nl = lit(l.i, enc);
  return {
    operator: r.pick([Op.Equal, Op.GreaterThan, Op.LessThan]),
    operands:
      r.next() < 0.8
        ? n.operands.map((o) => (o === l ? nl : o))
        : [nl, subject],
    children: [],
  };
}

/** `n` with one leaf loosened (or `undefined`). */
function loosenSome(
  r: Rng,
  n: RuleNode,
  f: (r: Rng, n: RuleNode) => RuleNode | undefined = loosen,
): RuleNode | undefined {
  if (n.children.length === 0) return f(r, n);
  const order = n.children.map((_, k) => k).sort(() => r.next() - 0.5);
  for (const k of order) {
    const c = loosenSome(r, n.children[k], f);
    if (c)
      return {
        ...n,
        children: n.children.map((x, j) => (j === k ? c : x)),
      };
  }
  return undefined;
}

/*//////////////////////////////////////////////////////////////
                              TEST
//////////////////////////////////////////////////////////////*/

describe(
  "narrows (Semantics) against the Evaluator",
  { skip: !hasModel },
  () => {
    const connection = hasModel ? network.create() : undefined;
    const model = hasModel ? startModel() : undefined;
    after(async () => {
      model?.close();
      await (await connection)?.close();
    });

    for (let seed = 1; seed <= SEEDS; seed++) {
      it(
        `never lets c₁ pass and c₂ fail when narrows says so (seed ${seed})`,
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
          const prices: Hex[] = [];
          for (const p of [10n ** 18n, 2n * 10n ** 18n, 1n])
            prices.push(
              (await viem.deployContract("MockPricing", [p])).address,
            );
          const addrs: Addresses = {
            echo,
            reverting,
            wrong,
            prices,
            noCode: "0x00000000000000000000000000000000000000ab",
          };
          for (let k = 0; k < 3; k++)
            await core.write.setAllowance([
              `0x${(k + 1).toString(16).padStart(64, "0")}`,
              1000n,
              0n,
            ]);
          void evaluator;
          const q = model!.query;
          const r = rng(seed * 7919);

          const stats = {
            pairs: 0,
            narrows: 0,
            expectedButNot: 0,
            checked: 0,
            c1Passed: 0,
            c2Panicked: 0,
            evaluations: 0,
          };
          // per kind: pairs, narrows, evaluations where c₁ passed
          const byKind: Record<string, [number, number, number]> = {};
          const failures: string[] = [];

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
            const gen = makeGenerator(r, shapes, seen, addrs);
            const fresh = (): RuleNode => gen.rule(r.int(4));
            const freshAF = (): RuleNode | undefined => {
              for (let t = 0; t < 20; t++) {
                const x = fresh();
                if (!hasAllowance(x)) return x;
              }
              return undefined;
            };
            const base = freshAF();
            if (!base) continue;

            // the pair, and whether the weakening should be found
            const kind = r.pick([
              "loosen",
              "loosen",
              "orAdd",
              "andDrop",
              "same",
              "loosen+or",
              "unrelated",
              "perturb",
              "perturb",
            ]);
            let c1: RuleNode = base;
            let c2: RuleNode | undefined = base;
            let expected = true;
            if (kind === "loosen") c2 = loosenSome(r, base);
            else if (kind === "orAdd") {
              const other = freshAF();
              c2 = other && {
                operator: Op.Or,
                operands: [],
                children: r.next() < 0.5 ? [base, other] : [other, base],
              };
            } else if (kind === "andDrop") {
              const extra =
                r.next() < 0.5
                  ? fresh()
                  : (loosenSome(r, base, perturb) ?? base);
              c1 = { operator: Op.And, operands: [], children: [base, extra] };
            } else if (kind === "loosen+or") {
              const l = loosenSome(r, base);
              const other = freshAF();
              c2 = l &&
                other && {
                  operator: Op.Or,
                  operands: [],
                  children: [other, l],
                };
            } else if (kind === "perturb") {
              c2 = loosenSome(r, base, perturb);
              expected = false;
            } else if (kind === "unrelated") {
              c2 = freshAF();
              expected = false;
            }
            if (!c2) continue;

            const rules1 = flattenRule(c1);
            const rules2 = flattenRule(c2);
            const ans = await q(
              `nw ${shapeStr} ${showRules(rules1)} ${showRules(rules2)}`,
            );
            const [nw, ok1, ok2, af2] = ans.split(" ");
            if (ok1 !== "1" || ok2 !== "1" || af2 !== "1") continue;
            stats.pairs++;
            byKind[kind] ??= [0, 0, 0];
            byKind[kind][0]++;
            if (nw === "1") {
              stats.narrows++;
              byKind[kind][1]++;
            } else if (expected) {
              stats.expectedButNot++;
              continue;
            } else continue;

            let p1: Hex, p2: Hex;
            try {
              p1 = await storeFlatScopeConfig({
                shapes,
                rule: rules1 as never,
              });
              p2 = await storeFlatScopeConfig({
                shapes,
                rule: rules2 as never,
              });
            } catch (e) {
              failures.push(
                `pack failed though Integrity accepts: ${String(e).slice(0, 200)}`,
              );
              continue;
            }
            stats.checked++;
            const datas = [
              canonical,
              randomContent(r, root),
              randomContent(r, root),
              randomContent(r, root),
            ];
            const run = async (pointer: Hex, data: Hex): Promise<string> => {
              try {
                const [status] = await core.read.evaluate([
                  evaluator.address,
                  hexToBigInt(pointer),
                  `0x${7n.toString(16).padStart(40, "0")}`,
                  0n,
                  data,
                  0,
                  [],
                ]);
                return String(status);
              } catch (e) {
                const d = extractRevertData(e);
                if (d === undefined) throw e;
                return "panic";
              }
            };
            for (const data of datas) {
              const s1 = await run(p1, data);
              const s2 = await run(p2, data);
              stats.evaluations++;
              if (s1 !== "0") continue;
              stats.c1Passed++;
              byKind[kind][2]++;
              if (s2 === "panic") {
                stats.c2Panicked++;
                continue;
              }
              if (s2 !== "0")
                failures.push(
                  `${kind}: shapes ${shapeStr}\n  c1 ${showRules(rules1)}\n  c2 ${showRules(rules2)}\n  data ${size(data) === 0 ? "0x" : data}: c1 passes, c2 status ${s2}`,
                );
            }
          }
          console.log(`seed ${seed}:`, stats, byKind);
          assert.deepEqual(failures.slice(0, 3), []);
          assert.ok(stats.c1Passed > 0, "no pair where c₁ passed");
        },
      );
    }
  },
);
