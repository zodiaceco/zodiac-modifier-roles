/**
 * Differential test of the evaluator model (`formal/Evaluate`, driver
 * `evaluate-model`, root `formal/DiffEvaluate.lean`) against the real
 * `Evaluator` (`EvaluatorNext` through `MockCore`).
 *
 * 1. Random conditions (shapes and rules `Integrity` accepts: scopes,
 *    iterations over zipped and sliced arrays, slices with negative bounds,
 *    calls, ratios, allowances with decimals and adapters), evaluated on the
 *    canonical calldata they were drawn from, on corruptions of it, and on
 *    other canonical calldata. Compared: the status, the returned records,
 *    and panics.
 * 2. `Integrity` (through `Evaluator.pack`) against `integrityOK`, on the
 *    conditions of part 1 and on one-field mutations of them.
 *
 * Skips unless the driver is built (`cd formal && lake build evaluate-model`).
 * `EVALUATE_SEEDS`, `EVALUATE_CASES` scale the run.
 */
import assert from "node:assert/strict";
import { appendFileSync } from "node:fs";
import { after, describe, it } from "node:test";
import { hexToBigInt, size, type Hex } from "viem";

import { network } from "../network.ts";
import {
  setup,
  type flattenCondition,
  type Consumption,
} from "../evaluator-next/helpers.ts";
import {
  corrupt,
  flatten,
  randomContent,
  randomRoot,
  rng,
  type Sh,
} from "./abi.ts";
import {
  flattenRule,
  hasEvaluateModel,
  makeGenerator,
  mutateRule,
  showRules,
  showShapes,
  startModel,
  type Addresses,
  type FlatRule,
} from "./evaluate-gen.ts";
import { extractRevertData } from "../assertions.ts";

type FlatCondition = ReturnType<typeof flattenCondition>;

const SEEDS = Number(process.env.EVALUATE_SEEDS ?? 3);
const PER_SEED = Number(process.env.EVALUATE_CASES ?? 120);
const TIMEOUT = 3_600_000;

const PANIC_ARITHMETIC =
  "0x4e487b710000000000000000000000000000000000000000000000000000000000000011";

/** A slot answer of the driver, as the bytes it reads. */
function slotBytes(data: Hex, slot: string): Hex | undefined {
  const m = slot.match(/^[pa]:(\d+):(\d+)/);
  if (!m) return undefined;
  const off = Number(m[1]);
  const len = Number(m[2]);
  return `0x${data.slice(2 + 2 * off, 2 + 2 * (off + len))}`;
}

const showList = (c: readonly Consumption[]) =>
  c.length === 0
    ? "-"
    : c
        .map((e) => `${hexToBigInt(e.allowanceKey)}.${e.balance}.${e.consumed}`)
        .join(",");

describe(
  "Evaluator (evaluator-next) against its Lean model",
  { skip: !hasEvaluateModel },
  () => {
    const connection = hasEvaluateModel ? network.create() : undefined;
    const model = hasEvaluateModel ? startModel() : undefined;
    after(async () => {
      model?.close();
      await (await connection)?.close();
    });

    for (let seed = 1; seed <= SEEDS; seed++) {
      it(
        `agrees on random conditions and calldata (seed ${seed})`,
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
          const priceValues = [10n ** 18n, 2n * 10n ** 18n, 1n, 0n, 1n << 200n];
          const prices: Hex[] = [];
          for (const p of priceValues) {
            prices.push(
              (await viem.deployContract("MockPricing", [p])).address,
            );
          }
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
          const q = model!.query;

          const r = rng(seed * 104729);
          const counts: Record<string, number> = {};
          let compared = 0;
          let integrity = 0;
          let rejected = 0;
          let accepted = 0;
          const failures: string[] = [];

          for (let c = 0; c < PER_SEED; c++) {
            // a third of the cases: calldata with Arrays at the top, for Some,
            // Every and Slice over them
            const arrayRoot = r.next() < 0.35;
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
                          { kind: "word" },
                          {
                            kind: "tuple",
                            fields: [{ kind: "word" }, { kind: "word" }],
                          },
                          { kind: "opaque" },
                          { kind: "array", element: { kind: "word" } },
                        ]),
                      },
                      r.next() < 0.5
                        ? { kind: "array", element: { kind: "word" } }
                        : { kind: "word" },
                    ],
                  },
                }
              : randomRoot(r, 3);
            const shapes = flatten(root);
            const shapeStr = showShapes(shapes);
            const canonical = randomContent(r, root);

            // what each shape holds: the scan, and element 0 of each array
            const seen: Hex[][] = shapes.map(() => []);
            const record = (data: Hex, answer: string) =>
              answer
                .split(" ")
                .slice(1)
                .forEach((slot, j) => {
                  const b = slotBytes(data, slot);
                  if (b !== undefined) seen[j].push(b);
                });
            const scanned = await q(`sc ${shapeStr} ${canonical}`);
            record(canonical, scanned);
            const arrays = scanned
              .split(" ")
              .slice(1)
              .flatMap((slot, j) => {
                const m = slot.match(/^a:\d+:\d+:\d+:(\d+)$/);
                return m ? [[j, Number(m[1])] as const] : [];
              });
            for (const [a, count] of arrays) {
              for (let idx = 0; idx < count; idx++) {
                record(
                  canonical,
                  await q(`se ${shapeStr} ${canonical} ${a} ${idx}`),
                );
              }
            }

            const gen = makeGenerator(r, shapes, seen, addrs);
            // Array roots: half the time a Slice window iterated right away
            const rule: FlatRule[] = flattenRule(
              arrayRoot && r.next() < 0.5
                ? gen.sliceIter(2)
                : gen.rule(1 + r.int(3)),
            );

            // Integrity: this rule and a mutation of it
            for (const rules of [rule, mutateRule(r, rule, shapes.length)]) {
              const want = await q(`ri ${shapeStr} ${showRules(rules)}`);
              let got: string;
              try {
                await evaluator.read.pack([{ shapes, rule: rules }]);
                got = "1";
              } catch (e) {
                if (!/IllFormed(Rule|Shape)/.test(String(e))) throw e;
                got = "0";
              }
              integrity++;
              if (want === "0") rejected++;
              if (got !== want) {
                failures.push(
                  `integrity: shapes ${shapeStr} rules ${showRules(rules)}\n  contract ${got} lean ${want}`,
                );
              }
            }

            let pointer: Hex;
            try {
              // the same enums as `evaluator-next/rule.ts`, numbered alike
              pointer = await storeFlatScopeConfig({
                shapes,
                rule: rule as unknown as FlatCondition["rule"],
              });
            } catch {
              continue; // rejected (compared above)
            }
            accepted++;

            // allowances 1..3 and the incoming records
            const accrued = [1, 2, 3].map(() =>
              r.pick([0n, 5n, 1000n, 10n ** 6n, (1n << 128n) - 1n]),
            );
            for (let k = 0; k < 3; k++)
              await core.write.setAllowance([
                `0x${(k + 1).toString(16).padStart(64, "0")}`,
                accrued[k],
                0n,
              ]);
            const accStr = accrued.map((b, k) => `${k + 1}:${b}`).join(",");

            const datas: Hex[] = [
              canonical,
              canonical,
              corrupt(r, canonical),
              randomContent(r, root),
            ];
            for (const data of datas) {
              const cons: Consumption[] =
                r.next() < 0.7
                  ? []
                  : [
                      {
                        allowanceKey: `0x${(1 + r.int(3)).toString(16).padStart(64, "0")}`,
                        balance: r.pick([10n, 1000n]),
                        consumed: r.pick([0n, 3n, 2000n]),
                      },
                    ];
              const to = r.pick([0n, 7n, hexToBigInt(echo)]);
              const value = r.pick([0n, 1n, 10n ** 18n]);
              let got: string;
              try {
                const [status, next] = await core.read.evaluate([
                  evaluator.address,
                  hexToBigInt(pointer),
                  `0x${to.toString(16).padStart(40, "0")}`,
                  value,
                  data,
                  0,
                  cons,
                ]);
                got = `${status} ${showList(next)}`;
              } catch (e) {
                const d = extractRevertData(e);
                if (d === undefined) throw e;
                got = d === PANIC_ARITHMETIC ? "panic" : `revert:${d}`;
              }
              const query = [
                "ev",
                shapeStr,
                showRules(rule),
                `${to}.${value}.${0xaaaa}`,
                accStr,
                codeTable,
                size(data) === 0 ? "0x" : data,
                showList(cons),
              ].join(" ");
              const want = await q(query);
              if (process.env.EVALUATE_DUMP)
                appendFileSync(process.env.EVALUATE_DUMP, `${query}\n${got}\n`);
              compared++;
              const tag = got.split(" ")[0];
              counts[tag] = (counts[tag] ?? 0) + 1;
              if (got !== want)
                failures.push(
                  `${query}\n  contract ${got}\n  lean     ${want}`,
                );
            }
          }
          console.log(
            `seed ${seed}: ${compared} evaluations (${accepted} conditions), ${integrity} integrity checks (${rejected} rejected); statuses`,
            counts,
          );
          assert.deepEqual(failures.slice(0, 5), []);
          assert.ok(accepted > PER_SEED / 2, `only ${accepted} accepted`);
        },
      );
    }
  },
);
