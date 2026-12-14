/**
 * Differential test of the SDK (`src/`) against its Lean specification
 * (`formal/CheckAndPack/Basic.lean`) and against `Evaluator.pack`:
 *
 * - `checkAndPack` accepts the same conditions as both, returns the same
 *   bytes, and rejects with the reason the contract reverts with. On random
 *   conditions, and on mutations of them that are mostly one step from valid.
 * - `unpack` and `isValidPacked` agree with Lean on packed conditions and on
 *   corruptions of them.
 *
 * Skips unless the Lean driver is built (`cd formal && lake build sdk-model`).
 * `SDK_SEEDS`, `SDK_CASES` scale the run.
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { BaseError, IntegerOutOfRangeError, toFunctionSelector } from "viem";

import {
  checkAndPack,
  Encoding,
  InvalidConditionError,
  isValidPacked,
  unpack,
  type Condition,
  type Hex,
  type Shape,
} from "../../src/index.ts";
import { extractRevertData } from "../assertions.ts";
import { network } from "../network.ts";
import { flatten, randomContent, randomRoot, rng, type Rng } from "./abi.ts";
import {
  flattenRule,
  makeGenerator,
  mutateRule,
  showRules,
  showShapes,
  type FlatRule,
} from "./evaluate-gen.ts";
import { startLean } from "./lean.ts";

const SEEDS = Number(process.env.SDK_SEEDS ?? 4);
const CASES = Number(process.env.SDK_CASES ?? 150);
const TIMEOUT = 3_600_000;

const lean = startLean("sdk-model");

const ADDRESSES = {
  echo: `0x${"11".repeat(20)}`,
  reverting: `0x${"22".repeat(20)}`,
  wrong: `0x${"33".repeat(20)}`,
  prices: [`0x${"44".repeat(20)}`],
  noCode: `0x${"55".repeat(20)}`,
} as const;

type FlatCondition = { shapes: Shape[]; rule: FlatRule[] };

const show = ({ shapes, rule }: FlatCondition) =>
  `${showShapes(shapes)} ${showRules(rule)}`;

/** The packed bytes, or the reason for the rejection. */
function sdkPack(condition: Condition): string {
  try {
    return checkAndPack(condition);
  } catch (error) {
    if (!(error instanceof InvalidConditionError)) throw error;
    return error.reason;
  }
}

/** The fields the format has, as `unpack` returns them. */
const stored = ({ shapes, rule }: FlatCondition): FlatCondition => ({
  shapes: shapes.map((s, i) => ({ ...s, parent: i === 0 ? 0 : s.parent })),
  rule: rule.map((x, i) => ({
    ...x,
    parent: i === 0 ? 0 : x.parent,
    operands: x.operands.map((o) => ({
      ...o,
      index: o.source <= 2 ? o.index : 0,
      literal: o.source === 3 ? o.literal : "0x",
    })),
  })),
});

function randomCondition(r: Rng): FlatCondition {
  const root = randomRoot(r, 3);
  const shapes = flatten(root);
  const gen = makeGenerator(
    r,
    shapes,
    shapes.map(() => [randomContent(r, root)]),
    { ...ADDRESSES, prices: [...ADDRESSES.prices] },
  );
  const rule = flattenRule(gen.rule(r.int(4)));
  // Fields nothing reads: the packed format does not have them
  shapes[0].parent = r.int(3);
  rule[0].parent = r.int(3);
  for (const { operands } of rule) {
    for (const operand of operands) {
      if (operand.source > 2 && r.next() < 0.2) operand.index = r.int(9);
      if (operand.source !== 3 && r.next() < 0.2) operand.literal = r.bytes(2);
    }
  }
  return { shapes, rule };
}

function mutate(r: Rng, { shapes, rule }: FlatCondition): FlatCondition {
  const copy = shapes.map((s) => ({ ...s }));
  const shape = r.pick(copy);
  const at = r.int(copy.length + 1);
  switch (r.int(12)) {
    case 0:
      shape.encoding = r.int(5);
      break;
    case 1:
      shape.parent = r.int(copy.length + 1);
      break;
    case 2:
      copy.splice(at, 1);
      break;
    case 3:
      copy.splice(at, 0, { ...shape });
      break;
    case 4:
      shape.leadingBytes = r.pick([1, 65535, 65536]);
      break;
    case 5:
      return { shapes: [], rule };
    case 6:
      return { shapes: copy, rule: [] };
    case 7: {
      // out of range for the ABI types
      const index = r.int(rule.length);
      const node = { ...rule[index] };
      const bad = r.int(5);
      if (bad === 0) node.parent = 65536;
      if (bad === 1) node.operator = 12 as number;
      if (bad > 1 && node.operands.length > 0) {
        const operand = { ...node.operands[0] };
        if (bad === 2) operand.source = 7 as number;
        if (bad === 3) operand.i = 3 as number;
        if (bad === 4) operand.index = 65536;
        node.operands = [operand, ...node.operands.slice(1)];
      }
      return {
        shapes: copy,
        rule: rule.map((x, i) => (i === index ? node : x)),
      };
    }
    default:
      return { shapes: copy, rule: mutateRule(r, rule, shapes.length) };
  }
  return { shapes: copy, rule };
}

/** One change to valid bytes, biased to the header and the entries. */
function corrupt(r: Rng, packed: Hex): Hex {
  const bytes = Buffer.from(packed.slice(2), "hex");
  const at = r.next() < 0.3 ? r.int(8) : r.int(bytes.length);
  switch (r.int(6)) {
    case 0:
      return `0x${bytes.subarray(0, at).toString("hex")}`;
    case 1:
      return `${packed}${r.bytes(1 + r.int(3)).slice(2)}`;
    case 2:
      return `0x${Buffer.concat([bytes.subarray(0, at), bytes.subarray(at + 1)]).toString("hex")}`;
    case 3:
      bytes[at] = r.int(256);
      break;
    case 4:
      bytes[at] = r.pick([0, 1, 255]);
      break;
    default:
      bytes[at] ^= 1 << r.int(8);
  }
  return `0x${bytes.toString("hex")}`;
}

describe(
  "SDK: checkAndPack, unpack, isValidPacked",
  { skip: !lean },
  async () => {
    const connection = await network.create();
    const evaluator = await connection.viem.deployContract("EvaluatorNext");
    after(async () => {
      lean?.close();
      await connection.close();
    });

    /** `Evaluator.pack`, or the reason for the rejection. */
    async function contractPack(condition: FlatCondition): Promise<string> {
      try {
        return await evaluator.read.pack([condition]);
      } catch (error) {
        switch (extractRevertData(error)) {
          case toFunctionSelector("IllFormedShape()"):
            return "shape";
          case toFunctionSelector("IllFormedRule()"):
            return "rule";
          // ABI decoding: an enum value that does not exist
          case "0x":
            return "input";
        }
        // ABI encoding: a number that does not fit
        if (
          error instanceof BaseError &&
          error.walk((e) => e instanceof IntegerOutOfRangeError)
        ) {
          return "input";
        }
        throw error;
      }
    }

    for (let seed = 1; seed <= SEEDS; seed++) {
      it(
        `agrees with Lean and Evaluator.pack (seed ${seed})`,
        { timeout: TIMEOUT },
        async () => {
          const r = rng(seed * 7919);
          const outcomes: Record<string, number> = {};
          let corrupted = 0;
          let corruptedValid = 0;
          for (let n = 0; n < CASES; n++) {
            const valid = randomCondition(r);
            for (const condition of [
              valid,
              mutate(r, valid),
              mutate(r, valid),
            ]) {
              const context = show(condition);
              const got = sdkPack(condition);
              const accepted = got.startsWith("0x");
              assert.equal(got, await contractPack(condition), context);
              assert.equal(
                accepted ? got : "none",
                await lean!.query(`cp ${context}`),
                context,
              );
              const outcome = accepted ? "packed" : got;
              outcomes[outcome] = (outcomes[outcome] ?? 0) + 1;
              if (!accepted) continue;

              const packed: Hex = `0x${got.slice(2)}`;
              assert.deepEqual(unpack(packed), stored(condition), context);
              assert.equal(
                await lean!.query(`up ${packed}`),
                show(stored(condition)),
              );

              for (let k = 0; k < 4; k++) {
                const bytes = corrupt(r, packed);
                const want = await lean!.query(`up ${bytes}`);
                assert.equal(isValidPacked(bytes), want !== "none", bytes);
                corrupted++;
                if (want === "none") continue;
                corruptedValid++;
                const condition = unpack(bytes);
                assert.equal(
                  `${showShapes([...condition.shapes])} ${showRules(
                    condition.rule.map((x) => ({
                      ...x,
                      operands: [...x.operands],
                    })),
                  )}`,
                  want,
                );
                assert.equal(checkAndPack(condition), bytes);
              }
            }
          }
          console.log(
            `seed ${seed}:`,
            outcomes,
            `${corrupted} corrupted buffers, ${corruptedValid} still valid`,
          );
        },
      );
    }

    // Too large for the Lean driver: against the contract alone
    it(
      "agrees with Evaluator.pack at the size limits",
      { timeout: TIMEOUT },
      async () => {
        const literal = (bytes: number) => ({
          source: 3,
          i: 0,
          index: 0,
          literal: `0x${"ab".repeat(bytes)}` as Hex,
        });
        const word = { source: 3, i: 1, index: 0, literal: "0x01" as Hex };
        const opaque = [
          { parent: 0, encoding: Encoding.Buffer, leadingBytes: 0 },
        ];
        const equal = (left: number, right: number): FlatCondition => ({
          shapes: opaque,
          rule: [
            {
              parent: 0,
              operator: 0,
              operands: [literal(left), literal(right)],
            },
          ],
        });
        const call = (args: number): FlatCondition => ({
          shapes: opaque,
          rule: [
            {
              parent: 0,
              operator: 9,
              operands: [
                word,
                literal(4),
                ...Array.from({ length: args }, () => word),
              ],
            },
            { parent: 0, operator: 0, operands: [word, word] },
          ],
        });
        const arrays = (count: number): FlatCondition => ({
          shapes: [
            ...opaque,
            { parent: 0, encoding: Encoding.Tuple, leadingBytes: 0 },
            ...Array.from({ length: count }, () => ({
              parent: 1,
              encoding: Encoding.Array,
              leadingBytes: 0,
            })),
            ...Array.from({ length: count }, (_, i) => ({
              parent: 2 + i,
              encoding: Encoding.Word,
              leadingBytes: 0,
            })),
          ],
          rule: [{ parent: 0, operator: 0, operands: [word, word] }],
        });
        const cases: [string, FlatCondition, boolean][] = [
          ["literal of 65535 bytes", equal(1, 65535), true],
          ["literal of 65536 bytes", equal(1, 65536), false],
          ["literal at offset 65535", equal(65533, 1), true],
          ["literal at offset 65536", equal(65534, 1), false],
          ["255 operands", call(253), true],
          ["256 operands", call(254), false],
          ["256 Arrays", arrays(256), true],
          ["257 Arrays", arrays(257), false],
        ];
        for (const [name, condition, accepted] of cases) {
          const got = sdkPack(condition);
          assert.equal(got.startsWith("0x"), accepted, name);
          assert.ok(got === (await contractPack(condition)), name);
          if (got.startsWith("0x"))
            assert.ok(isValidPacked(`0x${got.slice(2)}`));
        }
      },
    );
  },
);
