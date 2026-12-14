/**
 * Differential test: `Integrity._shapes` (through `Evaluator.pack`, with a
 * trivially valid rule) against its Lean transcription `shapesOK`
 * (`formal/DecoderFaithfulness/Integrity.lean`), on random flat shape arrays,
 * valid and invalid.
 *
 * Skips unless the Lean driver is built (`cd formal && lake build roles-model`).
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";

import { network } from "../network.ts";
import { Interpretation, Operator, Source } from "../evaluator-next/rule.ts";
import { flatten, randomRoot, rng, type Rng } from "./abi.ts";
import { leanModel } from "./lean.ts";

const SEEDS = Number(process.env.FORMAL_SEEDS ?? 4);
const PER_SEED = Number(process.env.FORMAL_CASES ?? 300);

const connection = await network.create();
const evaluator = await connection.viem.deployContract("EvaluatorNext");

type Flat = { parent: number; encoding: number; leadingBytes: number }[];

/** `Equal(1, 1)` on literals: accepted by `Integrity` for any shapes. */
const RULE = [
  {
    parent: 0,
    operator: Operator.Equal,
    operands: [1, 1].map(() => ({
      source: Source.Literal,
      i: Interpretation.Uint,
      index: 0,
      literal: "0x01" as const,
    })),
  },
];

/** A valid tree, or one with a single field changed, or a random array. */
function randomFlat(r: Rng): Flat {
  if (r.next() < 0.6) {
    const flat: Flat = flatten(randomRoot(r, 3));
    if (r.next() < 0.4) {
      // Append children to a late node: stays breadth-first
      const last = flat[flat.length - 1].parent;
      const parent = last + r.int(flat.length - last);
      for (let k = 1 + r.int(2); k > 0; k--) {
        flat.push({
          parent,
          encoding: r.pick([0, 1, 1, 2, 3]),
          leadingBytes: 0,
        });
      }
    } else if (r.next() < 0.6) {
      const i = r.int(flat.length);
      const field = r.pick(["parent", "encoding", "encoding"] as const);
      flat[i] = {
        ...flat[i],
        [field]: field === "parent" ? r.int(flat.length) : r.int(4),
      };
    }
    return flat;
  }
  return randomArray(r);
}

/** Mostly breadth-first parents, sometimes not; any encodings. */
function randomArray(r: Rng): Flat {
  const n = 1 + r.int(8);
  const out: Flat = [];
  let prev = 0;
  for (let i = 0; i < n; i++) {
    let parent = 0;
    if (i > 0) {
      parent =
        r.next() < 0.9 ? prev + r.int(Math.min(2, i - prev)) : r.int(i + 1);
      prev = Math.max(prev, Math.min(parent, i - 1));
    }
    // Buffer-heavy, as Buffers have the most rules
    const encoding = r.pick([0, 1, 1, 2, 3]);
    out.push({ parent, encoding, leadingBytes: r.pick([0, 4]) });
  }
  return out;
}

async function onChain(shapes: Flat): Promise<string> {
  try {
    await evaluator.read.pack([{ shapes, rule: RULE }]);
    return "1";
  } catch (e) {
    const message = String(e);
    if (!message.includes("IllFormedShape")) throw e;
    return "0";
  }
}

describe("Integrity — Lean transcription", { skip: !leanModel }, () => {
  after(async () => {
    await connection.close();
  });

  for (let seed = 1; seed <= SEEDS; seed++) {
    it(`agrees on random shape arrays (seed ${seed})`, async () => {
      const r = rng(seed * 7919);
      let accepted = 0;
      for (let i = 0; i < PER_SEED; i++) {
        const shapes = randomFlat(r);
        const triples = shapes.map(
          (s) => `${s.encoding} ${s.parent} ${s.leadingBytes}`,
        );
        const expected = await leanModel!.query(
          ["in", shapes.length, ...triples].join(" "),
        );
        assert.equal(await onChain(shapes), expected, JSON.stringify(shapes));
        if (expected === "1") accepted++;
      }
      console.log(`seed ${seed}: ${PER_SEED} arrays, ${accepted} accepted`);
      assert.ok(
        accepted > PER_SEED / 20 && accepted < PER_SEED,
        `accepted ${accepted}`,
      );
    });
  }
});
