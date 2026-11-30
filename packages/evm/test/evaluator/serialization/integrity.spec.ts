/**
 * Integrity at scale: trees larger than any single rule needs, accepted
 * through `Evaluator.pack`.
 *
 * The rules themselves are covered by `integrity-cases.spec.ts`, which runs
 * the cases of `specs/integrity.cases.ts`.
 */
import { after, before, describe, it } from "node:test";
import { network } from "../../network.ts";
import type { Hex } from "viem";

import { createSetup, type EvaluatorContract } from "../../setup.ts";
import {
  Encoding as E,
  Operator as O,
  type ConditionFlat,
} from "../../utils.ts";

const connection = await network.create();
const { deployEvaluator } = createSetup(connection);

type N = { paramType: E; operator: O; compValue: Hex; children: N[] };

const node = (paramType: E, operator: O, ...children: N[]): N => ({
  paramType,
  operator,
  compValue: "0x",
  children,
});

/** A word and a `bytes` parameter, unchecked. */
const S = node(E.Static, O.Pass);
const D = node(E.Dynamic, O.Pass);
const call = (...children: N[]) => node(E.AbiEncoded, O.Matches, ...children);
const tuple = (...children: N[]) => node(E.Tuple, O.Matches, ...children);

function flatten(root: N): ConditionFlat[] {
  const flat: ConditionFlat[] = [];
  const queue = [{ n: root, parent: 0 }];
  for (let i = 0; i < queue.length; i++) {
    const { n, parent } = queue[i];
    flat.push({
      parent,
      paramType: n.paramType,
      operator: n.operator,
      compValue: n.compValue,
    });
    for (const child of n.children) queue.push({ n: child, parent: i });
  }
  return flat;
}

describe("Integrity at scale", () => {
  let evaluator: EvaluatorContract;

  before(async () => {
    evaluator = await deployEvaluator();
  });

  after(async () => {
    await connection.close();
  });

  const accepts = (name: string, tree: N) =>
    it(`accepts ${name}`, async () => {
      await evaluator.read.pack([flatten(tree)]);
    });

  const nested = (depth: number): N =>
    depth === 0 ? D : tuple(nested(depth - 1));
  const binary = (depth: number): N =>
    depth === 0 ? D : tuple(binary(depth - 1), binary(depth - 1));

  accepts("16 nested tuples", call(nested(16)));
  accepts("a binary tree of 64 nodes", call(binary(5)));
  accepts(
    "a call with 100 parameters",
    call(...Array.from({ length: 100 }, () => S)),
  );
});
