/**
 * What the SDK does with input `Evaluator.pack` can not be given. The
 * comparison with the contract is `test/formal/sdk.spec.ts`.
 */
import assert from "node:assert/strict";
import { describe, it } from "node:test";

import {
  checkAndPack,
  Encoding,
  Interpretation,
  InvalidConditionError,
  isValidPacked,
  Operator,
  Source,
  unpack,
  type Condition,
  type Hex,
} from "../src/index.ts";

/** `fn(uint256)` with its argument equal to `literal`. */
const condition = (literal: Hex = `0x${"00".repeat(31)}ab`): Condition => ({
  shapes: [
    { parent: 0, encoding: Encoding.Buffer, leadingBytes: 4 },
    { parent: 0, encoding: Encoding.Word, leadingBytes: 0 },
  ],
  rule: [
    {
      parent: 0,
      operator: Operator.Equal,
      operands: [
        {
          source: Source.Calldata,
          i: Interpretation.Uint,
          index: 1,
          literal: "0x",
        },
        { source: Source.Literal, i: Interpretation.Uint, index: 0, literal },
      ],
    },
  ],
});

const rejects = (run: () => unknown, reason: string, index?: number) =>
  assert.throws(run, (error) => {
    assert.ok(error instanceof InvalidConditionError);
    assert.equal(error.reason, reason, error.message);
    assert.equal(error.index, index);
    return true;
  });

describe("SDK", () => {
  it("packs and unpacks a condition", () => {
    const packed = checkAndPack(condition());
    assert.deepEqual(unpack(packed), condition());
    assert.equal(isValidPacked(packed), true);
  });

  it("packs literals in lower case", () => {
    assert.equal(
      checkAndPack(condition("0xAB")),
      checkAndPack(condition("0xab")),
    );
  });

  it("rejects numbers that are not unsigned integers", () => {
    for (const leadingBytes of [-1, 0.5, NaN, Infinity]) {
      const { shapes, rule } = condition();
      rejects(
        () =>
          checkAndPack({
            shapes: [{ ...shapes[0], leadingBytes }, shapes[1]],
            rule,
          }),
        "input",
      );
    }
  });

  it("rejects literals that are not hex byte strings", () => {
    for (const literal of ["0xabc", "0xzz", "0x\n"] as const) {
      rejects(() => checkAndPack(condition(literal)), "input");
    }
  });

  it("names the entry at fault", () => {
    const { shapes, rule } = condition();
    rejects(
      () =>
        checkAndPack({
          shapes: [shapes[0], { ...shapes[1], encoding: Encoding.Array }],
          rule,
        }),
      "shape",
      1,
    );
    rejects(
      () =>
        checkAndPack({
          shapes,
          rule: [{ ...rule[0], operands: rule[0].operands.slice(1) }],
        }),
      "rule",
      0,
    );
  });

  it("rejects bytes that are not packed conditions", () => {
    const packed = checkAndPack(condition());
    const setByte = (offset: number, byte: string): Hex =>
      `0x${packed.slice(2, 2 + 2 * offset)}${byte}${packed.slice(4 + 2 * offset)}`;
    const others: Hex[] = [
      // Readable, but the condition is invalid: no such encoding, an Array
      // without a child, no such operator
      setByte(8, "0f"),
      setByte(17, "03"),
      setByte(26, "ff"),
      "0x",
      "0x00",
      `0x00${packed.slice(2)}`,
      `${packed}00`,
      `0x02${packed.slice(4)}`,
      // Declares the largest sections, with nothing in them
      `0x01ffffffffffff00`,
      `0x${"ff".repeat(24_000)}`,
      `0x01${"ff".repeat(24_000)}`,
    ];
    for (const bytes of others) {
      assert.equal(isValidPacked(bytes), false);
      rejects(() => unpack(bytes), "packed");
    }
  });
});
