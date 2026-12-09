import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { maxInt256, maxUint256, minInt256 } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup } from "../helpers.ts";
import {
  abs,
  add,
  divUp,
  eq,
  gt,
  int,
  mul,
  or,
  sub,
  uint,
  type Body,
  type OperandInput,
  type Rule,
} from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const FN_ONE = "function fn(uint256)";
const FN_THREE = "function fn(uint256, uint256, uint256)";
const FN_SIGNED = "function fn(int256, uint256)";
const FN_BYTES = "function fn(bytes)";

type Binary = (a: OperandInput, b: OperandInput, body: Body) => Rule;

const binaries: [string, Binary][] = [
  ["Add", add],
  ["Sub", sub],
  ["Mul", mul],
  ["DivUp", divUp],
];

/** `fn(a, b, expected)`: passes when `operator(a, b)` equals `expected`. */
const equals = (operator: Binary) => {
  const a = capture();
  const b = capture();
  const expected = capture();
  return storeScopeConfig({
    shape: calldata(
      tuple(word({ as: a }), word({ as: b }), word({ as: expected })),
    ),
    rule: operator(a, b, (result) => eq(result, uint(expected))),
  });
};

describe("Operators - Add, Sub, Mul, DivUp, Abs", () => {
  after(async () => {
    await connection.close();
  });

  describe("Add", () => {
    it("binds a + b", async () => {
      const cfg = await equals(add);

      for (const [a, b, sum] of [
        [0n, 0n, 0n],
        [1n, 2n, 3n],
        [maxUint256 - 1n, 1n, maxUint256],
      ]) {
        assert.equal(
          await evaluate(cfg, call(FN_THREE, [a, b, sum])),
          Status.Ok,
        );
      }
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [1n, 2n, 4n])),
        Status.NotEqual,
      );
    });

    it("ValueOutOfRange on overflow", async () => {
      const cfg = await equals(add);
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [maxUint256, 1n, 0n])),
        Status.ValueOutOfRange,
      );
    });
  });

  describe("Sub", () => {
    type Wrap = typeof uint | typeof int;
    const type = (wrap: Wrap) => (wrap === int ? "int256" : "uint256");

    /**
     * `fn(a, b, expected)`: passes when `a - b` equals `expected`, with
     * `a` and `b` read as `left` and `right` say.
     */
    const subtract = async (left: Wrap, right: Wrap) => {
      // Signed when both operands are
      const result = left === int && right === int ? int : uint;
      const a = capture();
      const b = capture();
      const expected = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(
          tuple(word({ as: a }), word({ as: b }), word({ as: expected })),
        ),
        rule: sub(left(a), right(b), (difference) =>
          eq(difference, result(expected)),
        ),
      });
      const fn = `function fn(${type(left)}, ${type(right)}, ${type(result)})`;
      return (x: bigint, y: bigint, difference = 0n) =>
        evaluate(cfg, call(fn, [x, y, difference]));
    };

    it("Uint - Uint binds an unsigned a - b, ValueOutOfRange below zero", async () => {
      const run = await subtract(uint, uint);

      for (const [a, b, difference] of [
        [5n, 3n, 2n],
        [3n, 3n, 0n],
        [maxUint256, 0n, maxUint256],
        [maxUint256, maxUint256, 0n],
      ]) {
        assert.equal(await run(a, b, difference), Status.Ok, `${a} - ${b}`);
      }
      assert.equal(await run(5n, 3n, 3n), Status.NotEqual);

      for (const [a, b] of [
        [3n, 5n],
        [0n, 1n],
        [0n, maxUint256],
      ]) {
        assert.equal(await run(a, b), Status.ValueOutOfRange, `${a} - ${b}`);
      }
    });

    it("Int - Int binds a signed a - b, ValueOutOfRange outside int256", async () => {
      const run = await subtract(int, int);

      for (const [a, b, difference] of [
        [5n, 3n, 2n],
        [3n, 5n, -2n],
        [-5n, -3n, -2n],
        [-3n, -5n, 2n],
        [0n, 0n, 0n],
        [maxInt256, maxInt256, 0n],
        [minInt256, minInt256, 0n],
        [-1n, maxInt256, minInt256],
        [minInt256, -1n, minInt256 + 1n],
      ]) {
        assert.equal(await run(a, b, difference), Status.Ok, `${a} - ${b}`);
      }
      assert.equal(await run(3n, 5n, 2n), Status.NotEqual);

      for (const [a, b] of [
        [minInt256, 1n],
        [-2n, maxInt256],
        [maxInt256, -1n],
        [0n, minInt256],
      ]) {
        assert.equal(await run(a, b), Status.ValueOutOfRange, `${a} - ${b}`);
      }
    });

    it("Uint - Int binds an unsigned a - b, ValueOutOfRange below zero or above uint256", async () => {
      const run = await subtract(uint, int);

      for (const [a, b, difference] of [
        [5n, 3n, 2n],
        [5n, -3n, 8n],
        [0n, -1n, 1n],
        [maxUint256, 0n, maxUint256],
        [2n ** 255n - 1n, minInt256, maxUint256],
      ]) {
        assert.equal(await run(a, b, difference), Status.Ok, `${a} - ${b}`);
      }

      for (const [a, b] of [
        [3n, 5n],
        [0n, 1n],
        [maxUint256, -1n],
        [2n ** 255n, minInt256],
      ]) {
        assert.equal(await run(a, b), Status.ValueOutOfRange, `${a} - ${b}`);
      }
    });

    it("Int - Uint binds an unsigned a - b, ValueOutOfRange below zero", async () => {
      const run = await subtract(int, uint);

      for (const [a, b, difference] of [
        [5n, 3n, 2n],
        [3n, 3n, 0n],
        [maxInt256, 0n, maxInt256],
      ]) {
        assert.equal(await run(a, b, difference), Status.Ok, `${a} - ${b}`);
      }

      for (const [a, b] of [
        [3n, 5n],
        [-1n, 0n],
        [minInt256, 0n],
        [-1n, maxUint256],
        [5n, maxUint256],
      ]) {
        assert.equal(await run(a, b), Status.ValueOutOfRange, `${a} - ${b}`);
      }
    });

    it("a result that does not fit fails the rule, and a passing sibling in an Or wins", async () => {
      const a = capture();
      const b = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }), word({ as: b }), word())),
        rule: or(
          sub(a, b, (difference) => gt(difference, 10n)),
          eq(uint(b), 42n),
        ),
      });

      assert.equal(
        await evaluate(cfg, call(FN_THREE, [50n, 20n, 0n])),
        Status.Ok,
      );
      // 20 - 42 does not fit: the other branch passes
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [20n, 42n, 0n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [20n, 43n, 0n])),
        Status.OrViolation,
      );
    });
  });

  describe("Mul", () => {
    it("binds a × b", async () => {
      const cfg = await equals(mul);

      for (const [a, b, product] of [
        [0n, 7n, 0n],
        [3n, 4n, 12n],
        [2n ** 128n, 2n ** 127n, 2n ** 255n],
      ]) {
        assert.equal(
          await evaluate(cfg, call(FN_THREE, [a, b, product])),
          Status.Ok,
        );
      }
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [3n, 4n, 13n])),
        Status.NotEqual,
      );
    });

    it("ValueOutOfRange on overflow", async () => {
      const cfg = await equals(mul);
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [2n ** 128n, 2n ** 128n, 0n])),
        Status.ValueOutOfRange,
      );
    });
  });

  describe("DivUp", () => {
    it("binds a / b, rounded up", async () => {
      const cfg = await equals(divUp);

      for (const [a, b, quotient] of [
        [0n, 5n, 0n],
        [1n, 5n, 1n],
        [10n, 5n, 2n],
        [11n, 5n, 3n],
        [maxUint256, 1n, maxUint256],
        [maxUint256, maxUint256, 1n],
        [maxUint256, 2n, 2n ** 255n],
      ]) {
        assert.equal(
          await evaluate(cfg, call(FN_THREE, [a, b, quotient])),
          Status.Ok,
        );
      }
      // 11 / 5 is not rounded down
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [11n, 5n, 2n])),
        Status.NotEqual,
      );
    });

    it("DivisionByZero on a zero divisor, even for a zero dividend", async () => {
      const cfg = await equals(divUp);
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [1n, 0n, 0n])),
        Status.DivisionByZero,
      );
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [0n, 0n, 0n])),
        Status.DivisionByZero,
      );
    });
  });

  describe("Abs", () => {
    it("binds the magnitude of a signed word", async () => {
      const value = capture();
      const expected = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: value }), word({ as: expected }))),
        rule: abs(value, (result) => eq(result, uint(expected))),
      });

      for (const [signed, magnitude] of [
        [0n, 0n],
        [5n, 5n],
        [-5n, 5n],
        [maxInt256, maxInt256],
        [minInt256, 2n ** 255n],
      ]) {
        assert.equal(
          await evaluate(cfg, call(FN_SIGNED, [signed, magnitude])),
          Status.Ok,
        );
      }
      assert.equal(
        await evaluate(cfg, call(FN_SIGNED, [-5n, 6n])),
        Status.NotEqual,
      );
    });

    it("sign-extends an operand shorter than a word", async () => {
      const value = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: value }))),
        rule: abs(value, (result) => eq(result, 1n)),
      });

      // 0xff is -1, 0x01 is 1, 0xfe is -2
      assert.equal(await evaluate(cfg, call(FN_BYTES, ["0xff"])), Status.Ok);
      assert.equal(await evaluate(cfg, call(FN_BYTES, ["0x01"])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_BYTES, ["0xfe"])),
        Status.NotEqual,
      );
    });
  });

  describe("child", () => {
    it("reports the status of the child", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: add(a, 1n, (sum) => gt(sum, 10n)),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [10n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [9n])),
        Status.NotGreaterThan,
      );
    });
  });

  describe("malformed operands", () => {
    it("an operand outside 1..32 bytes is Malformed, in either position", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const empty = call(FN_BYTES, ["0x"]);
      const thirtyThree = call(FN_BYTES, [`0x${"01".repeat(33)}`]);
      const pass: Body = (result) => eq(result, result);

      const cases: [string, Rule][] = [
        ...binaries.flatMap(([name, operator]): [string, Rule][] => [
          [`${name} a`, operator(buf, 1n, pass)],
          [`${name} b`, operator(1n, buf, pass)],
        ]),
        ["Abs", abs(buf, pass)],
      ];

      for (const [label, rule] of cases) {
        const cfg = await storeScopeConfig({ shape, rule });
        assert.equal(
          await evaluate(cfg, call(FN_BYTES, ["0x01"])),
          Status.Ok,
          `${label} (1 byte)`,
        );
        assert.equal(
          await evaluate(cfg, empty),
          Status.Malformed,
          `${label} (0 bytes)`,
        );
        assert.equal(
          await evaluate(cfg, thirtyThree),
          Status.Malformed,
          `${label} (33 bytes)`,
        );
      }
    });

    it("an uncaptured operand is Malformed, and a passing sibling in an Or wins", async () => {
      const missed = capture();
      const present = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word({ as: missed }), word())),
        buffer({ leadingBytes: 4 }, tuple(word({ as: present }))),
      );
      const oneArg = call(FN_ONE, [42n]);
      const pass: Body = (result) => eq(result, result);

      const cases: [string, Rule][] = [
        ...binaries.flatMap(([name, operator]): [string, Rule][] => [
          [`${name} a`, operator(missed, present, pass)],
          [`${name} b`, operator(present, missed, pass)],
        ]),
        ["Abs", abs(missed, pass)],
      ];

      for (const [label, rule] of cases) {
        const cfg = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(cfg, oneArg), Status.Malformed, label);

        const inOr = await storeScopeConfig({
          shape,
          rule: or(rule, eq(uint(present), 42n)),
        });
        assert.equal(await evaluate(inOr, oneArg), Status.Ok, label);
      }
    });
  });

  describe("inside an Or", () => {
    it("a result that does not fit, or a zero divisor, lets a passing sibling win", async () => {
      const a = capture();
      const shape = calldata(tuple(word({ as: a })));
      const fallback = eq(uint(a), maxUint256);

      const overflowing = await storeScopeConfig({
        shape,
        rule: or(
          mul(a, 2n, (product) => gt(product, 0n)),
          fallback,
        ),
      });
      assert.equal(await evaluate(overflowing, call(FN_ONE, [1n])), Status.Ok);
      assert.equal(
        await evaluate(overflowing, call(FN_ONE, [maxUint256])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(overflowing, call(FN_ONE, [maxUint256 - 1n])),
        Status.OrViolation,
      );

      const dividing = await storeScopeConfig({
        shape,
        rule: or(
          divUp(100n, a, (quotient) => gt(quotient, 0n)),
          eq(uint(a), 0n),
        ),
      });
      assert.equal(await evaluate(dividing, call(FN_ONE, [3n])), Status.Ok);
      assert.equal(await evaluate(dividing, call(FN_ONE, [0n])), Status.Ok);
    });
  });
});
