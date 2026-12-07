import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { toFunctionSelector, type Address, type Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, flattenCondition, setup, w32 } from "../helpers.ts";
import {
  Interpretation,
  Operator,
  Source,
  and,
  eq,
  from,
  gt,
  int,
  len,
  ret,
  slice,
  some,
  staticcall,
  to,
  uint,
  value,
  withinAllowance,
  withinRatio,
} from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { evaluator, core, storeScopeConfig, evaluate } = await setup(connection);
const callTarget = await viem.deployContract("MockCallTarget");
const SEL_CONSTANT = toFunctionSelector("function constantWord()");
const SEL_ECHO_UINT = toFunctionSelector("function echoUint(uint256)");
const SEL_ECHO_INT = toFunctionSelector("function echoInt(int256)");
const SEL_MULTI_WORDS = toFunctionSelector(
  "function multiWords(uint256,uint256,uint256)",
);

describe("Operands - packed form", () => {
  after(async () => {
    await connection.close();
  });

  it("a rule mixing all seven sources evaluates as written", async () => {
    const currentAvatar = await core.read.avatar();
    const dest: Address = "0x000000000000000000000000000000000000cafe";
    const root = capture();
    const recipient = capture();
    const amount = capture();
    const shape = calldata(
      { as: root },
      tuple(word({ as: recipient }), word({ as: amount })),
    );
    const scopeConfig = await storeScopeConfig({
      shape,
      rule: and(
        eq(len(root), 4 + 64),
        eq(recipient, from),
        gt(amount, 100n),
        eq(amount, value),
        staticcall(
          callTarget.address,
          SEL_ECHO_UINT,
          [uint(to)],
          eq(ret(0), to),
        ),
      ),
    });
    const fn = "function fn(address,uint256)";
    assert.equal(
      await evaluate(scopeConfig, call(fn, [currentAvatar, 250n]), {
        to: dest,
        value: 250n,
      }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, [currentAvatar, 250n]), {
        to: dest,
        value: 249n,
      }),
      Status.NotEqual,
    );
  });

  it("an empty literal survives packing (eq against an empty buffer)", async () => {
    const payload = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(buffer({ as: payload }))),
      rule: eq(payload, "0x"),
    });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(bytes)", ["0x"])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call("function fn(bytes)", ["0x00"])),
      Status.NotEqual,
    );
  });

  it("a 1-byte and a >255-byte literal survive packing, and a 65535-byte literal packs", async () => {
    const payload = capture();
    const shape = calldata(tuple(buffer({ as: payload })));

    const oneByte = await storeScopeConfig({
      shape,
      rule: eq(payload, "0xab"),
    });
    assert.equal(
      await evaluate(oneByte, call("function fn(bytes)", ["0xab"])),
      Status.Ok,
    );

    // >255 bytes exercises both bytes of the 16-bit literal length field
    const longLiteral = `0x${"cd".repeat(300)}` as Hex;
    const longScope = await storeScopeConfig({
      shape,
      rule: eq(payload, longLiteral),
    });
    assert.equal(
      await evaluate(longScope, call("function fn(bytes)", [longLiteral])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(
        longScope,
        call("function fn(bytes)", [`0x${"cd".repeat(299)}ce`]),
      ),
      Status.NotEqual,
    );

    // 65535 bytes is the max 16-bit literal length (exceeds EIP-170 deploy limit, so verify pack)
    const maxLiteral = `0x${"ef".repeat(65535)}` as Hex;
    const packed = await evaluator.read.pack([
      flattenCondition({ shape, rule: eq(payload, maxLiteral) }),
    ]);
    assert.ok(packed.length > 65535 * 2);
  });

  it("operands after a long literal are read at the right offset", async () => {
    const payload = capture();
    const longLiteral = `0x${"aa".repeat(300)}` as Hex;
    // Long literal is operands[0], capture is operands[1]
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(buffer({ as: payload }))),
      rule: eq(longLiteral, payload),
    });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(bytes)", [longLiteral])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call("function fn(bytes)", ["0xaa"])),
      Status.NotEqual,
    );
  });

  it("sibling rules after a rule with literals are read at the right offset", async () => {
    const first = capture();
    const second = capture();
    const third = capture();
    const longLiteral = `0x${"11".repeat(300)}` as Hex;
    const shape = calldata(
      tuple(buffer({ as: first }), word({ as: second }), buffer({ as: third })),
    );
    const scopeConfig = await storeScopeConfig({
      shape,
      rule: and(
        eq(first, longLiteral),
        gt(second, 50n),
        eq(third, "0xdeadbeef"),
      ),
    });
    const fn = "function fn(bytes,uint256,bytes)";
    assert.equal(
      await evaluate(scopeConfig, call(fn, [longLiteral, 51n, "0xdeadbeef"])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, [longLiteral, 51n, "0xdeadbeee"])),
      Status.NotEqual,
    );
  });

  it("Some with 1 and 2 array operands evaluates, and 255 operands packs", async () => {
    const xs = capture();
    const x = capture();
    const ys = capture();
    const y = capture();

    const oneArr = await storeScopeConfig({
      shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
      rule: some(xs, eq(x, w32(5))),
    });
    assert.equal(
      await evaluate(oneArr, call("function fn(uint256[])", [[1n, 5n]])),
      Status.Ok,
    );

    const twoArrs = await storeScopeConfig({
      shape: calldata(
        tuple(
          array({ as: xs }, word({ as: x })),
          array({ as: ys }, word({ as: y })),
        ),
      ),
      rule: some([xs, ys], eq(x, y)),
    });
    assert.equal(
      await evaluate(
        twoArrs,
        call("function fn(uint256[],uint256[])", [
          [1n, 5n],
          [2n, 5n],
        ]),
      ),
      Status.Ok,
    );

    // 255 operands is the max 8-bit operandCount
    // Shapes, breadth-first: 0 Buffer, 1 Tuple, 2 xs, 3 x
    const flat = flattenCondition({
      shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
      rule: some(xs, eq(x, w32(1))),
    });
    flat.rule[0].operands = Array.from({ length: 255 }, () => ({
      source: Source.Calldata,
      i: Interpretation.Raw,
      index: 2,
      literal: "0x" as Hex,
    }));
    const packed = await evaluator.read.pack([flat]);
    assert.ok(packed.length > 255 * 2);
  });

  it("pack reverts with IllFormedRule for a 65536-byte literal or 256 operands", async () => {
    const payload = capture();
    const shape = calldata(tuple(buffer({ as: payload })));

    const tooLong = `0x${"ab".repeat(65536)}` as Hex;
    await viem.assertions.revertWithCustomError(
      evaluator.read.pack([
        flattenCondition({ shape, rule: eq(payload, tooLong) }),
      ]),
      evaluator,
      "IllFormedRule",
    );

    const flat = flattenCondition({ shape, rule: eq(payload, "0x") });
    flat.rule[0] = {
      parent: 0,
      operator: Operator.Some,
      operands: Array.from({ length: 256 }, () => ({
        source: Source.Calldata,
        i: Interpretation.Raw,
        index: 2,
        literal: "0x" as Hex,
      })),
    };
    await viem.assertions.revertWithCustomError(
      evaluator.read.pack([flat]),
      evaluator,
      "IllFormedRule",
    );
  });

  it("Slice with 2 and with 3 operands (literal and capture bounds) evaluates as written, and rules after it are read at the right offset", async () => {
    const payload = capture();
    const startCap = capture();
    const endCap = capture();
    const tailWord = capture();
    const shape = calldata(
      tuple(
        buffer({ as: payload }),
        word({ as: startCap }),
        word({ as: endCap }),
        word({ as: tailWord }),
      ),
    );
    const scopeConfig = await storeScopeConfig({
      shape,
      rule: and(
        slice(payload, 2, eq(payload, "0xdeadbeef")),
        slice(payload, startCap, endCap, eq(payload, "0xdead")),
        eq(tailWord, w32(99)),
      ),
    });
    const fn = "function fn(bytes,uint256,uint256,uint256)";
    assert.equal(
      await evaluate(scopeConfig, call(fn, ["0x1122deadbeef", 2n, 4n, 99n])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, ["0x1122deadbeef", 2n, 4n, 100n])),
      Status.NotEqual,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, ["0x1122deadbeef", 3n, 5n, 99n])),
      Status.NotEqual,
    );
  });

  it("packs and unpacks Raw, Uint and Int across all six sources", async () => {
    const currentAvatar = await core.read.avatar();
    const dest: Address = "0x000000000000000000000000000000000000cafe";
    const rawAddr = capture();
    const signedBuf = capture();
    const shape = calldata(
      tuple(buffer({ as: rawAddr }), buffer({ as: signedBuf })),
    );
    const scopeConfig = await storeScopeConfig({
      shape,
      rule: and(
        eq(uint(rawAddr), uint(from)),
        eq(uint(from), uint(rawAddr)),
        eq(int(signedBuf), int("0xff")),
        eq(int("0xff"), int(signedBuf)),
        gt(int(value), int(signedBuf)),
        gt(uint(value), 0n),
        gt(int(to), int(signedBuf)),
        eq(uint(to), uint(dest)),
        eq(rawAddr, currentAvatar),
        staticcall(
          callTarget.address,
          SEL_ECHO_INT,
          [int(-5n)],
          and(
            eq(
              ret(0),
              "0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb",
            ),
            eq(int(ret(0)), -5n),
            gt(uint(ret(0)), 0n),
          ),
        ),
      ),
    });
    const fn = "function fn(bytes,bytes)";
    assert.equal(
      await evaluate(scopeConfig, call(fn, [currentAvatar, "0xffff"]), {
        to: dest,
        value: 1n,
      }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, [currentAvatar, "0x01"]), {
        to: dest,
        value: 1n,
      }),
      Status.NotEqual,
    );
  });

  it("a ReturnData operand keeps its word index, and operands after it are read at the right offset", async () => {
    const x = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(word({ as: x }))),
      rule: staticcall(
        callTarget.address,
        SEL_MULTI_WORDS,
        [uint(10n), uint(20n), uint(30n)],
        and(eq(ret(2), x), eq(ret(1), w32(20)), eq(ret(0), w32(10))),
      ),
    });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(uint256)", [30n])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call("function fn(uint256)", [20n])),
      Status.NotEqual,
    );
  });

  it("From, To and Value take no extra bytes, and operands after them are read at the right offset", async () => {
    const currentAvatar = await core.read.avatar();
    const dest: Address = "0x000000000000000000000000000000000000babe";
    const a = capture();
    const b = capture();
    const c = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(word({ as: a }), word({ as: b }), word({ as: c }))),
      rule: and(eq(from, a), eq(to, b), eq(value, c)),
    });
    const fn = "function fn(address,address,uint256)";
    assert.equal(
      await evaluate(scopeConfig, call(fn, [currentAvatar, dest, 123n]), {
        to: dest,
        value: 123n,
      }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, [currentAvatar, dest, 124n]), {
        to: dest,
        value: 123n,
      }),
      Status.NotEqual,
    );
  });

  it("Call with 2 and with 3+ operands evaluates as written, and rules after it are read at the right offset", async () => {
    const x = capture();
    const tailWord = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(word({ as: x }), word({ as: tailWord }))),
      rule: and(
        staticcall(callTarget.address, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
        staticcall(
          callTarget.address,
          SEL_MULTI_WORDS,
          [uint(x), uint(2n), uint(3n)],
          and(eq(uint(ret(0)), 7n), eq(uint(ret(2)), 3n)),
        ),
        eq(tailWord, w32(99)),
      ),
    });
    const fn = "function fn(uint256,uint256)";
    assert.equal(await evaluate(scopeConfig, call(fn, [7n, 99n])), Status.Ok);
    assert.equal(
      await evaluate(scopeConfig, call(fn, [7n, 100n])),
      Status.NotEqual,
    );
  });

  it("a Calldata operand is packed with the index of its shape", async () => {
    // header (6 bytes) | shapes (5 each) | rule nodes (4 each) | operands (3 each)
    const operand = (packed: Hex, shapes: number, n: number) => {
      const start = 2 + (6 + shapes * 5 + 1 * 4 + n * 3) * 2;
      return packed.slice(start, start + 6);
    };

    // Shapes, breadth-first: 0 Buffer, 1 Tuple, 2 a, 3 b, 4 c
    const a = capture();
    const b = capture();
    const c = capture();
    const packed = await evaluator.read.pack([
      flattenCondition({
        shape: calldata(
          tuple(word({ as: a }), word({ as: b }), word({ as: c })),
        ),
        rule: eq(c, w32(1)),
      }),
    ]);
    // Header: shapeCount (2), ruleNodeCount (2), operandCount (2)
    assert.equal(packed.slice(2, 14), "000500010002");
    // source Calldata, Raw, shape 4
    assert.equal(operand(packed, 5, 0), "000004");
    // source Literal, Raw, no index
    assert.equal(operand(packed, 5, 1), "300000");

    // Shapes, breadth-first: 0 Buffer, 1 Tuple, 2 Word, 3 xs, 4 its element
    const xs = capture();
    const packedLength = await evaluator.read.pack([
      flattenCondition({
        shape: calldata(tuple(word(), array({ as: xs }, word()))),
        rule: eq(len(xs), 2),
      }),
    ]);
    // source Length, Uint, shape 3
    assert.equal(operand(packedLength, 5, 0), "110003");
    // source Literal, Uint, no index
    assert.equal(operand(packedLength, 5, 1), "310000");
  });

  it("a shape past index 255 is read by its operand", async () => {
    // 300 words: the last one is shape 301, beyond one byte
    const last = capture();
    const words = Array.from({ length: 299 }, () => word());
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(word(), ...words.slice(1), word({ as: last }))),
      rule: eq(last, w32(7)),
    });
    const args = (tail: bigint) =>
      `0x00000000${"00".repeat(32 * 299)}${w32(tail).slice(2)}` as Hex;
    assert.equal(await evaluate(scopeConfig, args(7n)), Status.Ok);
    assert.equal(await evaluate(scopeConfig, args(8n)), Status.NotEqual);
  });

  it("WithinRatio with 4, 6, and 10 operands evaluates as written, and rules after it are read at the right offset", async () => {
    const adapter = await viem.deployContract("MockPricingParameterized");
    await adapter.write.setPrice(["0xaa", 2n * 10n ** 18n]);

    const a = capture();
    const b = capture();
    const c = capture();
    const tailWord = capture();
    const shape = calldata(
      tuple(
        word({ as: a }),
        word({ as: b }),
        word({ as: c }),
        word({ as: tailWord }),
      ),
    );
    const scopeConfig = await storeScopeConfig({
      shape,
      rule: and(
        withinRatio(a, b, { minBps: 9000, maxBps: 11000 }),
        withinRatio(a, c, {
          minBps: 9000,
          maxBps: 11000,
          refDecimals: 6,
          relDecimals: 18,
        }),
        withinRatio(a, c, {
          minBps: 19000,
          maxBps: 21000,
          refDecimals: 6,
          relDecimals: 18,
          relAdapter: adapter.address,
          relParams: "0xaa",
        }),
        eq(tailWord, w32(99)),
      ),
    });

    const fn = "function fn(uint256,uint256,uint256,uint256)";
    // a = 1000 (6 dec), b = 1000 (100% of a), c = 1000e12 (100% unpriced, 200% with rel price 2e18)
    assert.equal(
      await evaluate(
        scopeConfig,
        call(fn, [1000n, 1000n, 1000n * 10n ** 12n, 99n]),
      ),
      Status.Ok,
    );
    // Trailing rule fails -> proves offset after 4, 6, and 10 operand WithinRatio rules is right
    assert.equal(
      await evaluate(
        scopeConfig,
        call(fn, [1000n, 1000n, 1000n * 10n ** 12n, 100n]),
      ),
      Status.NotEqual,
    );
    // 10-operand rule fails when rel exceeds maxBps
    assert.equal(
      await evaluate(
        scopeConfig,
        call(fn, [1000n, 1000n, 1100n * 10n ** 12n, 99n]),
      ),
      Status.RatioAboveMax,
    );
  });

  it("WithinAllowance with 2, 4, and 6 operands evaluates as written, and rules after it are read at the right offset", async () => {
    const adapter = await viem.deployContract("MockPricingParameterized");
    await adapter.write.setPrice(["0xbb", 2n * 10n ** 18n]);

    const key2 = w32(101);
    const key4 = w32(102);
    const key6 = w32(103);
    await core.write.setAllowance([key2, 1000n, 10n]);
    await core.write.setAllowance([key4, 1000n * 10n ** 6n, 20n]);
    await core.write.setAllowance([key6, 2000n * 10n ** 6n, 30n]);

    const a = capture();
    const b = capture();
    const c = capture();
    const tailWord = capture();
    const shape = calldata(
      tuple(
        word({ as: a }),
        word({ as: b }),
        word({ as: c }),
        word({ as: tailWord }),
      ),
    );
    const scopeConfig = await storeScopeConfig({
      shape,
      rule: and(
        withinAllowance(key2, a),
        withinAllowance(key4, b, { balanceDecimals: 6, inputDecimals: 18 }),
        withinAllowance(key6, c, {
          balanceDecimals: 6,
          inputDecimals: 18,
          adapter: adapter.address,
          params: "0xbb",
        }),
        eq(tailWord, w32(77)),
      ),
    });

    const fn = "function fn(uint256,uint256,uint256,uint256)";
    // a = 1000 (<= 1000), b = 1000e18 (-> 1000e6), c = 1000e18 * 2 (-> 2000e6)
    assert.equal(
      await evaluate(
        scopeConfig,
        call(fn, [1000n, 1000n * 10n ** 18n, 1000n * 10n ** 18n, 77n]),
      ),
      Status.Ok,
    );
    // Trailing rule fails -> proves offsets after 2, 4, and 6 operand WithinAllowance rules are right
    assert.equal(
      await evaluate(
        scopeConfig,
        call(fn, [1000n, 1000n * 10n ** 18n, 1000n * 10n ** 18n, 78n]),
      ),
      Status.NotEqual,
    );
    // 6-operand rule fails when priced amount exceeds allowance
    assert.equal(
      await evaluate(
        scopeConfig,
        call(fn, [1000n, 1000n * 10n ** 18n, 1001n * 10n ** 18n, 77n]),
      ),
      Status.AllowanceExceeded,
    );
  });
});
