import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, maxUint256, numberToHex, pad, zeroAddress } from "viem";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, encode, setup, w32 } from "../helpers.ts";
import { eq, int, uint } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

describe("Operator - Equal", () => {
  after(async () => {
    await connection.close();
  });

  describe("Word", () => {
    const x = capture();
    const shape = calldata(tuple(word({ as: x })));

    it("passes on an equal word", async () => {
      const rule = eq(x, w32(42));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256)", [42n])),
        Status.Ok,
      );
    });

    it("fails with NotEqual on a different word", async () => {
      const rule = eq(x, w32(42));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256)", [43n])),
        Status.NotEqual,
      );
    });

    it("compares addresses, bools and bytes32 as words", async () => {
      const address = "0x00000000000000000000000000000000000000aa";
      let rule = eq(x, pad(address));
      let scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(address)", [address])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(address)", [zeroAddress]),
        ),
        Status.NotEqual,
      );

      rule = eq(x, w32(1));
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bool)", [true])),
        Status.Ok,
      );
      const hash = `0x${"ab".repeat(32)}` as const;

      rule = eq(x, hash);
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes32)", [hash])),
        Status.Ok,
      );
    });
  });

  describe("Tuple", () => {
    it("passes on an equal static tuple", async () => {
      const tup = capture();
      const shape = calldata(tuple(tuple({ as: tup }, word(), word())));
      const rule = eq(tup, encode("(uint256,uint256)", [1n, 2n]));
      const fn = "function fn((uint256,uint256))";
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n]])),
        Status.Ok,
      );
    });

    it("passes on an equal dynamic tuple", async () => {
      const tup = capture();
      const shape = calldata(tuple(tuple({ as: tup }, word(), buffer())));
      const rule = eq(tup, encode("(uint256,bytes)", [1n, "0xdeadbeef"]));
      const fn = "function fn((uint256,bytes))";
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, "0xdeadbeef"]])),
        Status.Ok,
      );
    });

    it("fails on one differing field", async () => {
      const tup = capture();
      const shape = calldata(tuple(tuple({ as: tup }, word(), buffer())));
      const rule = eq(tup, encode("(uint256,bytes)", [1n, "0xdeadbeef"]));
      const fn = "function fn((uint256,bytes))";
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[2n, "0xdeadbeef"]])),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, "0xdeadbeee"]])),
        Status.NotEqual,
      );
    });
  });

  describe("Array", () => {
    const fn = "function fn(uint256[])";

    it("passes on an equal array of words", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, word())));
      const rule = eq(xs, encode("uint256[]", [1n, 2n]));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n]])),
        Status.Ok,
      );
    });

    it("passes on an equal array of bytes", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, buffer())));
      const rule = eq(xs, encode("bytes[]", ["0xaa", "0xbbbb"]));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes[])", [["0xaa", "0xbbbb"]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes[])", [["0xaa", "0xbbbc"]]),
        ),
        Status.NotEqual,
      );
    });

    it("fails on a differing element", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, word())));
      const rule = eq(xs, encode("uint256[]", [1n, 2n]));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 3n]])),
        Status.NotEqual,
      );
    });

    it("fails on a differing length", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, word())));
      const rule = eq(xs, encode("uint256[]", [1n, 2n]));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n]])),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n, 3n]])),
        Status.NotEqual,
      );
    });

    it("passes on an empty array", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, word())));
      const rule = eq(xs, w32(0));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, call(fn, [[]])), Status.Ok);
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[0n]])),
        Status.NotEqual,
      );
    });
  });

  describe("Buffer", () => {
    const payload = capture();
    const shape = calldata(tuple(buffer({ as: payload })));

    it("passes on an equal payload", async () => {
      const rule = eq(payload, "0xdeadbeef");
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0xdeadbeef"])),
        Status.Ok,
      );
    });

    it("passes on an empty payload", async () => {
      const rule = eq(payload, "0x");
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0x"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0x00"])),
        Status.NotEqual,
      );
    });

    it("fails on a payload that is a prefix of compValue", async () => {
      const rule = eq(payload, "0xdeadbeef");
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0xdead"])),
        Status.NotEqual,
      );
    });

    it("fails on a payload that extends compValue", async () => {
      const rule = eq(payload, "0xdeadbeef");
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", ["0xdeadbeef00"]),
        ),
        Status.NotEqual,
      );
    });
  });

  describe("Width", () => {
    const buf = capture();
    const shape = calldata(tuple(buffer({ as: buf })));
    const run = (scopeConfig: `0x${string}`, payload: Hex) =>
      evaluate(scopeConfig, call("function fn(bytes)", [payload]));

    it("passes on a buffer shorter than a word", async () => {
      const payload = "0x01020304" as const;
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(buf, payload),
      });
      assert.equal(await run(scopeConfig, payload), Status.Ok);
    });

    it("passes on a buffer of exactly one word", async () => {
      const payload = `0x${"ab".repeat(32)}` as const;
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(buf, payload),
      });
      assert.equal(await run(scopeConfig, payload), Status.Ok);
    });

    it("passes on a buffer longer than a word", async () => {
      const payload = `0x${"cd".repeat(48)}` as const;
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(buf, payload),
      });
      assert.equal(await run(scopeConfig, payload), Status.Ok);
    });

    it("fails when the payload matches but compValue is one byte shorter", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(buf, "0x010203"),
      });
      assert.equal(await run(scopeConfig, "0x01020304"), Status.NotEqual);
    });

    it("fails when the payload matches but compValue is one byte longer", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(buf, "0x0102030405"),
      });
      assert.equal(await run(scopeConfig, "0x01020304"), Status.NotEqual);
    });

    it("does not treat a buffer and its zero-padded word as equal", async () => {
      const rightPadded = await storeScopeConfig({
        shape,
        rule: eq(buf, pad("0x01", { dir: "right" })),
      });
      const leftPadded = await storeScopeConfig({
        shape,
        rule: eq(buf, w32(1)),
      });
      assert.equal(await run(rightPadded, "0x01"), Status.NotEqual);
      assert.equal(await run(leftPadded, "0x01"), Status.NotEqual);
    });

    it("does not treat 0x01 and 0x0001 as equal", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(buf, "0x0001"),
      });
      assert.equal(await run(scopeConfig, "0x01"), Status.NotEqual);
      assert.equal(await run(scopeConfig, "0x0001"), Status.Ok);
    });
  });

  describe("Numeric interpretations (Interpretation.Uint / Interpretation.Int)", () => {
    const buf = capture();
    const shape = calldata(tuple(buffer({ as: buf })));
    const run = (scopeConfig: `0x${string}`, payload: Hex) =>
      evaluate(scopeConfig, call("function fn(bytes)", [payload]));

    it("Interpretation.Uint equates zero-extended values across widths", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(uint(buf), 1n),
      });
      assert.equal(await run(scopeConfig, "0x01"), Status.Ok);
      assert.equal(await run(scopeConfig, "0x0001"), Status.Ok);
      assert.equal(await run(scopeConfig, w32(1)), Status.Ok);
      assert.equal(await run(scopeConfig, "0x02"), Status.NotEqual);
    });

    it("Interpretation.Int equates sign-extended values across widths", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(int(buf), -1n),
      });
      assert.equal(await run(scopeConfig, "0xff"), Status.Ok);
      assert.equal(await run(scopeConfig, "0xffff"), Status.Ok);
      assert.equal(await run(scopeConfig, `0x${"ff".repeat(32)}`), Status.Ok);
      assert.equal(await run(scopeConfig, "0x00ff"), Status.NotEqual);
    });

    it("reads 0x80 as +128 under Interpretation.Uint and -128 under Interpretation.Int", async () => {
      const uintScope = await storeScopeConfig({
        shape,
        rule: eq(uint(buf), 128n),
      });
      const intScope = await storeScopeConfig({
        shape,
        rule: eq(int(buf), -128n),
      });
      assert.equal(await run(uintScope, "0x80"), Status.Ok);
      assert.equal(await run(intScope, "0x80"), Status.Ok);
      assert.equal(await run(intScope, "0x0080"), Status.NotEqual);
      assert.equal(await run(uintScope, "0x0080"), Status.Ok);
    });

    it("fails as Malformed on empty or >32-byte spans with numeric interpretation", async () => {
      const uintScope = await storeScopeConfig({
        shape,
        rule: eq(uint(buf), 0n),
      });
      const intScope = await storeScopeConfig({
        shape,
        rule: eq(int(buf), 0n),
      });
      const over32 = `0x${"00".repeat(33)}` as const;

      assert.equal(await run(uintScope, "0x"), Status.Malformed);
      assert.equal(await run(uintScope, over32), Status.Malformed);
      assert.equal(await run(intScope, "0x"), Status.Malformed);
      assert.equal(await run(intScope, over32), Status.Malformed);

      // Verify maxUint256 still matches itself under Interpretation.Uint
      const maxScope = await storeScopeConfig({
        shape,
        rule: eq(uint(buf), maxUint256),
      });
      assert.equal(await run(maxScope, w32(maxUint256)), Status.Ok);
    });
  });

  describe("Alignment in a Word", () => {
    const x = capture();
    const shape = calldata(tuple(word({ as: x })));

    it("matches a right-aligned uint8 against its 32-byte encoding", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(x, w32(42)),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint8)", [42])),
        Status.Ok,
      );
    });

    it("matches a left-aligned bytes4 against its 32-byte encoding", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(x, pad("0xdeadbeef", { dir: "right" })),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes4)", ["0xdeadbeef"]),
        ),
        Status.Ok,
      );
    });

    it("fails a bytes4 against the right-aligned form of the same bytes", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(x, pad("0xdeadbeef", { dir: "left" })),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes4)", ["0xdeadbeef"]),
        ),
        Status.NotEqual,
      );
    });

    it("matches a negative int8 against its sign-extended word", async () => {
      const neg3 = numberToHex(BigInt.asUintN(256, -3n), { size: 32 });
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(x, neg3),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(int8)", [-3])),
        Status.Ok,
      );
    });
  });

  describe("Zero capture", () => {
    it("fails with Malformed", async () => {
      const a = capture();
      const b = capture();
      const c = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word({ as: a }))),
        buffer({ leadingBytes: 4 }, tuple(word({ as: b }), word({ as: c }))),
      );
      const rule = eq(c, "0x");
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
        Status.Malformed,
      );
    });
  });
});
