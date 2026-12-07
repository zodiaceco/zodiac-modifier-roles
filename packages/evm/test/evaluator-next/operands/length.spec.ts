import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, toFunctionSelector, type Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import {
  and,
  bitmask,
  eq,
  every,
  gt,
  int,
  len,
  lt,
  raw,
  ret,
  slice,
  staticcall,
  uint,
  withinAllowance,
  withinRatio,
} from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { core, storeScopeConfig, evaluate } = await setup(connection);

const callTarget = await viem.deployContract("MockCallTarget");
const SEL_ECHO_UINT = toFunctionSelector("function echoUint(uint256)");

describe("Operands - Length", () => {
  after(async () => {
    await connection.close();
  });

  describe("Array", () => {
    it("checks exact length including empty arrays (both operand orders)", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, word())));
      const fn = "function fn(uint256[])";

      const eqTwo = await storeScopeConfig({
        shape,
        rule: eq(len(xs), 2),
      });
      assert.equal(await evaluate(eqTwo, call(fn, [[10n, 20n]])), Status.Ok);
      assert.equal(await evaluate(eqTwo, call(fn, [[10n]])), Status.NotEqual);
      assert.equal(
        await evaluate(eqTwo, call(fn, [[10n, 20n, 30n]])),
        Status.NotEqual,
      );
      assert.equal(await evaluate(eqTwo, call(fn, [[]])), Status.NotEqual);

      // Reversed operand order: Uint on left, Length on right
      const twoEq = await storeScopeConfig({
        shape,
        rule: eq(2, len(xs)),
      });
      assert.equal(await evaluate(twoEq, call(fn, [[10n, 20n]])), Status.Ok);
      assert.equal(await evaluate(twoEq, call(fn, [[10n]])), Status.NotEqual);

      // Empty array: length == 0
      const eqZero = await storeScopeConfig({
        shape,
        rule: eq(len(xs), 0),
      });
      assert.equal(await evaluate(eqZero, call(fn, [[]])), Status.Ok);
      assert.equal(await evaluate(eqZero, call(fn, [[1n]])), Status.NotEqual);
    });

    it("supports gt / lt bounds on element count", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, word())));
      const fn = "function fn(uint256[])";

      const bounded = await storeScopeConfig({
        shape,
        rule: and(gt(len(xs), 0), lt(len(xs), 4)),
      });
      assert.equal(
        await evaluate(bounded, call(fn, [[]])),
        Status.NotGreaterThan,
      );
      assert.equal(await evaluate(bounded, call(fn, [[1n]])), Status.Ok);
      assert.equal(
        await evaluate(bounded, call(fn, [[1n, 2n, 3n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(bounded, call(fn, [[1n, 2n, 3n, 4n]])),
        Status.NotLessThan,
      );

      // Reversed: Uint on left, Length on right
      const ltReversed = await storeScopeConfig({
        shape,
        rule: gt(3, len(xs)),
      });
      assert.equal(await evaluate(ltReversed, call(fn, [[1n, 2n]])), Status.Ok);
      assert.equal(
        await evaluate(ltReversed, call(fn, [[1n, 2n, 3n]])),
        Status.NotGreaterThan,
      );
    });

    it("matches a dynamic bytes[] array positionally and rejects extra trailing elements", async () => {
      const data = capture();
      const entry = capture();
      const shape = calldata(tuple(array({ as: data }, buffer({ as: entry }))));
      const fn = "function multicall(bytes[])";

      const swapCall: Hex = "0x414bf38900000001";
      const unwrapCall: Hex = "0x49404b7c00000002";
      const otherCall: Hex = "0xdeadbeef00000003";

      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(
          eq(len(data), 2),
          slice(data, 0, 1, every(data, eq(entry, swapCall))),
          slice(data, 1, 2, every(data, eq(entry, unwrapCall))),
        ),
      });

      assert.equal(
        await evaluate(scopeConfig, call(fn, [[swapCall, unwrapCall]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [[swapCall, unwrapCall, otherCall]]),
        ),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[swapCall]])),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[]])),
        Status.NotEqual,
      );
    });

    it("reflects the narrowed element count inside Slice", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, word())));
      const fn = "function fn(uint256[])";

      // Open-ended slice from index 1 has length `total - 1`
      const tailLen = await storeScopeConfig({
        shape,
        rule: slice(xs, 1, eq(len(xs), 2)),
      });
      assert.equal(
        await evaluate(tailLen, call(fn, [[1n, 2n, 3n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(tailLen, call(fn, [[1n, 2n]])),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(tailLen, call(fn, [[1n, 2n, 3n, 4n]])),
        Status.NotEqual,
      );

      // Empty slice [2, 2) has length 0
      const emptySlice = await storeScopeConfig({
        shape,
        rule: slice(xs, 2, 2, eq(len(xs), 0)),
      });
      assert.equal(
        await evaluate(emptySlice, call(fn, [[1n, 2n, 3n]])),
        Status.Ok,
      );
    });

    it("compares lengths across arrays and against a calldata Word", async () => {
      const a = capture();
      const b = capture();
      const expected = capture();
      const shape = calldata(
        tuple(
          array({ as: a }, word()),
          array({ as: b }, word()),
          word({ as: expected }),
        ),
      );
      const fn = "function fn(uint256[],uint256[],uint256)";

      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(eq(len(a), len(b)), eq(len(a), uint(expected))),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n], [3n, 4n], 2n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n], [3n], 2n])),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n], [3n, 4n], 3n])),
        Status.NotEqual,
      );
    });

    it("reads inner element lengths inside Every (bytes[] and uint256[][])", async () => {
      const items = capture();
      const item = capture();
      const bytesArrayScope = await storeScopeConfig({
        shape: calldata(tuple(array({ as: items }, buffer({ as: item })))),
        rule: every(items, eq(len(item), 4)),
      });
      assert.equal(
        await evaluate(
          bytesArrayScope,
          call("function fn(bytes[])", [["0x11223344", "0xaabbccdd"]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          bytesArrayScope,
          call("function fn(bytes[])", [["0x11223344", "0xaabb"]]),
        ),
        Status.NotEqual,
      );

      const rows = capture();
      const row = capture();
      const nestedArrayScope = await storeScopeConfig({
        shape: calldata(tuple(array({ as: rows }, array({ as: row }, word())))),
        rule: every(rows, eq(len(row), 2)),
      });
      assert.equal(
        await evaluate(
          nestedArrayScope,
          call("function fn(uint256[][])", [
            [
              [1n, 2n],
              [3n, 4n],
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          nestedArrayScope,
          call("function fn(uint256[][])", [[[1n, 2n], [3n]]]),
        ),
        Status.NotEqual,
      );
    });
  });

  describe("Buffer", () => {
    it("checks exact byte length of opaque Buffers (0B, short, and >32B)", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      // Empty bytes
      const eqZero = await storeScopeConfig({ shape, rule: eq(len(buf), 0) });
      assert.equal(await evaluate(eqZero, call(fn, ["0x"])), Status.Ok);
      assert.equal(await evaluate(eqZero, call(fn, ["0x01"])), Status.NotEqual);

      // 43-byte packed Uniswap V3 path (20 + 3 + 20)
      const path43 = `0x${"aa".repeat(43)}` as Hex;
      const path66 = `0x${"aa".repeat(66)}` as Hex;
      const eq43 = await storeScopeConfig({ shape, rule: eq(len(buf), 43) });
      assert.equal(await evaluate(eq43, call(fn, [path43])), Status.Ok);
      assert.equal(await evaluate(eq43, call(fn, [path66])), Status.NotEqual);

      // Root Buffer length
      const root = capture();
      const rootLen = await storeScopeConfig({
        shape: buffer({ as: root }),
        rule: eq(len(root), 6),
      });
      assert.equal(await evaluate(rootLen, "0x112233445566"), Status.Ok);
      assert.equal(await evaluate(rootLen, "0x11223344"), Status.NotEqual);
    });

    it("reflects the narrowed byte length inside Slice", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      const afterPrefix = await storeScopeConfig({
        shape,
        rule: slice(buf, 4, eq(len(buf), 3)),
      });
      assert.equal(
        await evaluate(afterPrefix, call(fn, ["0x11223344aabbcc"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(afterPrefix, call(fn, ["0x11223344aabb"])),
        Status.NotEqual,
      );

      const emptySlice = await storeScopeConfig({
        shape,
        rule: slice(buf, 2, 2, eq(len(buf), 0)),
      });
      assert.equal(
        await evaluate(emptySlice, call(fn, ["0x11223344"])),
        Status.Ok,
      );
    });

    it("fails as Malformed on an unmatched variant Buffer branch", async () => {
      const live = capture();
      const dead = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
        buffer({ leadingBytes: 4 }, tuple(word(), array({ as: dead }, word()))),
      );
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: eq(len(dead), 0),
      });
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
        Status.Malformed,
      );

      // Also via asBytes (`Raw` equality / `Bitmask`)
      const rawScopeConfig = await storeScopeConfig({
        shape,
        rule: eq(raw(len(dead)), w32(0)),
      });
      assert.equal(
        await evaluate(rawScopeConfig, concat(["0xaabbccdd", w32(7)])),
        Status.Malformed,
      );
    });
  });

  describe("Interpretations", () => {
    it("reads as Int next to a signed operand, and as Raw as one 32-byte word", async () => {
      const xs = capture();
      const limit = capture();
      const shape = calldata(
        tuple(array({ as: xs }, word()), word({ as: limit })),
      );
      const fn = "function fn(uint256[],int256)";

      // Int: -1 is below any length (unsigned, it would be above every one)
      const signed = await storeScopeConfig({
        shape,
        rule: gt(int(len(xs)), int(limit)),
      });
      assert.equal(
        await evaluate(signed, call(fn, [[1n, 2n], -1n])),
        Status.Ok,
      );
      assert.equal(await evaluate(signed, call(fn, [[], -1n])), Status.Ok);
      assert.equal(
        await evaluate(signed, call(fn, [[1n, 2n], 2n])),
        Status.NotGreaterThan,
      );

      // Raw: the count as a whole word
      const rawEqual = await storeScopeConfig({
        shape,
        rule: eq(raw(len(xs)), w32(2)),
      });
      assert.equal(
        await evaluate(rawEqual, call(fn, [[1n, 2n], 0n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(rawEqual, call(fn, [[1n], 0n])),
        Status.NotEqual,
      );

      // Bitmask over that word: an even number of elements
      const even = await storeScopeConfig({
        shape,
        rule: bitmask(len(xs), w32(1), w32(0)),
      });
      assert.equal(await evaluate(even, call(fn, [[1n, 2n], 0n])), Status.Ok);
      assert.equal(await evaluate(even, call(fn, [[], 0n])), Status.Ok);
      assert.equal(
        await evaluate(even, call(fn, [[1n], 0n])),
        Status.BitmaskViolation,
      );
    });
  });

  describe("Composition with other operators", () => {
    it("works as a Slice bound", async () => {
      const prefix = capture();
      const payload = capture();
      const shape = calldata(
        tuple(buffer({ as: prefix }), buffer({ as: payload })),
      );
      const fn = "function fn(bytes,bytes)";

      const scopeConfig = await storeScopeConfig({
        shape,
        rule: slice(payload, 0, len(prefix), eq(payload, prefix)),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xaabb", "0xaabbccdd"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xaabb", "0xaaccdd"])),
        Status.NotEqual,
      );
    });

    it("works as WithinAllowance amount (rate-limiting by batch size)", async () => {
      const key = w32(0x42n);
      await core.write.setAllowance([key, 3n, 0n]);

      const items = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(array({ as: items }, word()))),
        rule: withinAllowance(key, len(items)),
      });
      const fn = "function fn(uint256[])";

      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n, 3n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n, 3n, 4n]])),
        Status.AllowanceExceeded,
      );
    });

    it("works in WithinRatio", async () => {
      const a = capture();
      const b = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(
          tuple(array({ as: a }, word()), array({ as: b }, word())),
        ),
        rule: withinRatio(len(a), len(b), { minBps: 5000, maxBps: 20000 }),
      });
      const fn = "function fn(uint256[],uint256[])";

      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [1n, 2n],
            [1n, 2n, 3n, 4n],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [1n, 2n],
            [1n, 2n, 3n, 4n, 5n],
          ]),
        ),
        Status.RatioAboveMax,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[], [1n]])),
        Status.RatioZeroReference,
      );
    });

    it("works as a static uint256 Call argument", async () => {
      const items = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(array({ as: items }, word()))),
        rule: staticcall(
          callTarget.address,
          SEL_ECHO_UINT,
          [len(items)],
          eq(uint(ret(0)), 3),
        ),
      });
      const fn = "function fn(uint256[])";

      assert.equal(
        await evaluate(scopeConfig, call(fn, [[10n, 20n, 30n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[10n, 20n]])),
        Status.NotEqual,
      );
    });
  });
});
