import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, encode, setup, w32 } from "../helpers.ts";
import { int, neq, uint, type Rule } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeCondition, evaluate } = await setup(connection);

describe("Operator - NotEqual", () => {
  after(async () => {
    await connection.close();
  });

  describe("Word", () => {
    it("passes only when two captured words differ", async () => {
      const a = capture();
      const b = capture();
      const permission = await storeCondition({
        shape: calldata(tuple(word({ as: a }), word({ as: b }))),
        rule: neq(a, b),
      });
      const fn = "function fn(uint256,uint256)";
      assert.equal(await evaluate(permission, call(fn, [1n, 2n])), Status.Ok);
      assert.equal(
        await evaluate(permission, call(fn, [1n, 1n])),
        Status.Equal,
      );
    });
  });

  describe("Tuple", () => {
    it("detects a difference in a dynamic field", async () => {
      const pair = capture();
      const permission = await storeCondition({
        shape: calldata(tuple(tuple({ as: pair }, word(), buffer()))),
        rule: neq(pair, encode("(uint256,bytes)", [1n, "0xaa"])),
      });
      const fn = "function fn((uint256,bytes))";
      assert.equal(
        await evaluate(permission, call(fn, [[1n, "0xab"]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call(fn, [[1n, "0xaa"]])),
        Status.Equal,
      );
    });
  });

  describe("Array", () => {
    it("compares both the length and elements", async () => {
      const xs = capture();
      const permission = await storeCondition({
        shape: calldata(tuple(array({ as: xs }, word()))),
        rule: neq(xs, encode("uint256[]", [1n, 2n])),
      });
      const fn = "function fn(uint256[])";
      assert.equal(await evaluate(permission, call(fn, [[1n]])), Status.Ok);
      assert.equal(await evaluate(permission, call(fn, [[1n, 3n]])), Status.Ok);
      assert.equal(
        await evaluate(permission, call(fn, [[1n, 2n]])),
        Status.Equal,
      );
    });
  });

  describe("Buffer", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    async function check(rule: Rule, payload: Hex, expected: Status) {
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", [payload])),
        expected,
      );
    }

    it("compares exact bytes including leading zeros and empty payloads", async () => {
      await check(neq(x, "0xff"), "0xff", Status.Equal);
      await check(neq(x, "0x00ff"), "0xff", Status.Ok);
      await check(neq(x, "0x"), "0x", Status.Equal);
      await check(neq(x, "0x"), "0x00", Status.Ok);
    });

    it("zero-extends unsigned values before comparing", async () => {
      await check(neq(uint(x), 255n), "0xff", Status.Equal);
      await check(neq(uint(x), 256n), "0xff", Status.Ok);
    });

    it("sign-extends signed values before comparing", async () => {
      await check(neq(int(x), -1n), "0xff", Status.Equal);
      await check(neq(int(x), 255n), "0xff", Status.Ok);
    });

    it("reports Malformed for invalid numeric widths on either side", async () => {
      await check(neq(uint(x), 1n), "0x", Status.Malformed);
      await check(neq(-1n, int(x)), `0x${"00".repeat(33)}`, Status.Malformed);
    });
  });

  describe("Missing capture", () => {
    it("reports Malformed on either side when the capture belongs to an unmatched variant", async () => {
      const x = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word())),
        buffer({ leadingBytes: 4 }, tuple(word(), word({ as: x }))),
      );
      const rules = [
        neq(x, w32(0xff)),
        neq(w32(0xff), x),
        neq(uint(x), 1n),
        neq(-1n, int(x)),
      ];
      for (const rule of rules) {
        const permission = await storeCondition({ shape, rule });
        assert.equal(
          await evaluate(permission, call("function fn(uint256)", [1n])),
          Status.Malformed,
        );
      }
    });
  });
});
