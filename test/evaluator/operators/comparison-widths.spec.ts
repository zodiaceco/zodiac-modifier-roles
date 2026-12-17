import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, maxUint256, minInt256, numberToHex } from "viem";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { and, eq, every, gt, int, lt, some, uint } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storePermission, evaluate } = await setup(connection);

const uHex = (value: bigint, size: number): Hex => numberToHex(value, { size });
const iHex = (value: bigint, size: number): Hex =>
  numberToHex(BigInt.asUintN(size * 8, value), { size });

describe("Comparison widths & interpretations", () => {
  after(async () => {
    await connection.close();
  });

  describe("Same bytes, Raw vs Interpretation.Uint vs Interpretation.Int", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));
    const check = async (
      rule: Parameters<typeof storePermission>[0]["rule"],
      payload: Hex,
      expected: Status,
    ) => {
      const permission = await storePermission({ shape, rule });
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", [payload])),
        expected,
      );
    };

    it("0xff as 1 byte: raw Equal, unsigned 255, signed -1", async () => {
      await check(eq(x, "0xff"), "0xff", Status.Ok);
      await check(eq(uint(x), 255n), "0xff", Status.Ok);
      await check(eq(int(x), -1n), "0xff", Status.Ok);
      await check(eq(int(x), 255n), "0xff", Status.NotEqual);
      await check(gt(x, 254n), "0xff", Status.Ok);
      await check(lt(x, 256n), "0xff", Status.Ok);
      await check(gt(x, 255n), "0xff", Status.NotGreaterThan);
      await check(gt(int(x), -2n), "0xff", Status.Ok);
      await check(lt(int(x), 0n), "0xff", Status.Ok);
      await check(gt(int(x), -1n), "0xff", Status.NotGreaterThan);
    });

    it("0x000000ff as 4 bytes: unsigned 255, signed 255", async () => {
      await check(eq(x, "0x000000ff"), "0x000000ff", Status.Ok);
      await check(eq(uint(x), 255n), "0x000000ff", Status.Ok);
      await check(eq(int(x), 255n), "0x000000ff", Status.Ok);
      await check(gt(x, 254n), "0x000000ff", Status.Ok);
      await check(lt(x, 256n), "0x000000ff", Status.Ok);
      await check(gt(int(x), 254n), "0x000000ff", Status.Ok);
      await check(lt(int(x), 256n), "0x000000ff", Status.Ok);
    });

    it("0xffffffff as 4 bytes: unsigned 4294967295, signed -1", async () => {
      const maxU32 = 4294967295n;
      await check(eq(x, "0xffffffff"), "0xffffffff", Status.Ok);
      await check(eq(uint(x), maxU32), "0xffffffff", Status.Ok);
      await check(eq(int(x), -1n), "0xffffffff", Status.Ok);
      await check(gt(x, maxU32 - 1n), "0xffffffff", Status.Ok);
      await check(lt(x, maxU32 + 1n), "0xffffffff", Status.Ok);
      await check(gt(int(x), -2n), "0xffffffff", Status.Ok);
      await check(lt(int(x), 0n), "0xffffffff", Status.Ok);
    });

    it("0x80 then 31 zero bytes: unsigned 2^255, signed int256.min", async () => {
      const payload = `0x80${"00".repeat(31)}` as const;
      const twoTo255 = 1n << 255n;
      await check(eq(x, payload), payload, Status.Ok);
      await check(eq(uint(x), twoTo255), payload, Status.Ok);
      await check(eq(int(x), minInt256), payload, Status.Ok);
      await check(gt(x, twoTo255 - 1n), payload, Status.Ok);
      await check(lt(x, twoTo255 + 1n), payload, Status.Ok);
      await check(gt(int(x), minInt256), payload, Status.NotGreaterThan);
      await check(lt(int(x), minInt256 + 1n), payload, Status.Ok);
    });

    it("32 bytes of 0xff: unsigned uint256.max, signed -1", async () => {
      const payload = `0x${"ff".repeat(32)}` as const;
      await check(eq(x, payload), payload, Status.Ok);
      await check(eq(uint(x), maxUint256), payload, Status.Ok);
      await check(eq(int(x), -1n), payload, Status.Ok);
      await check(eq(int(x), 0n), payload, Status.NotEqual);
      await check(gt(x, maxUint256 - 1n), payload, Status.Ok);
      await check(lt(x, maxUint256), payload, Status.NotLessThan);
      await check(gt(int(x), -2n), payload, Status.Ok);
      await check(lt(int(x), 0n), payload, Status.Ok);
    });
  });

  describe("Same value, different widths", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));
    const widths = [1, 2, 4, 16, 31, 32];

    it("100 as 1, 2, 4, 16, 31 and 32 bytes passes every unsigned comparison alike", async () => {
      const permission = await storePermission({
        shape,
        rule: and(eq(uint(x), 100n), gt(x, 99n), lt(x, 101n)),
      });
      for (const size of widths) {
        assert.equal(
          await evaluate(
            permission,
            call("function fn(bytes)", [uHex(100n, size)]),
          ),
          Status.Ok,
        );
      }
    });

    it("-100 as 1, 2, 4, 16, 31 and 32 bytes passes every signed comparison alike", async () => {
      const permission = await storePermission({
        shape,
        rule: and(eq(int(x), -100n), gt(int(x), -101n), lt(int(x), -99n)),
      });
      for (const size of widths) {
        assert.equal(
          await evaluate(
            permission,
            call("function fn(bytes)", [iHex(-100n, size)]),
          ),
          Status.Ok,
        );
      }
    });

    it("raw Equal (Interpretation.Raw) tells those widths apart", async () => {
      const permission = await storePermission({
        shape,
        rule: eq(x, uHex(100n, 4)),
      });
      for (const size of widths) {
        assert.equal(
          await evaluate(
            permission,
            call("function fn(bytes)", [uHex(100n, size)]),
          ),
          size === 4 ? Status.Ok : Status.NotEqual,
        );
      }
    });

    it("100 and -100 as 1, 2, 4, 16, 31 and 32 byte literals behave identically", async () => {
      const w = capture();
      const wordShape = calldata(tuple(word({ as: w })));
      for (const size of widths) {
        const unsignedPermission = await storePermission({
          shape: wordShape,
          rule: and(
            eq(uint(w), uint(uHex(100n, size))),
            gt(w, uHex(99n, size)),
            lt(w, uHex(101n, size)),
          ),
        });
        assert.equal(
          await evaluate(
            unsignedPermission,
            call("function fn(uint256)", [100n]),
          ),
          Status.Ok,
        );

        const signedPermission = await storePermission({
          shape: wordShape,
          rule: and(
            eq(int(w), int(iHex(-100n, size))),
            gt(int(w), int(iHex(-101n, size))),
            lt(int(w), int(iHex(-99n, size))),
          ),
        });
        assert.equal(
          await evaluate(
            signedPermission,
            call("function fn(int256)", [-100n]),
          ),
          Status.Ok,
        );
      }
    });
  });

  describe("Where the span sits", () => {
    it("a buffer as the first, middle and last parameter", async () => {
      const first = capture();
      const middle = capture();
      const last = capture();
      const shape = calldata(
        tuple(
          buffer({ as: first }),
          word(),
          buffer({ as: middle }),
          word(),
          buffer({ as: last }),
        ),
      );
      const permission = await storePermission({
        shape,
        rule: and(
          gt(first, "0x64"),
          lt(int(middle), int("0x00")),
          eq(last, "0xdead"),
        ),
      });
      const fn = "function fn(bytes,uint256,bytes,uint256,bytes)";
      assert.equal(
        await evaluate(
          permission,
          call(fn, ["0x65", maxUint256, "0xff", maxUint256, "0xdead"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call(fn, ["0x65", maxUint256, "0x01", maxUint256, "0xdead"]),
        ),
        Status.NotLessThan,
      );
    });

    it("a buffer inside a tuple", async () => {
      const inner = capture();
      const shape = calldata(tuple(tuple(word(), buffer({ as: inner }))));
      const permission = await storePermission({
        shape,
        rule: gt(int(inner), -10n),
      });
      const fn = "function fn((uint256,bytes))";
      assert.equal(
        await evaluate(permission, call(fn, [[1n, "0xf7"]])), // -9
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call(fn, [[1n, "0xf6"]])), // -10
        Status.NotGreaterThan,
      );
    });

    it("a buffer inside an array element, under Every", async () => {
      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, buffer({ as: item }))));
      const permission = await storePermission({
        shape,
        rule: every(items, and(gt(int(item), -10n), lt(int(item), 10n))),
      });
      const fn = "function fn(bytes[])";
      assert.equal(
        await evaluate(
          permission,
          call(fn, [["0xf7", "0x00", "0x0009"]]), // -9, 0, +9
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call(fn, [["0xf7", "0x0a"]]), // -9, +10
        ),
        Status.NotLessThan,
      );
    });

    it("a buffer inside a nested normal buffer", async () => {
      const inner = capture();
      const shape = calldata(
        tuple(buffer({ leadingBytes: 4 }, tuple(buffer({ as: inner })))),
      );
      const permission = await storePermission({
        shape,
        rule: gt(inner, "0x64"),
      });
      const wrap = (payload: Hex) =>
        call("function fn(bytes)", [call("function inner(bytes)", [payload])]);

      assert.equal(await evaluate(permission, wrap("0x65")), Status.Ok);
      assert.equal(
        await evaluate(permission, wrap("0x64")),
        Status.NotGreaterThan,
      );
    });

    it("a word inside an array element, under Some", async () => {
      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, word({ as: item }))));
      const permission = await storePermission({
        shape,
        rule: some(items, lt(int(item), -50n)),
      });
      const fn = "function fn(int256[])";
      assert.equal(
        await evaluate(permission, call(fn, [[10n, -50n, -51n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call(fn, [[10n, -50n, 0n]])),
        Status.SomeViolation,
      );
    });
  });

  describe("Zero capture", () => {
    it("all interpretation and operator combinations fail with Malformed on a branch that did not match", async () => {
      const a = capture();
      const b = capture();
      const c = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word({ as: a }))),
        buffer({ leadingBytes: 4 }, tuple(word({ as: b }), word({ as: c }))),
      );
      const data = concat(["0xaabbccdd", w32(7)]);
      const rules = [
        eq(c, "0x"),
        eq(uint(c), 0n),
        eq(int(c), -1n),
        gt(c, 0),
        lt(c, maxUint256),
        gt(int(c), minInt256),
        lt(int(c), 1),
      ];
      for (const rule of rules) {
        const permission = await storePermission({ shape, rule });
        assert.equal(await evaluate(permission, data), Status.Malformed);
      }
    });
  });
});
