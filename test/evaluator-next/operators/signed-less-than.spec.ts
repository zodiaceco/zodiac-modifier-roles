import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, maxInt256, maxUint256, minInt256, numberToHex } from "viem";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { and, int, lt } from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const iHex = (value: bigint, size: number): Hex =>
  numberToHex(BigInt.asUintN(size * 8, value), { size });

describe("Operator - LessThan (Interpretation.Int)", () => {
  after(async () => {
    await connection.close();
  });

  describe("Word", () => {
    const x = capture();
    const shape = calldata(tuple(word({ as: x })));

    it("compares an int256, positive and negative", async () => {
      const belowPos = await storeScopeConfig({
        shape,
        rule: lt(int(x), 100n),
      });
      const belowNeg = await storeScopeConfig({
        shape,
        rule: lt(int(x), -100n),
      });
      const run = (scopeConfig: `0x${string}`, value: bigint) =>
        evaluate(scopeConfig, call("function fn(int256)", [value]));

      assert.equal(await run(belowPos, 99n), Status.Ok);
      assert.equal(await run(belowPos, -1n), Status.Ok);
      assert.equal(await run(belowPos, 100n), Status.NotLessThan);
      assert.equal(await run(belowPos, 101n), Status.NotLessThan);

      assert.equal(await run(belowNeg, -101n), Status.Ok);
      assert.equal(await run(belowNeg, -100n), Status.NotLessThan);
      assert.equal(await run(belowNeg, -99n), Status.NotLessThan);
      assert.equal(await run(belowNeg, 0n), Status.NotLessThan);
    });

    it("compares an int8, sign-extended by the ABI", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), -10n),
      });
      const run = (value: number) =>
        evaluate(scopeConfig, call("function fn(int8)", [value]));

      assert.equal(await run(-11), Status.Ok);
      assert.equal(await run(-128), Status.Ok);
      assert.equal(await run(-10), Status.NotLessThan);
      assert.equal(await run(0), Status.NotLessThan);
    });

    it("compares against int256.min and int256.max", async () => {
      const belowMin = await storeScopeConfig({
        shape,
        rule: lt(int(x), minInt256),
      });
      const belowMax = await storeScopeConfig({
        shape,
        rule: lt(int(x), maxInt256),
      });
      const run = (scopeConfig: `0x${string}`, value: bigint) =>
        evaluate(scopeConfig, call("function fn(int256)", [value]));

      assert.equal(await run(belowMin, minInt256), Status.NotLessThan);
      assert.equal(await run(belowMin, maxInt256), Status.NotLessThan);

      assert.equal(await run(belowMax, maxInt256), Status.NotLessThan);
      assert.equal(await run(belowMax, maxInt256 - 1n), Status.Ok);
      assert.equal(await run(belowMax, minInt256), Status.Ok);
    });

    it("reads uint256.max as -1 when interpreted with int()", async () => {
      const belowZero = await storeScopeConfig({
        shape,
        rule: lt(int(x), 0n),
      });
      const belowNeg1 = await storeScopeConfig({
        shape,
        rule: lt(int(x), -1n),
      });
      assert.equal(
        await evaluate(belowZero, call("function fn(uint256)", [maxUint256])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(belowNeg1, call("function fn(uint256)", [maxUint256])),
        Status.NotLessThan,
      );
    });
  });

  describe("Buffer shorter than a word", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("sign-extends 1 byte: 0x7f, 0x80, 0xff", async () => {
      const belowZero = await storeScopeConfig({
        shape,
        rule: lt(int(x), 0n),
      });
      const belowNeg1 = await storeScopeConfig({
        shape,
        rule: lt(int(x), -1n),
      });
      const run = (scopeConfig: `0x${string}`, payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      assert.equal(await run(belowZero, "0x7f"), Status.NotLessThan);
      assert.equal(await run(belowZero, "0x80"), Status.Ok);
      assert.equal(await run(belowZero, "0xff"), Status.Ok);

      assert.equal(await run(belowNeg1, "0x80"), Status.Ok);
      assert.equal(await run(belowNeg1, "0xff"), Status.NotLessThan);
    });

    it("sign-extends 2, 4, 16 and 31 bytes at their min, max and -1", async () => {
      for (const size of [2, 4, 16, 31]) {
        const min = -(1n << BigInt(size * 8 - 1));
        const max = (1n << BigInt(size * 8 - 1)) - 1n;

        const belowMax = await storeScopeConfig({
          shape,
          rule: lt(int(x), max),
        });
        const belowZero = await storeScopeConfig({
          shape,
          rule: lt(int(x), 0n),
        });
        const run = (scopeConfig: `0x${string}`, value: bigint) =>
          evaluate(
            scopeConfig,
            call("function fn(bytes)", [iHex(value, size)]),
          );

        assert.equal(await run(belowMax, max), Status.NotLessThan);
        assert.equal(await run(belowMax, max - 1n), Status.Ok);
        assert.equal(await run(belowMax, -1n), Status.Ok);
        assert.equal(await run(belowMax, min), Status.Ok);

        assert.equal(await run(belowZero, -1n), Status.Ok);
        assert.equal(await run(belowZero, min), Status.Ok);
        assert.equal(await run(belowZero, 0n), Status.NotLessThan);
      }
    });

    it("takes the sign from the first byte of the payload, not the last", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), 0n),
      });
      const run = (payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      // 0x0080 = +128
      assert.equal(await run("0x0080"), Status.NotLessThan);
      // 0x8000 = -32768
      assert.equal(await run("0x8000"), Status.Ok);
    });

    it("reads 0x00ff as 255 and 0xff as -1", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), 0n),
      });
      const run = (payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      assert.equal(await run("0x00ff"), Status.NotLessThan);
      assert.equal(await run("0xff"), Status.Ok);
    });

    it("reads 0xff80 as -128 and 0x80 as -128", async () => {
      const belowNeg127 = await storeScopeConfig({
        shape,
        rule: lt(int(x), -127n),
      });
      const belowNeg128 = await storeScopeConfig({
        shape,
        rule: lt(int(x), -128n),
      });
      const run = (scopeConfig: `0x${string}`, payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      assert.equal(await run(belowNeg127, "0xff80"), Status.Ok);
      assert.equal(await run(belowNeg127, "0x80"), Status.Ok);
      assert.equal(await run(belowNeg128, "0xff80"), Status.NotLessThan);
      assert.equal(await run(belowNeg128, "0x80"), Status.NotLessThan);
    });

    it("does not pick up a sign bit from the padding or the next parameter", async () => {
      const payload = capture();
      const twoParams = calldata(tuple(buffer({ as: payload }), word()));
      const scopeConfig = await storeScopeConfig({
        shape: twoParams,
        rule: lt(int(payload), 0n),
      });
      // Positive 1-byte payload followed by uint256.max (all 1s)
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,uint256)", ["0x01", maxUint256]),
        ),
        Status.NotLessThan,
      );
      // Negative 1-byte payload followed by 0
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,uint256)", ["0xff", 0n]),
        ),
        Status.Ok,
      );
    });
  });

  describe("Buffer of one word", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("compares 32 bytes, positive and negative", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), -100n),
      });
      const run = (value: bigint) =>
        evaluate(scopeConfig, call("function fn(bytes)", [iHex(value, 32)]));

      assert.equal(await run(-101n), Status.Ok);
      assert.equal(await run(-100n), Status.NotLessThan);
      assert.equal(await run(-99n), Status.NotLessThan);
      assert.equal(await run(50n), Status.NotLessThan);
    });

    it("compares at int256.min and int256.max", async () => {
      const belowMin = await storeScopeConfig({
        shape,
        rule: lt(int(x), minInt256),
      });
      const belowMax = await storeScopeConfig({
        shape,
        rule: lt(int(x), maxInt256),
      });
      assert.equal(
        await evaluate(
          belowMin,
          call("function fn(bytes)", [iHex(minInt256, 32)]),
        ),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(
          belowMax,
          call("function fn(bytes)", [iHex(maxInt256 - 1n, 32)]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          belowMax,
          call("function fn(bytes)", [iHex(maxInt256, 32)]),
        ),
        Status.NotLessThan,
      );
    });
  });

  describe("Buffer longer than a word", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("fails with Malformed on 33 bytes", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), maxInt256),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [`0x${"01".repeat(33)}`]),
        ),
        Status.Malformed,
      );
    });

    it("fails with Malformed on 64 bytes, even when each half alone passes", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), 0n),
      });
      const half = iHex(-1n, 32);
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [concat([half, half])]),
        ),
        Status.Malformed,
      );
    });

    it("fails with Malformed on 33 bytes of 0xff", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), maxInt256),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [`0x${"ff".repeat(33)}`]),
        ),
        Status.Malformed,
      );
    });
  });

  describe("Empty buffer", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("fails with Malformed on an empty payload", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), 100n),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0x"])),
        Status.Malformed,
      );
    });

    it("fails with Malformed on an empty payload against a negative literal", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), -100n),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0x"])),
        Status.Malformed,
      );
    });
  });

  describe("Boundaries", () => {
    const x = capture();
    const shape = calldata(tuple(word({ as: x })));

    it("fails when equal, positive and negative", async () => {
      const pos = await storeScopeConfig({
        shape,
        rule: lt(int(x), 42n),
      });
      const neg = await storeScopeConfig({
        shape,
        rule: lt(int(x), -42n),
      });
      assert.equal(
        await evaluate(pos, call("function fn(int256)", [42n])),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(neg, call("function fn(int256)", [-42n])),
        Status.NotLessThan,
      );
    });

    it("-1 against 0, and 0 against -1", async () => {
      const belowZero = await storeScopeConfig({
        shape,
        rule: lt(int(x), 0n),
      });
      const belowNeg1 = await storeScopeConfig({
        shape,
        rule: lt(int(x), -1n),
      });
      assert.equal(
        await evaluate(belowZero, call("function fn(int256)", [-1n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(belowNeg1, call("function fn(int256)", [0n])),
        Status.NotLessThan,
      );
    });

    it("int256.min against int256.min + 1", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(int(x), minInt256 + 1n),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(int256)", [minInt256])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(int256)", [minInt256 + 1n]),
        ),
        Status.NotLessThan,
      );
    });
  });

  describe("Short literal", () => {
    it("sign-extends 1, 2, 4, 16 and 31 byte Interpretation.Int literals", async () => {
      const x = capture();
      const shape = calldata(tuple(word({ as: x })));
      for (const size of [1, 2, 4, 16, 31]) {
        const negBound = -(1n << BigInt(size * 8 - 1)) + 1n;
        const posBound = (1n << BigInt(size * 8 - 1)) - 1n;

        const belowNeg = await storeScopeConfig({
          shape,
          rule: lt(int(x), int(iHex(negBound, size))),
        });
        assert.equal(
          await evaluate(
            belowNeg,
            call("function fn(int256)", [negBound - 1n]),
          ),
          Status.Ok,
        );
        assert.equal(
          await evaluate(belowNeg, call("function fn(int256)", [negBound])),
          Status.NotLessThan,
        );

        const belowPos = await storeScopeConfig({
          shape,
          rule: lt(int(x), int(iHex(posBound, size))),
        });
        assert.equal(
          await evaluate(
            belowPos,
            call("function fn(int256)", [posBound - 1n]),
          ),
          Status.Ok,
        );
        assert.equal(
          await evaluate(belowPos, call("function fn(int256)", [posBound])),
          Status.NotLessThan,
        );
      }
    });

    it("distinguishes int('0xff') (-1) from int('0x00ff') and unsigned lt(x, '0xff') (+255)", async () => {
      const x = capture();
      const shape = calldata(tuple(word({ as: x })));
      const belowNeg1 = await storeScopeConfig({
        shape,
        rule: lt(int(x), int("0xff")),
      });
      const below255Int = await storeScopeConfig({
        shape,
        rule: lt(int(x), int("0x00ff")),
      });
      const below255Uint = await storeScopeConfig({
        shape,
        rule: lt(x, "0xff"),
      });
      assert.equal(
        await evaluate(belowNeg1, call("function fn(int256)", [-2n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(belowNeg1, call("function fn(int256)", [0n])),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(below255Int, call("function fn(int256)", [0n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(below255Uint, call("function fn(uint256)", [0n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(below255Int, call("function fn(int256)", [255n])),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(below255Uint, call("function fn(uint256)", [255n])),
        Status.NotLessThan,
      );
    });

    it("compares mixed span and literal widths", async () => {
      const a = capture();
      const b = capture();
      const shape = calldata(tuple(buffer({ as: a }), buffer({ as: b })));
      // 0x9c = -100 (1 byte), 0xff9c = -100 (2 bytes)
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(lt(int(a), int("0x9c")), lt(int(b), int("0xff9c"))),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,bytes)", [iHex(-101n, 4), "0x9b"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,bytes)", [iHex(-100n, 4), "0x9b"]),
        ),
        Status.NotLessThan,
      );
    });
  });

  it("fails with Malformed on a zero capture", async () => {
    const a = capture();
    const b = capture();
    const c = capture();
    const shape = buffer(
      buffer({ leadingBytes: 4 }, tuple(word({ as: a }))),
      buffer({ leadingBytes: 4 }, tuple(word({ as: b }), word({ as: c }))),
    );
    const rule = lt(int(c), 1);
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
      Status.Malformed,
    );
  });
});
