import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, maxInt256, maxUint256, minInt256, numberToHex } from "viem";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { and, gt, int } from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const iHex = (value: bigint, size: number): Hex =>
  numberToHex(BigInt.asUintN(size * 8, value), { size });

describe("Operator - GreaterThan (Interpretation.Int)", () => {
  after(async () => {
    await connection.close();
  });

  describe("Word", () => {
    const x = capture();
    const shape = calldata(tuple(word({ as: x })));

    it("compares an int256, positive and negative", async () => {
      const abovePos = await storeScopeConfig({
        shape,
        rule: gt(int(x), 100n),
      });
      const aboveNeg = await storeScopeConfig({
        shape,
        rule: gt(int(x), -100n),
      });
      const run = (scopeConfig: `0x${string}`, value: bigint) =>
        evaluate(scopeConfig, call("function fn(int256)", [value]));

      assert.equal(await run(abovePos, 101n), Status.Ok);
      assert.equal(await run(abovePos, 100n), Status.NotGreaterThan);
      assert.equal(await run(abovePos, -1n), Status.NotGreaterThan);

      assert.equal(await run(aboveNeg, -99n), Status.Ok);
      assert.equal(await run(aboveNeg, 0n), Status.Ok);
      assert.equal(await run(aboveNeg, -100n), Status.NotGreaterThan);
      assert.equal(await run(aboveNeg, -101n), Status.NotGreaterThan);
    });

    it("compares an int8, sign-extended by the ABI", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: gt(int(x), -10n),
      });
      const run = (value: number) =>
        evaluate(scopeConfig, call("function fn(int8)", [value]));

      assert.equal(await run(-9), Status.Ok);
      assert.equal(await run(0), Status.Ok);
      assert.equal(await run(-10), Status.NotGreaterThan);
      assert.equal(await run(-128), Status.NotGreaterThan);
    });

    it("compares against int256.min and int256.max", async () => {
      const aboveMin = await storeScopeConfig({
        shape,
        rule: gt(int(x), minInt256),
      });
      const aboveMax = await storeScopeConfig({
        shape,
        rule: gt(int(x), maxInt256),
      });
      const run = (scopeConfig: `0x${string}`, value: bigint) =>
        evaluate(scopeConfig, call("function fn(int256)", [value]));

      assert.equal(await run(aboveMin, minInt256), Status.NotGreaterThan);
      assert.equal(await run(aboveMin, minInt256 + 1n), Status.Ok);
      assert.equal(await run(aboveMin, maxInt256), Status.Ok);

      assert.equal(await run(aboveMax, maxInt256), Status.NotGreaterThan);
      assert.equal(await run(aboveMax, minInt256), Status.NotGreaterThan);
    });

    it("reads uint256.max as -1 when interpreted with int()", async () => {
      const aboveNeg2 = await storeScopeConfig({
        shape,
        rule: gt(int(x), -2n),
      });
      const aboveNeg1 = await storeScopeConfig({
        shape,
        rule: gt(int(x), -1n),
      });
      assert.equal(
        await evaluate(aboveNeg2, call("function fn(uint256)", [maxUint256])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(aboveNeg1, call("function fn(uint256)", [maxUint256])),
        Status.NotGreaterThan,
      );
    });
  });

  describe("Buffer shorter than a word", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("sign-extends 1 byte: 0x7f, 0x80, 0xff", async () => {
      const aboveZero = await storeScopeConfig({
        shape,
        rule: gt(int(x), 0n),
      });
      const aboveMin = await storeScopeConfig({
        shape,
        rule: gt(int(x), -128n),
      });
      const run = (scopeConfig: `0x${string}`, payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      assert.equal(await run(aboveZero, "0x7f"), Status.Ok);
      assert.equal(await run(aboveZero, "0x80"), Status.NotGreaterThan);
      assert.equal(await run(aboveZero, "0xff"), Status.NotGreaterThan);

      assert.equal(await run(aboveMin, "0xff"), Status.Ok);
      assert.equal(await run(aboveMin, "0x80"), Status.NotGreaterThan);
    });

    it("sign-extends 2, 4, 16 and 31 bytes at their min, max and -1", async () => {
      for (const size of [2, 4, 16, 31]) {
        const min = -(1n << BigInt(size * 8 - 1));
        const max = (1n << BigInt(size * 8 - 1)) - 1n;

        const aboveMin = await storeScopeConfig({
          shape,
          rule: gt(int(x), min),
        });
        const aboveNeg1 = await storeScopeConfig({
          shape,
          rule: gt(int(x), -1n),
        });
        const run = (scopeConfig: `0x${string}`, value: bigint) =>
          evaluate(
            scopeConfig,
            call("function fn(bytes)", [iHex(value, size)]),
          );

        assert.equal(await run(aboveMin, min), Status.NotGreaterThan);
        assert.equal(await run(aboveMin, min + 1n), Status.Ok);
        assert.equal(await run(aboveMin, -1n), Status.Ok);
        assert.equal(await run(aboveMin, max), Status.Ok);

        assert.equal(await run(aboveNeg1, -1n), Status.NotGreaterThan);
        assert.equal(await run(aboveNeg1, 0n), Status.Ok);
        assert.equal(await run(aboveNeg1, max), Status.Ok);
      }
    });

    it("takes the sign from the first byte of the payload, not the last", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: gt(int(x), 0n),
      });
      const run = (payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      // 0x0080 = +128 (first byte bit 7 is 0, last byte bit 7 is 1)
      assert.equal(await run("0x0080"), Status.Ok);
      // 0x8000 = -32768 (first byte bit 7 is 1, last byte bit 7 is 0)
      assert.equal(await run("0x8000"), Status.NotGreaterThan);
    });

    it("reads 0x00ff as 255 and 0xff as -1", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: gt(int(x), 0n),
      });
      const run = (payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      assert.equal(await run("0x00ff"), Status.Ok);
      assert.equal(await run("0xff"), Status.NotGreaterThan);
    });

    it("reads 0xff80 as -128 and 0x80 as -128", async () => {
      const aboveNeg129 = await storeScopeConfig({
        shape,
        rule: gt(int(x), -129n),
      });
      const aboveNeg128 = await storeScopeConfig({
        shape,
        rule: gt(int(x), -128n),
      });
      const run = (scopeConfig: `0x${string}`, payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      assert.equal(await run(aboveNeg129, "0xff80"), Status.Ok);
      assert.equal(await run(aboveNeg129, "0x80"), Status.Ok);
      assert.equal(await run(aboveNeg128, "0xff80"), Status.NotGreaterThan);
      assert.equal(await run(aboveNeg128, "0x80"), Status.NotGreaterThan);
    });

    it("does not pick up a sign bit from the padding or the next parameter", async () => {
      const payload = capture();
      const twoParams = calldata(tuple(buffer({ as: payload }), word()));
      const scopeConfig = await storeScopeConfig({
        shape: twoParams,
        rule: gt(int(payload), 0n),
      });
      // Positive 1-byte payload followed by uint256.max (all 1s)
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,uint256)", ["0x01", maxUint256]),
        ),
        Status.Ok,
      );
      // Negative 1-byte payload followed by 0
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,uint256)", ["0xff", 0n]),
        ),
        Status.NotGreaterThan,
      );
    });
  });

  describe("Buffer of one word", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("compares 32 bytes, positive and negative", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: gt(int(x), -100n),
      });
      const run = (value: bigint) =>
        evaluate(scopeConfig, call("function fn(bytes)", [iHex(value, 32)]));

      assert.equal(await run(50n), Status.Ok);
      assert.equal(await run(-99n), Status.Ok);
      assert.equal(await run(-100n), Status.NotGreaterThan);
      assert.equal(await run(-101n), Status.NotGreaterThan);
    });

    it("compares at int256.min and int256.max", async () => {
      const aboveMin = await storeScopeConfig({
        shape,
        rule: gt(int(x), minInt256),
      });
      const aboveMax = await storeScopeConfig({
        shape,
        rule: gt(int(x), maxInt256),
      });
      assert.equal(
        await evaluate(
          aboveMin,
          call("function fn(bytes)", [iHex(minInt256 + 1n, 32)]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          aboveMin,
          call("function fn(bytes)", [iHex(minInt256, 32)]),
        ),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(
          aboveMax,
          call("function fn(bytes)", [iHex(maxInt256, 32)]),
        ),
        Status.NotGreaterThan,
      );
    });
  });

  describe("Buffer longer than a word", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("fails with Malformed on 33 bytes", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: gt(int(x), minInt256),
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
        rule: gt(int(x), 0n),
      });
      const half = iHex(1n, 32);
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
        rule: gt(int(x), minInt256),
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
        rule: gt(int(x), 0n),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0x"])),
        Status.Malformed,
      );
    });

    it("fails with Malformed on an empty payload against a negative literal", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: gt(int(x), -100n),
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
        rule: gt(int(x), 42n),
      });
      const neg = await storeScopeConfig({
        shape,
        rule: gt(int(x), -42n),
      });
      assert.equal(
        await evaluate(pos, call("function fn(int256)", [42n])),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(neg, call("function fn(int256)", [-42n])),
        Status.NotGreaterThan,
      );
    });

    it("-1 against 0, and 0 against -1", async () => {
      const aboveZero = await storeScopeConfig({
        shape,
        rule: gt(int(x), 0n),
      });
      const aboveNeg1 = await storeScopeConfig({
        shape,
        rule: gt(int(x), -1n),
      });
      assert.equal(
        await evaluate(aboveZero, call("function fn(int256)", [-1n])),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(aboveNeg1, call("function fn(int256)", [0n])),
        Status.Ok,
      );
    });

    it("int256.min against int256.min + 1", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: gt(int(x), minInt256),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(int256)", [minInt256 + 1n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call("function fn(int256)", [minInt256])),
        Status.NotGreaterThan,
      );
    });
  });

  describe("Short literal", () => {
    it("sign-extends 1, 2, 4, 16 and 31 byte Interpretation.Int literals", async () => {
      const x = capture();
      const shape = calldata(tuple(word({ as: x })));
      for (const size of [1, 2, 4, 16, 31]) {
        const negBound = -(1n << BigInt(size * 8 - 1));
        const posBound = (1n << BigInt(size * 8 - 1)) - 2n;

        const aboveNeg = await storeScopeConfig({
          shape,
          rule: gt(int(x), int(iHex(negBound, size))),
        });
        assert.equal(
          await evaluate(
            aboveNeg,
            call("function fn(int256)", [negBound + 1n]),
          ),
          Status.Ok,
        );
        assert.equal(
          await evaluate(aboveNeg, call("function fn(int256)", [negBound])),
          Status.NotGreaterThan,
        );

        const abovePos = await storeScopeConfig({
          shape,
          rule: gt(int(x), int(iHex(posBound, size))),
        });
        assert.equal(
          await evaluate(
            abovePos,
            call("function fn(int256)", [posBound + 1n]),
          ),
          Status.Ok,
        );
        assert.equal(
          await evaluate(abovePos, call("function fn(int256)", [posBound])),
          Status.NotGreaterThan,
        );
      }
    });

    it("distinguishes int('0xff') (-1) from int('0x00ff') and unsigned gt(x, '0xff') (+255)", async () => {
      const x = capture();
      const shape = calldata(tuple(word({ as: x })));
      const aboveNeg1 = await storeScopeConfig({
        shape,
        rule: gt(int(x), int("0xff")),
      });
      const above255Int = await storeScopeConfig({
        shape,
        rule: gt(int(x), int("0x00ff")),
      });
      const above255Uint = await storeScopeConfig({
        shape,
        rule: gt(x, "0xff"),
      });
      assert.equal(
        await evaluate(aboveNeg1, call("function fn(int256)", [0n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(above255Int, call("function fn(int256)", [0n])),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(above255Uint, call("function fn(uint256)", [0n])),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(above255Int, call("function fn(int256)", [256n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(above255Uint, call("function fn(uint256)", [256n])),
        Status.Ok,
      );
    });

    it("compares mixed span and literal widths", async () => {
      const a = capture();
      const b = capture();
      const shape = calldata(tuple(buffer({ as: a }), buffer({ as: b })));
      // 0x9c = -100 (1 byte), 0xff9c = -100 (2 bytes)
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(gt(int(a), int("0x9c")), gt(int(b), int("0xff9c"))),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,bytes)", [iHex(-99n, 4), "0x9d"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,bytes)", [iHex(-100n, 4), "0x9d"]),
        ),
        Status.NotGreaterThan,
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
    const rule = gt(int(c), -1);
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
      Status.Malformed,
    );
  });
});
