import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, maxUint256, numberToHex } from "viem";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { and, lt } from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const uHex = (value: bigint, size: number): Hex => numberToHex(value, { size });

describe("Operator - LessThan", () => {
  after(async () => {
    await connection.close();
  });

  describe("Word", () => {
    const x = capture();
    const shape = calldata(tuple(word({ as: x })));

    it("compares a uint256", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 100),
      });
      const run = (value: bigint) =>
        evaluate(scopeConfig, call("function fn(uint256)", [value]));

      assert.equal(await run(99n), Status.Ok);
      assert.equal(await run(100n), Status.NotLessThan);
      assert.equal(await run(101n), Status.NotLessThan);
    });

    it("compares a uint8, right-aligned by the ABI", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 100),
      });
      const run = (value: number) =>
        evaluate(scopeConfig, call("function fn(uint8)", [value]));

      assert.equal(await run(99), Status.Ok);
      assert.equal(await run(100), Status.NotLessThan);
      assert.equal(await run(101), Status.NotLessThan);
    });

    it("reads a left-aligned bytes4 as a large number", async () => {
      // bytes4(0x00000001) sits at bits 224..255 = 2^224
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 1n << 224n),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes4)", ["0x00000000"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes4)", ["0x00000001"]),
        ),
        Status.NotLessThan,
      );
    });

    it("reads a negative int256 as a large number", async () => {
      // int256(-1) is uint256.max
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, maxUint256),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(int256)", [0n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call("function fn(int256)", [-1n])),
        Status.NotLessThan,
      );
    });
  });

  describe("Buffer shorter than a word", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("compares 1 byte", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 100),
      });
      const run = (payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      assert.equal(await run("0x01"), Status.Ok);
      assert.equal(await run("0x63"), Status.Ok);
      assert.equal(await run("0x64"), Status.NotLessThan);
      assert.equal(await run("0xff"), Status.NotLessThan);
    });

    it("compares 2, 4, 16 and 31 bytes", async () => {
      for (const size of [2, 4, 16, 31]) {
        const max = (1n << BigInt(size * 8)) - 1n;
        const mid = max / 2n;
        const scopeConfig = await storeScopeConfig({
          shape,
          rule: lt(x, mid),
        });
        const run = (value: bigint) =>
          evaluate(
            scopeConfig,
            call("function fn(bytes)", [uHex(value, size)]),
          );

        assert.equal(await run(0n), Status.Ok);
        assert.equal(await run(mid - 1n), Status.Ok);
        assert.equal(await run(mid), Status.NotLessThan);
        assert.equal(await run(max), Status.NotLessThan);
      }
    });

    it("ignores leading zero bytes (0x0001 equals 0x01)", async () => {
      const belowTwo = await storeScopeConfig({
        shape,
        rule: lt(x, 2),
      });
      const belowOne = await storeScopeConfig({
        shape,
        rule: lt(x, 1),
      });
      const run = (scopeConfig: `0x${string}`, payload: Hex) =>
        evaluate(scopeConfig, call("function fn(bytes)", [payload]));

      assert.equal(await run(belowTwo, "0x01"), Status.Ok);
      assert.equal(await run(belowTwo, "0x0001"), Status.Ok);
      assert.equal(await run(belowOne, "0x01"), Status.NotLessThan);
      assert.equal(await run(belowOne, "0x0001"), Status.NotLessThan);
    });

    it("does not read past the payload into its padding", async () => {
      // 0x01 padded to 32 bytes would be 0x0100...00 if not shifted
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 2),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0x01"])),
        Status.Ok,
      );
    });

    it("does not read past the payload into the next parameter", async () => {
      const payload = capture();
      const twoParams = calldata(tuple(buffer({ as: payload }), word()));
      const scopeConfig = await storeScopeConfig({
        shape: twoParams,
        rule: lt(payload, 2),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,uint256)", ["0x01", maxUint256]),
        ),
        Status.Ok,
      );
    });
  });

  describe("Buffer of one word", () => {
    const x = capture();
    const shape = calldata(tuple(buffer({ as: x })));

    it("compares 32 bytes", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 100),
      });
      const run = (value: bigint) =>
        evaluate(scopeConfig, call("function fn(bytes)", [w32(value)]));

      assert.equal(await run(99n), Status.Ok);
      assert.equal(await run(100n), Status.NotLessThan);
      assert.equal(await run(101n), Status.NotLessThan);
    });

    it("compares at uint256.max", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, maxUint256),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [w32(maxUint256 - 1n)]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [w32(maxUint256)]),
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
        rule: lt(x, maxUint256),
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
        rule: lt(x, 100),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [concat([w32(99), w32(99)])]),
        ),
        Status.Malformed,
      );
    });

    it("fails with Malformed on 33 bytes with a leading zero byte", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, maxUint256),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [concat(["0x00", w32(1)])]),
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
        rule: lt(x, 100),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0x"])),
        Status.Malformed,
      );
    });

    it("fails with Malformed on an empty payload against a compValue of zero", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 0),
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

    it("fails when equal", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 100),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256)", [100n])),
        Status.NotLessThan,
      );
    });

    it("zero against zero", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, 0),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256)", [0n])),
        Status.NotLessThan,
      );
    });

    it("uint256.max against uint256.max - 1", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: lt(x, maxUint256),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256)", [maxUint256 - 1n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256)", [maxUint256])),
        Status.NotLessThan,
      );
    });
  });

  describe("Short compValue", () => {
    it("zero-extends 1, 2, 4, 16 and 31 byte compValues", async () => {
      const x = capture();
      const shape = calldata(tuple(word({ as: x })));
      for (const size of [1, 2, 4, 16, 31]) {
        const bound = (1n << BigInt(size * 8)) - 1n;
        const scopeConfig = await storeScopeConfig({
          shape,
          rule: lt(x, uHex(bound, size)),
        });
        assert.equal(
          await evaluate(
            scopeConfig,
            call("function fn(uint256)", [bound - 1n]),
          ),
          Status.Ok,
        );
        assert.equal(
          await evaluate(scopeConfig, call("function fn(uint256)", [bound])),
          Status.NotLessThan,
        );
      }
    });

    it("compares mixed span and compValue widths", async () => {
      const a = capture();
      const b = capture();
      const shape = calldata(tuple(buffer({ as: a }), buffer({ as: b })));
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(lt(a, "0x64"), lt(b, "0x0064")),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,bytes)", ["0x00000063", "0x63"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes,bytes)", ["0x00000064", "0x63"]),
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
    const rule = lt(c, maxUint256);
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
      Status.Malformed,
    );
  });
});
