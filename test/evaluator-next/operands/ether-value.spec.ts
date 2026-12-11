import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, maxUint256 } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { and, eq, etherValue, every, gt, int, lt, uint } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const opaque = buffer();

describe("Operands - EtherValue", () => {
  after(async () => {
    await connection.close();
  });

  it("eq(etherValue, 0) passes for a call with no value", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: opaque,
      rule: eq(etherValue, w32(0)),
    });
    assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
    assert.equal(
      await evaluate(scopeConfig, "0x", { value: 1n }),
      Status.NotEqual,
    );
  });

  it("eq(etherValue, literal) passes on the exact value", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: opaque,
      rule: eq(etherValue, w32(1000)),
    });
    assert.equal(
      await evaluate(scopeConfig, "0x", { value: 1000n }),
      Status.Ok,
    );
  });

  it("eq(etherValue, literal) fails as NotEqual on a different value", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: opaque,
      rule: eq(etherValue, w32(1000)),
    });
    assert.equal(
      await evaluate(scopeConfig, "0x", { value: 999n }),
      Status.NotEqual,
    );
    assert.equal(
      await evaluate(scopeConfig, "0x", { value: 1001n }),
      Status.NotEqual,
    );
  });

  it("gt / lt against a literal bound, at and around the bound", async () => {
    const gtScope = await storeScopeConfig({
      shape: opaque,
      rule: gt(etherValue, 1000n),
    });
    assert.equal(await evaluate(gtScope, "0x", { value: 1001n }), Status.Ok);
    assert.equal(
      await evaluate(gtScope, "0x", { value: 1000n }),
      Status.NotGreaterThan,
    );
    assert.equal(
      await evaluate(gtScope, "0x", { value: 999n }),
      Status.NotGreaterThan,
    );

    const ltScope = await storeScopeConfig({
      shape: opaque,
      rule: lt(etherValue, 1000n),
    });
    assert.equal(await evaluate(ltScope, "0x", { value: 999n }), Status.Ok);
    assert.equal(
      await evaluate(ltScope, "0x", { value: 1000n }),
      Status.NotLessThan,
    );
    assert.equal(
      await evaluate(ltScope, "0x", { value: 1001n }),
      Status.NotLessThan,
    );
  });

  it("handles maxUint256 and signed comparisons", async () => {
    const eqMax = await storeScopeConfig({
      shape: opaque,
      rule: eq(etherValue, w32(maxUint256)),
    });
    assert.equal(await evaluate(eqMax, "0x", { value: maxUint256 }), Status.Ok);
    assert.equal(
      await evaluate(eqMax, "0x", { value: maxUint256 - 1n }),
      Status.NotEqual,
    );

    const eqMaxUint = await storeScopeConfig({
      shape: opaque,
      rule: eq(uint(etherValue), maxUint256),
    });
    assert.equal(
      await evaluate(eqMaxUint, "0x", { value: maxUint256 }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(eqMaxUint, "0x", { value: maxUint256 - 1n }),
      Status.NotEqual,
    );

    // Explicit Interpretation.Int reinterprets the 32-byte word in two's complement
    const intGtNeg = await storeScopeConfig({
      shape: opaque,
      rule: gt(int(etherValue), -1n),
    });
    assert.equal(await evaluate(intGtNeg, "0x", { value: 0n }), Status.Ok);
    assert.equal(
      await evaluate(intGtNeg, "0x", { value: maxUint256 }),
      Status.NotGreaterThan,
    );

    const intLtZero = await storeScopeConfig({
      shape: opaque,
      rule: lt(int(etherValue), 0n),
    });
    assert.equal(
      await evaluate(intLtZero, "0x", { value: maxUint256 }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(intLtZero, "0x", { value: 0n }),
      Status.NotLessThan,
    );

    const intEqNeg1 = await storeScopeConfig({
      shape: opaque,
      rule: eq(int(etherValue), -1n),
    });
    assert.equal(
      await evaluate(intEqNeg1, "0x", { value: maxUint256 }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(intEqNeg1, "0x", { value: 0n }),
      Status.NotEqual,
    );
  });

  it("lt(etherValue, shorter literal) zero-extends the literal", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: opaque,
      rule: lt(etherValue, "0x0a"),
    });
    assert.equal(await evaluate(scopeConfig, "0x", { value: 9n }), Status.Ok);
    assert.equal(
      await evaluate(scopeConfig, "0x", { value: 10n }),
      Status.NotLessThan,
    );
  });

  it("gt(literal, etherValue) with the value on the right", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: opaque,
      rule: gt(1000n, etherValue),
    });
    assert.equal(await evaluate(scopeConfig, "0x", { value: 999n }), Status.Ok);
    assert.equal(
      await evaluate(scopeConfig, "0x", { value: 1000n }),
      Status.NotGreaterThan,
    );
  });

  it("lt(etherValue, capture) bounds the value by a calldata word", async () => {
    const maxValue = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(word({ as: maxValue }))),
      rule: lt(etherValue, maxValue),
    });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(uint256)", [500n]), {
        value: 499n,
      }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call("function fn(uint256)", [500n]), {
        value: 500n,
      }),
      Status.NotLessThan,
    );
  });

  it("eq(etherValue, capture) fails as NotEqual against a non-word buffer", async () => {
    const buf = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(buffer({ as: buf }))),
      rule: eq(etherValue, buf),
    });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(bytes)", ["0x2a"]), {
        value: 42n,
      }),
      Status.NotEqual,
    );
  });

  it("fails as Malformed against a zero capture", async () => {
    const live = capture();
    const dead = capture();
    const shape = buffer(
      buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
      buffer({ leadingBytes: 4 }, tuple(word(), word({ as: dead }))),
    );
    const scopeConfig = await storeScopeConfig({
      shape,
      rule: lt(etherValue, dead),
    });
    assert.equal(
      await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)]), {
        value: 1n,
      }),
      Status.Malformed,
    );
  });

  it("still fails as Malformed when calldata does not fit the shape", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(word())),
      rule: eq(etherValue, w32(10)),
    });
    assert.equal(
      await evaluate(scopeConfig, "0x1234", { value: 10n }),
      Status.Malformed,
    );
  });

  it("is the same on every iteration of Every", async () => {
    const items = capture();
    const item = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(array({ as: items }, word({ as: item })))),
      rule: every(items, lt(item, etherValue)),
    });
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256[])", [[10n, 49n]]),
        { value: 50n },
      ),
      Status.Ok,
    );
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256[])", [[10n, 50n]]),
        { value: 50n },
      ),
      Status.NotLessThan,
    );
  });

  it("two etherValue operands in one rule read the same value", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: opaque,
      rule: and(gt(etherValue, 10n), lt(etherValue, 20n)),
    });
    assert.equal(await evaluate(scopeConfig, "0x", { value: 15n }), Status.Ok);
    assert.equal(
      await evaluate(scopeConfig, "0x", { value: 10n }),
      Status.NotGreaterThan,
    );
    assert.equal(
      await evaluate(scopeConfig, "0x", { value: 20n }),
      Status.NotLessThan,
    );
  });
});
