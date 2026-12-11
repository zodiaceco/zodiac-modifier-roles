import assert from "node:assert/strict";
import { after, describe, it } from "node:test";

import { concat } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { eq, or } from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const x = capture();
const shape = calldata(tuple(word({ as: x })));

describe("Operator - Or", () => {
  after(async () => {
    await connection.close();
  });

  it("passes when the first child passes", async () => {
    const rule = or(eq(x, w32(1)), eq(x, w32(2)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(uint256)", [1n])),
      Status.Ok,
    );
  });

  it("passes when the second child passes after the first fails", async () => {
    const rule = or(eq(x, w32(1)), eq(x, w32(2)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(uint256)", [2n])),
      Status.Ok,
    );
  });

  it("fails with OrViolation when all children fail", async () => {
    const rule = or(eq(x, w32(1)), eq(x, w32(2)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(uint256)", [3n])),
      Status.OrViolation,
    );
  });

  it("passes on the surviving variant branch, after a zero capture", async () => {
    // One word: the first branch does not fit, and its child comes first
    // Two readings of the calldata: two words, or one
    const a = capture();
    const b = capture();
    const c = capture();
    const shape = buffer(
      buffer({ leadingBytes: 4 }, tuple(word({ as: a }), word({ as: b }))),
      buffer({ leadingBytes: 4 }, tuple(word({ as: c }))),
    );
    const rule = or(eq(a, w32(7)), eq(c, w32(7)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
      Status.Ok,
    );
  });

  it("fails with OrViolation when no variant branch fits", async () => {
    // Two readings of the calldata: two words, or one
    const a = capture();
    const b = capture();
    const c = capture();
    const shape = buffer(
      buffer({ leadingBytes: 4 }, tuple(word({ as: a }), word({ as: b }))),
      buffer({ leadingBytes: 4 }, tuple(word({ as: c }))),
    );
    const rule = or(eq(a, w32(7)), eq(c, w32(7)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(await evaluate(scopeConfig, "0xaabbccdd"), Status.OrViolation);
  });

  it("does not fall through malformed calldata outside a variant", async () => {
    const a = capture();
    const b = capture();
    const shape = calldata(tuple(word({ as: a }), word({ as: b })));
    const rule = or(eq(a, w32(7)), eq(a, w32(8)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
      Status.Malformed,
    );
  });
});
