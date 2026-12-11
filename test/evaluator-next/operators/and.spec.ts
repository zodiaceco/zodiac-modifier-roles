import assert from "node:assert/strict";
import { after, describe, it } from "node:test";

import { concat } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { and, eq, gt, lt, or } from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const a = capture();
const b = capture();
const shape = calldata(tuple(word({ as: a }), word({ as: b })));

describe("Operator - And", () => {
  after(async () => {
    await connection.close();
  });

  it("passes when all children pass", async () => {
    const rule = and(eq(a, w32(1)), eq(b, w32(2)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256,uint256)", [1n, 2n]),
      ),
      Status.Ok,
    );
  });

  it("fails on the first child and reports its status", async () => {
    const rule = and(gt(a, 10), eq(b, w32(2)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256,uint256)", [5n, 2n]),
      ),
      Status.NotGreaterThan,
    );
    // The second child would have failed differently
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256,uint256)", [5n, 3n]),
      ),
      Status.NotGreaterThan,
    );
  });

  it("fails on the second child after the first passes", async () => {
    const rule = and(eq(a, w32(1)), lt(b, 1));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256,uint256)", [1n, 2n]),
      ),
      Status.NotLessThan,
    );
  });

  it("reports Malformed from a child reading a zero capture", async () => {
    // The second branch needs two words, and gets one
    const first = capture();
    const secondA = capture();
    const secondB = capture();
    const shape = buffer(
      buffer({ leadingBytes: 4 }, tuple(word({ as: first }))),
      buffer(
        { leadingBytes: 4 },
        tuple(word({ as: secondA }), word({ as: secondB })),
      ),
    );
    const rule = and(eq(first, w32(7)), eq(secondB, w32(7)));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
      Status.Malformed,
    );
  });

  it("nests inside Or and And", async () => {
    const rule = and(or(eq(a, w32(9)), eq(a, w32(1))), and(eq(b, w32(2))));
    const scopeConfig = await storeScopeConfig({ shape, rule });
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256,uint256)", [1n, 2n]),
      ),
      Status.Ok,
    );
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256,uint256)", [3n, 2n]),
      ),
      Status.OrViolation,
    );
    assert.equal(
      await evaluate(
        scopeConfig,
        call("function fn(uint256,uint256)", [1n, 3n]),
      ),
      Status.NotEqual,
    );
  });
});
