import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { toFunctionSelector } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import {
  abs,
  add,
  and,
  bitmask,
  eq,
  every,
  gt,
  int,
  lt,
  mul,
  or,
  raw,
  ret,
  some,
  staticcall,
  sub,
  uint,
  withinAllowance,
} from "../rule.ts";
import { array, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { core, storeScopeConfig, evaluate, evaluateResult } =
  await setup(connection);

const target = await viem.deployContract("MockCallTarget");
const SEL_ECHO_UINT = toFunctionSelector("function echoUint(uint256)");

const FN_ONE = "function fn(uint256)";
const FN_TWO = "function fn(uint256, uint256)";
const FN_SIGNED = "function fn(int256)";
const FN_ARRAY = "function fn(uint256[])";

describe("Operands - Local", () => {
  after(async () => {
    await connection.close();
  });

  describe("interpretation", () => {
    it("reads as Uint in Equal, GreaterThan and LessThan", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: add(a, 1n, (sum) =>
          and(eq(sum, 11n), gt(sum, 10n), lt(sum, 12n)),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [10n])), Status.Ok);
      assert.equal(await evaluate(cfg, call(FN_ONE, [11n])), Status.NotEqual);
    });

    it("reads as Int: a result above int256.max is negative", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: abs(a, (magnitude) => lt(int(magnitude), 0n)),
      });

      // |int256.min| = 2 ** 255, which as an int256 is int256.min again
      assert.equal(
        await evaluate(cfg, call(FN_SIGNED, [-(2n ** 255n)])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_SIGNED, [-5n])),
        Status.NotLessThan,
      );
    });

    it("reads as Raw: one 32-byte word in Equal and Bitmask", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: add(a, 1n, (sum) =>
          and(
            eq(raw(sum), w32(0x0101)),
            bitmask(sum, w32(0xff00), w32(0x0100)),
          ),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [0x0100n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [0x0101n])),
        Status.NotEqual,
      );
    });
  });

  describe("scope", () => {
    it("nested value operators each bind a value, all in scope below", async () => {
      const a = capture();
      const b = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }), word({ as: b }))),
        rule: add(a, b, (sum) =>
          sub(a, b, (difference) =>
            mul(sum, difference, (product) =>
              and(eq(sum, 8n), eq(difference, 2n), eq(product, 16n)),
            ),
          ),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_TWO, [5n, 3n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [5n, 2n])),
        Status.NotEqual,
      );
    });

    it("siblings bind their own values", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: and(
          add(a, 1n, (sum) => eq(sum, 6n)),
          mul(a, 2n, (product) => eq(product, 10n)),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [5n])), Status.Ok);
    });

    it("the outer value is read again after an inner value operator is done", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: add(a, 1n, (sum) =>
          and(
            mul(sum, 2n, (product) => eq(product, 12n)),
            eq(sum, 6n),
            mul(sum, 3n, (product) => eq(product, 18n)),
          ),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [5n])), Status.Ok);
    });

    it("a failing branch of an Or leaves the outer value intact", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: add(a, 1n, (sum) =>
          or(
            mul(sum, 2n, (product) => eq(product, 0n)),
            eq(sum, 6n),
          ),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [5n])), Status.Ok);
      assert.equal(await evaluate(cfg, call(FN_ONE, [6n])), Status.OrViolation);
    });
  });

  describe("inside Some and Every", () => {
    it("is computed again for each element", async () => {
      const xs = capture();
      const x = capture();
      const shape = calldata(tuple(array({ as: xs }, word({ as: x }))));

      const all = await storeScopeConfig({
        shape,
        rule: every(
          xs,
          mul(x, 2n, (double) => gt(double, 9n)),
        ),
      });
      assert.equal(await evaluate(all, call(FN_ARRAY, [[5n, 6n]])), Status.Ok);
      assert.equal(
        await evaluate(all, call(FN_ARRAY, [[5n, 4n]])),
        Status.NotGreaterThan,
      );

      const any = await storeScopeConfig({
        shape,
        rule: some(
          xs,
          mul(x, 2n, (double) => eq(double, 8n)),
        ),
      });
      assert.equal(await evaluate(any, call(FN_ARRAY, [[5n, 4n]])), Status.Ok);
      assert.equal(
        await evaluate(any, call(FN_ARRAY, [[5n, 6n]])),
        Status.SomeViolation,
      );
    });

    it("an outer value stays in scope across the elements", async () => {
      const xs = capture();
      const x = capture();
      const limit = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(
          tuple(word({ as: limit }), array({ as: xs }, word({ as: x }))),
        ),
        rule: mul(limit, 2n, (cap) =>
          every(
            xs,
            add(x, 1n, (next) => lt(next, cap)),
          ),
        ),
      });
      const fn = "function fn(uint256, uint256[])";

      assert.equal(await evaluate(cfg, call(fn, [5n, [1n, 8n]])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(fn, [5n, [1n, 9n]])),
        Status.NotLessThan,
      );
    });

    it("each element consumes its own computed amount", async () => {
      const key = w32(0x7001);
      await core.write.setAllowance([key, 100n, 1n]);

      const xs = capture();
      const x = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
        rule: every(
          xs,
          mul(x, 2n, (double) => withinAllowance(key, double)),
        ),
      });

      const ok = await evaluateResult(cfg, call(FN_ARRAY, [[10n, 20n]]));
      assert.equal(ok.status, Status.Ok);
      assert.equal(ok.consumptions[0].consumed, 60n);

      assert.equal(
        await evaluate(cfg, call(FN_ARRAY, [[10n, 20n, 21n]])),
        Status.AllowanceExceeded,
      );
    });
  });

  describe("with Call", () => {
    it("a value operator inside a Call reads the return data", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint(a)],
          add(uint(ret(0)), 1n, (sum) => eq(sum, 43n)),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [42n])), Status.Ok);
      assert.equal(await evaluate(cfg, call(FN_ONE, [41n])), Status.NotEqual);
    });

    it("a Call inside a value operator takes the value as argument, with both in scope below", async () => {
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: add(a, 1n, (sum) =>
          staticcall(
            target.address,
            SEL_ECHO_UINT,
            [sum],
            and(eq(uint(ret(0)), sum), eq(sum, 43n)),
          ),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [42n])), Status.Ok);
      assert.equal(await evaluate(cfg, call(FN_ONE, [41n])), Status.NotEqual);
    });
  });
});
