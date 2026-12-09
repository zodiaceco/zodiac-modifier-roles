import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { toFunctionSelector, zeroAddress, type Address, type Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import {
  add,
  and,
  divUp,
  eq,
  gt,
  mul,
  or,
  price,
  ret,
  staticcall,
  sub,
  uint,
  withinAllowance,
  withinRatio,
  type Body,
} from "../rule.ts";
import {
  buffer,
  calldata,
  capture,
  tuple,
  word,
  type Capture,
} from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { core, storeScopeConfig, evaluate, evaluateResult } =
  await setup(connection);

const FN_ONE = "function fn(uint256)";
const FN_TWO = "function fn(uint256, uint256)";
const FN_THREE = "function fn(uint256, uint256, uint256)";
const FN_BYTES = "function fn(bytes)";

const ONE = 10n ** 18n;

/** Passes when the price `adapter` reports is `expected`. */
const priceEquals = (adapter: Address, expected: bigint) =>
  storeScopeConfig({
    shape: buffer(),
    rule: price(adapter, "0x", (p) => eq(p, expected)),
  });

describe("Operator - Price", () => {
  after(async () => {
    await connection.close();
  });

  describe("price", () => {
    it("binds the 18-decimal price the adapter reports", async () => {
      const adapter = await viem.deployContract("MockPricing", [2000n * ONE]);

      assert.equal(
        await evaluate(await priceEquals(adapter.address, 2000n * ONE), "0x"),
        Status.Ok,
      );
      assert.equal(
        await evaluate(await priceEquals(adapter.address, 2001n * ONE), "0x"),
        Status.NotEqual,
      );
    });

    it("forwards params to getPrice (literal, capture, empty, return word)", async () => {
      const adapter = await viem.deployContract("MockPricingParameterized");
      const emptyOnly = await viem.deployContract("MockPricingEmptyParams", [
        5n * ONE,
      ]);
      const target = await viem.deployContract("MockCallTarget");
      await adapter.write.setPrice(["0xaa", 2n * ONE]);
      await adapter.write.setPrice(["0xbb", 3n * ONE]);
      await adapter.write.setPrice([w32(0xcc), 4n * ONE]);

      const literal = await storeScopeConfig({
        shape: buffer(),
        rule: price(adapter.address, "0xaa", (p) => eq(p, 2n * ONE)),
      });
      assert.equal(await evaluate(literal, "0x"), Status.Ok);

      const params = capture();
      const captured = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: params }))),
        rule: price(adapter.address, params, (p) => eq(p, 3n * ONE)),
      });
      assert.equal(
        await evaluate(captured, call(FN_BYTES, ["0xbb"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(captured, call(FN_BYTES, ["0xaa"])),
        Status.NotEqual,
      );

      const empty = await storeScopeConfig({
        shape: buffer(),
        rule: price(emptyOnly.address, "0x", (p) => eq(p, 5n * ONE)),
      });
      assert.equal(await evaluate(empty, "0x"), Status.Ok);

      const returned = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          toFunctionSelector("function echoUint(uint256)"),
          [uint(0xccn)],
          price(adapter.address, ret(0), (p) => eq(p, 4n * ONE)),
        ),
      });
      assert.equal(await evaluate(returned, "0x"), Status.Ok);
    });
  });

  describe("adapter failures", () => {
    it("PricingAdapterNotAContract when the address has no code (the zero address included)", async () => {
      const eoa: Address = "0x000000000000000000000000000000000000dead";

      for (const adapter of [eoa, zeroAddress]) {
        assert.equal(
          await evaluate(await priceEquals(adapter, ONE), "0x"),
          Status.PricingAdapterNotAContract,
        );
      }
    });

    it("PricingAdapterReverted when getPrice is missing or reverts", async () => {
      const noInterface = await viem.deployContract("MockPricingNoInterface");
      const reverting = await viem.deployContract("MockPricingReverting");

      for (const adapter of [noInterface.address, reverting.address]) {
        assert.equal(
          await evaluate(await priceEquals(adapter, ONE), "0x"),
          Status.PricingAdapterReverted,
        );
      }
    });

    it("PricingAdapterInvalidResult when the return is not one word", async () => {
      const wrongReturn = await viem.deployContract("MockPricingWrongReturn");
      const [wallet] = await viem.getWalletClients();
      const publicClient = await viem.getPublicClient();
      // 1-byte STOP contract: staticcall succeeds with 0-byte returnData
      const hash = await wallet.sendTransaction({
        data: "0x6001600c60003960016000f300",
      });
      const { contractAddress: emptyReturn } =
        await publicClient.waitForTransactionReceipt({ hash });
      assert.ok(emptyReturn);

      for (const adapter of [wrongReturn.address, emptyReturn]) {
        assert.equal(
          await evaluate(await priceEquals(adapter, ONE), "0x"),
          Status.PricingAdapterInvalidResult,
        );
      }
    });

    it("PricingAdapterZeroPrice when the price is 0", async () => {
      const zeroPrice = await viem.deployContract("MockPricing", [0n]);

      assert.equal(
        await evaluate(await priceEquals(zeroPrice.address, 0n), "0x"),
        Status.PricingAdapterZeroPrice,
      );
    });

    it("a failing adapter inside an Or lets a passing sibling win", async () => {
      const reverting = await viem.deployContract("MockPricingReverting");
      const a = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: a }))),
        rule: or(
          price(reverting.address, "0x", (p) => gt(p, 0n)),
          eq(uint(a), 42n),
        ),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [42n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [41n])),
        Status.OrViolation,
      );
    });
  });

  describe("malformed operands", () => {
    it("uncaptured params are Malformed", async () => {
      const adapter = await viem.deployContract("MockPricing", [ONE]);
      const missed = capture();
      const cfg = await storeScopeConfig({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(word({ as: missed }), word())),
          buffer({ leadingBytes: 4 }, tuple(word())),
        ),
        rule: price(adapter.address, missed, (p) => gt(p, 0n)),
      });

      assert.equal(await evaluate(cfg, call(FN_ONE, [42n])), Status.Malformed);
    });
  });

  describe("priced amounts as plain values", () => {
    it("a trade size floor in USD, with no allowance involved", async () => {
      const ethUsd = await viem.deployContract("MockPricing", [2000n * ONE]);
      const amount = capture();
      // amount (18 decimals) × price (18 decimals) > $10,000
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: amount }))),
        rule: price(ethUsd.address, "0x", (p) =>
          mul(amount, p, (usd) => gt(usd, 10_000n * ONE * ONE)),
        ),
      });

      assert.equal(
        await evaluate(cfg, call(FN_ONE, [5n * ONE + 1n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [5n * ONE])),
        Status.NotGreaterThan,
      );
    });

    it("the sum of two priced inputs against a priced output (two-sided deposit)", async () => {
      const adapter = await viem.deployContract("MockPricingParameterized");
      await adapter.write.setPrice(["0x00", 2000n * ONE]); // token0
      await adapter.write.setPrice(["0x01", 1n * ONE]); // token1
      await adapter.write.setPrice(["0x02", 100n * ONE]); // LP token

      const amount0 = capture();
      const amount1 = capture();
      const minLpOut = capture();
      const valueOf = (token: Hex, amount: Capture, body: Body) =>
        price(adapter.address, token, (p) => mul(amount, p, body));

      // value(minLpOut) is at least 99% of value(amount0) + value(amount1)
      const cfg = await storeScopeConfig({
        shape: calldata(
          tuple(
            word({ as: amount0 }),
            word({ as: amount1 }),
            word({ as: minLpOut }),
          ),
        ),
        rule: valueOf("0x00", amount0, (value0) =>
          valueOf("0x01", amount1, (value1) =>
            add(value0, value1, (valueIn) =>
              valueOf("0x02", minLpOut, (valueOut) =>
                withinRatio(valueIn, valueOut, { minBps: 9900 }),
              ),
            ),
          ),
        ),
      });

      // 1 token0 ($2000) + 2000 token1 ($2000) = $4000 = 40 LP
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [1n, 2000n, 40n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [1n, 2000n, 39n])),
        Status.RatioBelowMin,
      );
    });

    it("a slippage budget: the priced loss of a swap consumes an allowance, a gain consumes nothing", async () => {
      const adapter = await viem.deployContract("MockPricingParameterized");
      await adapter.write.setPrice(["0x00", 1000n * ONE]); // tokenIn
      await adapter.write.setPrice(["0x01", 1n * ONE]); // tokenOut

      const key = w32(0x51);
      await core.write.setAllowance([key, 100n, 1n]);

      const amountIn = capture();
      const minOut = capture();
      // loss = value(amountIn) - value(minOut), in whole USD. On a gain the
      // Sub fails as ValueOutOfRange, and the other branch of the Or passes.
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: amountIn }), word({ as: minOut }))),
        rule: price(adapter.address, "0x00", (priceIn) =>
          price(adapter.address, "0x01", (priceOut) =>
            mul(amountIn, priceIn, (valueIn) =>
              mul(minOut, priceOut, (valueOut) =>
                and(
                  withinRatio(valueIn, valueOut, { minBps: 9500 }),
                  or(
                    sub(valueIn, valueOut, (loss) =>
                      divUp(loss, ONE, (lossUsd) =>
                        withinAllowance(key, lossUsd),
                      ),
                    ),
                    gt(valueOut, valueIn),
                  ),
                ),
              ),
            ),
          ),
        ),
      });

      // 1 in ($1000) for 975 out: $25 of the $100 budget
      const loss = await evaluateResult(cfg, call(FN_TWO, [1n, 975n]));
      assert.equal(loss.status, Status.Ok);
      assert.equal(loss.consumptions[0].consumed, 25n);

      // A gain consumes nothing
      const gain = await evaluateResult(cfg, call(FN_TWO, [1n, 1100n]));
      assert.equal(gain.status, Status.Ok);
      assert.equal(gain.consumptions.length, 0);

      // 6 in ($6000) for 5880 out: 98%, but $120 is over the budget
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [6n, 5880n])),
        Status.OrViolation,
      );
      // 1 in for 940 out: $60 is within the budget, but 94% is below 95%
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1n, 940n])),
        Status.RatioBelowMin,
      );
    });
  });
});
