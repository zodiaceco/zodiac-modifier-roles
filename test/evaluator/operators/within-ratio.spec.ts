import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  maxUint256,
  pad,
  toFunctionSelector,
  zeroAddress,
  type Address,
} from "viem";

import { network } from "../../network.ts";
import { Status, call, setup } from "../helpers.ts";
import {
  eq,
  int,
  Operator,
  or,
  ret,
  staticcall,
  uint,
  withinRatio,
  type WithinRatioOptions,
} from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { storeCondition, storeRejectedRule, evaluate } = await setup(connection);

const FN_ONE = "function fn(uint256)";
const FN_TWO = "function fn(uint256, uint256)";
const FN_THREE = "function fn(uint256, uint256, uint256)";
const FN_BYTES = "function fn(bytes)";

const twoWords = (options: WithinRatioOptions, store = storeCondition) => {
  const ref = capture();
  const rel = capture();
  return store({
    shape: calldata(tuple(word({ as: ref }), word({ as: rel }))),
    rule: withinRatio(ref, rel, options),
  });
};

describe("Operator - WithinRatio", () => {
  after(async () => {
    await connection.close();
  });

  describe("ratio bounds (4 operands)", () => {
    it("max: passes at and below the bound, RatioAboveMax above", async () => {
      const cfg = await twoWords({ maxBps: 9500 });

      assert.equal(await evaluate(cfg, call(FN_TWO, [1000n, 950n])), Status.Ok);
      assert.equal(await evaluate(cfg, call(FN_TWO, [1000n, 800n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1000n, 951n])),
        Status.RatioAboveMax,
      );
    });

    it("min: passes at and above the bound, RatioBelowMin below", async () => {
      const cfg = await twoWords({ minBps: 9000 });

      assert.equal(await evaluate(cfg, call(FN_TWO, [1000n, 900n])), Status.Ok);
      assert.equal(await evaluate(cfg, call(FN_TWO, [1000n, 950n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1000n, 899n])),
        Status.RatioBelowMin,
      );
    });

    it("a bound of 0 is disabled (min, then max)", async () => {
      const maxOnly = await twoWords({ minBps: 0, maxBps: 10000 });
      assert.equal(
        await evaluate(maxOnly, call(FN_TWO, [1000n, 1n])),
        Status.Ok,
      );

      const minOnly = await twoWords({ minBps: 1000, maxBps: 0 });
      assert.equal(
        await evaluate(minOnly, call(FN_TWO, [1000n, 50000n])),
        Status.Ok,
      );
    });

    it("both bounds together, including min == max as an exact match", async () => {
      const band = await twoWords({ minBps: 9000, maxBps: 11000 });
      assert.equal(
        await evaluate(band, call(FN_TWO, [1000n, 899n])),
        Status.RatioBelowMin,
      );
      assert.equal(
        await evaluate(band, call(FN_TWO, [1000n, 900n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(band, call(FN_TWO, [1000n, 1100n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(band, call(FN_TWO, [1000n, 1101n])),
        Status.RatioAboveMax,
      );

      const exact = await twoWords({ minBps: 10000, maxBps: 10000 });
      assert.equal(
        await evaluate(exact, call(FN_TWO, [1000n, 1000n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(exact, call(FN_TWO, [1000n, 999n])),
        Status.RatioBelowMin,
      );
      assert.equal(
        await evaluate(exact, call(FN_TWO, [1000n, 1001n])),
        Status.RatioAboveMax,
      );
    });

    it("compares without truncation (sub-bps differences on either side of a bound)", async () => {
      const cfg = await twoWords({ minBps: 9900, maxBps: 10100 });
      const base = 10n ** 18n;

      // Exact min (99%) vs 1 wei below min (98.9999999999999999%)
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [base, (base * 99n) / 100n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [base, (base * 99n) / 100n - 1n])),
        Status.RatioBelowMin,
      );

      // Exact max (101%) vs 1 wei above max (101.0000000000000001%)
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [base, (base * 101n) / 100n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [base, (base * 101n) / 100n + 1n])),
        Status.RatioAboveMax,
      );

      // Tiny amounts: 2 / 1 = 20,000 bps > 10,100 bps (never truncated to 0)
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1n, 2n])),
        Status.RatioAboveMax,
      );
    });
  });

  describe("zero amounts", () => {
    it("RatioZeroReference whenever reference is 0 (0 / 0, min only, max only, both, scaled and priced)", async () => {
      const both = await twoWords({ minBps: 9000, maxBps: 11000 });
      assert.equal(
        await evaluate(both, call(FN_TWO, [0n, 0n])),
        Status.RatioZeroReference,
      );
      assert.equal(
        await evaluate(both, call(FN_TWO, [0n, 1n])),
        Status.RatioZeroReference,
      );

      const minOnly = await twoWords({ minBps: 1000 });
      assert.equal(
        await evaluate(minOnly, call(FN_TWO, [0n, 0n])),
        Status.RatioZeroReference,
      );
      assert.equal(
        await evaluate(minOnly, call(FN_TWO, [0n, 5n])),
        Status.RatioZeroReference,
      );

      const maxOnly = await twoWords({ maxBps: 10000 });
      assert.equal(
        await evaluate(maxOnly, call(FN_TWO, [0n, 0n])),
        Status.RatioZeroReference,
      );
      assert.equal(
        await evaluate(maxOnly, call(FN_TWO, [0n, 1n])),
        Status.RatioZeroReference,
      );

      const ethPrice = await viem.deployContract("MockPricing", [
        2000n * 10n ** 18n,
      ]);
      const scaledPriced = await twoWords({
        minBps: 9900,
        maxBps: 10100,
        refDecimals: 6,
        relDecimals: 18,
        refAdapter: ethPrice.address,
      });
      assert.equal(
        await evaluate(scaledPriced, call(FN_TWO, [0n, 0n])),
        Status.RatioZeroReference,
      );
    });

    it("0 relative against a non-zero reference is below min (or passes when min is disabled)", async () => {
      const withMin = await twoWords({ minBps: 9000, maxBps: 11000 });
      assert.equal(
        await evaluate(withMin, call(FN_TWO, [100n, 0n])),
        Status.RatioBelowMin,
      );

      const maxOnly = await twoWords({ maxBps: 11000 });
      assert.equal(
        await evaluate(maxOnly, call(FN_TWO, [100n, 0n])),
        Status.Ok,
      );
    });
  });

  describe("decimal scaling (6 operands)", () => {
    it("reference has more decimals than relative", async () => {
      const cfg = await twoWords({
        minBps: 9900,
        maxBps: 10100,
        refDecimals: 18,
        relDecimals: 6,
      });

      assert.equal(
        await evaluate(
          cfg,
          call(FN_TWO, [1000n * 10n ** 18n, 1000n * 10n ** 6n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          cfg,
          call(FN_TWO, [1000n * 10n ** 18n, 989n * 10n ** 6n]),
        ),
        Status.RatioBelowMin,
      );
      assert.equal(
        await evaluate(
          cfg,
          call(FN_TWO, [1000n * 10n ** 18n, 1011n * 10n ** 6n]),
        ),
        Status.RatioAboveMax,
      );
    });

    it("relative has more decimals than reference", async () => {
      const cfg = await twoWords({
        minBps: 9900,
        maxBps: 10100,
        refDecimals: 6,
        relDecimals: 27,
      });

      assert.equal(
        await evaluate(
          cfg,
          call(FN_TWO, [1000n * 10n ** 6n, 1000n * 10n ** 27n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          cfg,
          call(FN_TWO, [1000n * 10n ** 6n, 1011n * 10n ** 27n]),
        ),
        Status.RatioAboveMax,
      );
    });

    it("reads the decimals of either side from a capture", async () => {
      const decimals = capture();
      const shape = calldata(tuple(word({ as: decimals })));
      const bounds = { minBps: 10000, maxBps: 10000 };

      const ofRef = await storeCondition({
        shape,
        rule: withinRatio(5000n, 5n, { ...bounds, refDecimals: decimals }),
      });
      assert.equal(await evaluate(ofRef, call(FN_ONE, [3n])), Status.Ok);
      assert.equal(
        await evaluate(ofRef, call(FN_ONE, [2n])),
        Status.RatioBelowMin,
      );

      const ofRel = await storeCondition({
        shape,
        rule: withinRatio(5n, 5000n, { ...bounds, relDecimals: decimals }),
      });
      assert.equal(await evaluate(ofRel, call(FN_ONE, [3n])), Status.Ok);
      assert.equal(
        await evaluate(ofRel, call(FN_ONE, [2n])),
        Status.RatioAboveMax,
      );
    });

    it("equal decimals change nothing", async () => {
      const cfg = await twoWords({
        minBps: 10000,
        maxBps: 10000,
        refDecimals: 18,
        relDecimals: 18,
      });

      assert.equal(
        await evaluate(cfg, call(FN_TWO, [12345n, 12345n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [12345n, 12344n])),
        Status.RatioBelowMin,
      );
    });
  });

  describe("price adapters (8 and 10 operands)", () => {
    it("prices the reference side only", async () => {
      const ethPrice = await viem.deployContract("MockPricing", [
        2000n * 10n ** 18n,
      ]);
      const cfg = await twoWords({
        minBps: 9900,
        maxBps: 10100,
        refDecimals: 18,
        relDecimals: 6,
        refAdapter: ethPrice.address,
      });

      // 1 ETH ($2000) vs 2000 USDC -> 100%
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [10n ** 18n, 2000n * 10n ** 6n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [10n ** 18n, 2021n * 10n ** 6n])),
        Status.RatioAboveMax,
      );
    });

    it("prices the relative side only", async () => {
      const ethPrice = await viem.deployContract("MockPricing", [
        2000n * 10n ** 18n,
      ]);
      const cfg = await twoWords({
        minBps: 9900,
        maxBps: 10100,
        refDecimals: 6,
        relDecimals: 18,
        relAdapter: ethPrice.address,
      });

      // 2000 USDC vs 1 ETH ($2000) -> 100%
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [2000n * 10n ** 6n, 10n ** 18n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          cfg,
          call(FN_TWO, [2000n * 10n ** 6n, 98n * 10n ** 16n]),
        ),
        Status.RatioBelowMin,
      );
    });

    it("prices both sides, combined with different decimals", async () => {
      const btcPrice = await viem.deployContract("MockPricing", [
        50000n * 10n ** 18n,
      ]);
      const ethPrice = await viem.deployContract("MockPricing", [
        2500n * 10n ** 18n,
      ]);
      const cfg = await twoWords({
        minBps: 9900,
        maxBps: 10100,
        refDecimals: 8,
        relDecimals: 18,
        refAdapter: btcPrice.address,
        relAdapter: ethPrice.address,
      });

      // 1 WBTC ($50k) vs 20 ETH ($50k) -> 100%
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [10n ** 8n, 20n * 10n ** 18n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [10n ** 8n, 21n * 10n ** 18n])),
        Status.RatioAboveMax,
      );
    });

    it("decimals left out mean the same decimals on both sides", async () => {
      const refPrice = await viem.deployContract("MockPricing", [
        2n * 10n ** 18n,
      ]);
      const relPrice = await viem.deployContract("MockPricing", [
        4n * 10n ** 18n,
      ]);
      const adapters = {
        minBps: 9900,
        maxBps: 10100,
        refAdapter: refPrice.address,
        relAdapter: relPrice.address,
      };

      // No refDecimals and no relDecimals: both slots hold 0, nothing is scaled
      const omitted = await twoWords(adapters);
      // Same rule with equal decimals written out
      const equal = await twoWords({
        ...adapters,
        refDecimals: 18,
        relDecimals: 18,
      });

      for (const cfg of [omitted, equal]) {
        // 1000 × 2 vs 500 × 4 -> 100%
        assert.equal(
          await evaluate(cfg, call(FN_TWO, [1000n, 500n])),
          Status.Ok,
        );
        // 1000 × 2 vs 510 × 4 -> 102%
        assert.equal(
          await evaluate(cfg, call(FN_TWO, [1000n, 510n])),
          Status.RatioAboveMax,
        );
        // 1000 × 2 vs 490 × 4 -> 98%
        assert.equal(
          await evaluate(cfg, call(FN_TWO, [1000n, 490n])),
          Status.RatioBelowMin,
        );
      }
    });

    it("an omitted adapter and the zero address both mean a price of one", async () => {
      const emptyBoth = await twoWords({
        minBps: 10000,
        maxBps: 10000,
        refParams: "0x",
        relParams: "0x",
      });
      assert.equal(
        await evaluate(emptyBoth, call(FN_TWO, [500n, 500n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(emptyBoth, call(FN_TWO, [500n, 501n])),
        Status.RatioAboveMax,
      );

      const zeroBoth = await twoWords({
        minBps: 10000,
        maxBps: 10000,
        refAdapter: zeroAddress,
        relAdapter: zeroAddress,
      });
      assert.equal(
        await evaluate(zeroBoth, call(FN_TWO, [500n, 500n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(zeroBoth, call(FN_TWO, [500n, 499n])),
        Status.RatioBelowMin,
      );
    });

    it("forwards params to getPrice (literal, capture, empty)", async () => {
      const paramAdapter = await viem.deployContract(
        "MockPricingParameterized",
      );
      const emptyAdapter = await viem.deployContract("MockPricingEmptyParams", [
        10n ** 18n,
      ]);
      await paramAdapter.write.setPrice(["0xaa", 2n * 10n ** 18n]);
      await paramAdapter.write.setPrice(["0xbb", 3n * 10n ** 18n]);

      // Literal refParams + empty relParams
      const litCfg = await twoWords({
        minBps: 10000,
        maxBps: 10000,
        refAdapter: paramAdapter.address,
        refParams: "0xaa",
        relAdapter: emptyAdapter.address,
      });
      assert.equal(
        await evaluate(litCfg, call(FN_TWO, [500n, 1000n])),
        Status.Ok,
      );

      // Distinct non-empty params on both ref and rel
      const bothParams = await twoWords({
        minBps: 10000,
        maxBps: 10000,
        refAdapter: paramAdapter.address,
        refParams: "0xaa", // 2x
        relAdapter: paramAdapter.address,
        relParams: "0xbb", // 3x
      });
      assert.equal(
        await evaluate(bothParams, call(FN_TWO, [300n, 200n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(bothParams, call(FN_TWO, [300n, 201n])),
        Status.RatioAboveMax,
      );

      // Captured params from calldata
      const ref = capture();
      const rel = capture();
      const p = capture();
      const capCfg = await storeCondition({
        shape: calldata(
          tuple(word({ as: ref }), word({ as: rel }), buffer({ as: p })),
        ),
        rule: withinRatio(ref, rel, {
          minBps: 10000,
          maxBps: 10000,
          refAdapter: paramAdapter.address,
          refParams: p,
        }),
      });
      const fn = "function fn(uint256, uint256, bytes)";
      assert.equal(
        await evaluate(capCfg, call(fn, [500n, 1500n, "0xbb"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(capCfg, call(fn, [500n, 1000n, "0xaa"])),
        Status.Ok,
      );
    });

    it("a price just under a round value is not truncated", async () => {
      // Price = 2e18 - 1 (~2x): real ratio of 1 vs 1 is ~200% > maxBps 100%.
      // Truncating rel * price / 1e18 to 1 would see 100% and wrongly pass.
      const nearTwo = await viem.deployContract("MockPricing", [
        2n * 10n ** 18n - 1n,
      ]);
      const maxOne = await twoWords({
        maxBps: 10000,
        relAdapter: nearTwo.address,
      });
      assert.equal(
        await evaluate(maxOne, call(FN_TWO, [1n, 1n])),
        Status.RatioAboveMax,
      );
    });
  });

  describe("adapter operand", () => {
    const priced = async () =>
      viem.deployContract("MockPricing", [2000n * 10n ** 18n]);
    // 1 ETH ($2000) vs 2000 USDC -> 100%
    const amounts = [10n ** 18n, 2000n * 10n ** 6n] as const;

    const withAdapter = (
      refAdapter: WithinRatioOptions["refAdapter"],
      store = storeCondition,
    ) =>
      twoWords(
        {
          minBps: 9900,
          maxBps: 10100,
          refDecimals: 18,
          relDecimals: 6,
          refAdapter,
        },
        store,
      );

    it("a 20-byte and a 32-byte Uint literal are the same adapter", async () => {
      const ethPrice = await priced();
      for (const refAdapter of [
        ethPrice.address,
        pad(ethPrice.address, { size: 32 }),
      ]) {
        const cfg = await withAdapter(refAdapter);
        assert.equal(
          await evaluate(cfg, call(FN_TWO, [...amounts])),
          Status.Ok,
        );
      }
    });

    it("reads the adapter from a captured word, Malformed on dirty upper bytes", async () => {
      const ethPrice = await priced();
      const ref = capture();
      const rel = capture();
      const adapter = capture();
      const cfg = await storeCondition({
        shape: calldata(
          tuple(word({ as: ref }), word({ as: rel }), word({ as: adapter })),
        ),
        rule: withinRatio(ref, rel, {
          minBps: 9900,
          maxBps: 10100,
          refDecimals: 18,
          relDecimals: 6,
          refAdapter: adapter,
        }),
      });
      const clean = BigInt(ethPrice.address);

      assert.equal(
        await evaluate(cfg, call(FN_THREE, [...amounts, clean])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_THREE, [...amounts, (1n << 160n) | clean])),
        Status.Malformed,
      );
    });

    it("Malformed on an empty literal adapter", async () => {
      const cfg = await withAdapter("0x", storeRejectedRule);
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [...amounts])),
        Status.Malformed,
      );
    });

    it("only a Literal zero address means unpriced", async () => {
      const ref = capture();
      const rel = capture();
      const adapter = capture();
      const shape = calldata(
        tuple(word({ as: ref }), word({ as: rel }), word({ as: adapter })),
      );
      const options = {
        minBps: 9900,
        maxBps: 10100,
        refDecimals: 18,
        relDecimals: 6,
      };
      // 1 unit vs 1 unit: 100% when unpriced
      const data = call(FN_THREE, [10n ** 18n, 10n ** 6n, 0n]);

      const literal = await storeCondition({
        shape,
        rule: withinRatio(ref, rel, { ...options, refAdapter: zeroAddress }),
      });
      assert.equal(await evaluate(literal, data), Status.Ok);

      // The same zero address read from calldata is an adapter not found
      const captured = await storeCondition({
        shape,
        rule: withinRatio(ref, rel, { ...options, refAdapter: adapter }),
      });
      assert.equal(
        await evaluate(captured, data),
        Status.PricingAdapterNotAContract,
      );
    });
  });

  describe("adapter failures", () => {
    it("PricingAdapterNotAContract when the address has no code", async () => {
      const eoa = "0x000000000000000000000000000000000000dead" as Address;

      const onRef = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        refAdapter: eoa,
      });
      assert.equal(
        await evaluate(onRef, call(FN_TWO, [100n, 100n])),
        Status.PricingAdapterNotAContract,
      );

      const onRel = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        relAdapter: eoa,
      });
      assert.equal(
        await evaluate(onRel, call(FN_TWO, [100n, 100n])),
        Status.PricingAdapterNotAContract,
      );
    });

    it("PricingAdapterReverted when getPrice is missing or reverts", async () => {
      const noInterface = await viem.deployContract("MockPricingNoInterface");
      const reverting = await viem.deployContract("MockPricingReverting");

      const missingCfg = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        refAdapter: noInterface.address,
      });
      assert.equal(
        await evaluate(missingCfg, call(FN_TWO, [100n, 100n])),
        Status.PricingAdapterReverted,
      );

      const revertCfg = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        relAdapter: reverting.address,
      });
      assert.equal(
        await evaluate(revertCfg, call(FN_TWO, [100n, 100n])),
        Status.PricingAdapterReverted,
      );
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

      const sixtyFour = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        refAdapter: wrongReturn.address,
      });
      assert.equal(
        await evaluate(sixtyFour, call(FN_TWO, [100n, 100n])),
        Status.PricingAdapterInvalidResult,
      );

      const zeroBytes = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        relAdapter: emptyReturn,
      });
      assert.equal(
        await evaluate(zeroBytes, call(FN_TWO, [100n, 100n])),
        Status.PricingAdapterInvalidResult,
      );
    });

    it("PricingAdapterZeroPrice when the price is 0, even with zero amounts", async () => {
      const zeroPrice = await viem.deployContract("MockPricing", [0n]);

      const onRef = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        refAdapter: zeroPrice.address,
      });
      assert.equal(
        await evaluate(onRef, call(FN_TWO, [100n, 100n])),
        Status.PricingAdapterZeroPrice,
      );
      assert.equal(
        await evaluate(onRef, call(FN_TWO, [0n, 0n])),
        Status.PricingAdapterZeroPrice,
      );

      const onRel = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        relAdapter: zeroPrice.address,
      });
      assert.equal(
        await evaluate(onRel, call(FN_TWO, [0n, 0n])),
        Status.PricingAdapterZeroPrice,
      );
    });

    it("reports the reference adapter first when both fail", async () => {
      const reverting = await viem.deployContract("MockPricingReverting");
      const eoa = "0x000000000000000000000000000000000000dead" as Address;

      const cfg = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        refAdapter: reverting.address,
        relAdapter: eoa,
      });
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [100n, 100n])),
        Status.PricingAdapterReverted,
      );
    });
  });

  describe("malformed operands", () => {
    it("a zero capture as an amount, bound or decimals is Malformed", async () => {
      const reverting = await viem.deployContract("MockPricingReverting");
      const missed = capture();
      const present = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word({ as: missed }), word())),
        buffer({ leadingBytes: 4 }, tuple(word({ as: present }))),
      );
      const oneArg = call(FN_ONE, [42n]);

      const cases: [string, ReturnType<typeof withinRatio>][] = [
        ["ref", withinRatio(missed, present, { minBps: 9000, maxBps: 11000 })],
        ["rel", withinRatio(present, missed, { maxBps: 11000 })],
        [
          "minBps",
          withinRatio(present, present, { minBps: missed, maxBps: 11000 }),
        ],
        [
          "maxBps",
          withinRatio(present, present, { minBps: 9000, maxBps: missed }),
        ],
        // Were they read as 0, equal amounts would pass
        [
          "refDecimals",
          withinRatio(present, present, { minBps: 9000, refDecimals: missed }),
        ],
        [
          "relDecimals",
          withinRatio(present, present, { minBps: 9000, relDecimals: missed }),
        ],
        [
          "ref before reverting adapter",
          withinRatio(missed, present, {
            minBps: 9000,
            maxBps: 11000,
            refAdapter: reverting.address,
          }),
        ],
      ];

      for (const [label, rule] of cases) {
        const cfg = await storeCondition({ shape, rule });
        assert.equal(await evaluate(cfg, oneArg), Status.Malformed, label);
      }

      // Inside an Or, Malformed on the missed branch lets a passing sibling win
      const inOr = await storeCondition({
        shape,
        rule: or(
          withinRatio(missed, present, { minBps: 9000, maxBps: 11000 }),
          eq(uint(present), 42n),
        ),
      });
      assert.equal(await evaluate(inOr, oneArg), Status.Ok);
    });

    it("an amount or bound outside 1..32 bytes is Malformed", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const empty = call(FN_BYTES, ["0x"]);
      const thirtyThree = call(FN_BYTES, [`0x${"01".repeat(33)}`]);

      const cases: [string, ReturnType<typeof withinRatio>][] = [
        ["ref", withinRatio(buf, 100n, { minBps: 9000, maxBps: 11000 })],
        ["rel", withinRatio(100n, buf, { maxBps: 11000 })],
        ["minBps", withinRatio(100n, 100n, { minBps: buf })],
        ["maxBps", withinRatio(100n, 100n, { maxBps: buf })],
      ];

      for (const [label, rule] of cases) {
        const cfg = await storeCondition({ shape, rule });
        assert.equal(
          await evaluate(cfg, empty),
          Status.Malformed,
          `${label} (0 bytes)`,
        );
        assert.equal(
          await evaluate(cfg, thirtyThree),
          Status.Malformed,
          `${label} (33 bytes)`,
        );
      }
    });

    it("a negative Int amount is Malformed", async () => {
      const amount = capture();
      const shape = calldata(tuple(word({ as: amount })));
      const bounds = [uint(10000), uint(10000)];
      for (const operands of [
        [int(amount), uint(5n), ...bounds],
        [uint(5n), int(amount), ...bounds],
      ]) {
        const cfg = await storeCondition({
          shape,
          rule: { operator: Operator.WithinRatio, operands },
        });
        const fn = "function fn(int256)";
        assert.equal(await evaluate(cfg, call(fn, [5n])), Status.Ok);
        assert.equal(await evaluate(cfg, call(fn, [-5n])), Status.Malformed);
      }
    });

    it("a zero capture as params is Malformed, even with an empty adapter", async () => {
      const adapter = await viem.deployContract("MockPricingParameterized");
      await adapter.write.setPrice(["0xaa", 10n ** 18n]);

      const missed = capture();
      const present = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word({ as: missed }), word())),
        buffer({ leadingBytes: 4 }, tuple(word({ as: present }))),
      );
      const oneArg = call(FN_ONE, [42n]);

      const cases: [string, ReturnType<typeof withinRatio>][] = [
        [
          "refParams with empty adapter",
          withinRatio(present, present, {
            minBps: 9000,
            maxBps: 11000,
            refParams: missed,
          }),
        ],
        [
          "relParams with empty adapter",
          withinRatio(present, present, {
            minBps: 9000,
            maxBps: 11000,
            relParams: missed,
          }),
        ],
        [
          "refParams with real adapter",
          withinRatio(present, present, {
            minBps: 9000,
            maxBps: 11000,
            refAdapter: adapter.address,
            refParams: missed,
          }),
        ],
        [
          "relParams with real adapter",
          withinRatio(present, present, {
            minBps: 9000,
            maxBps: 11000,
            relAdapter: adapter.address,
            relParams: missed,
          }),
        ],
      ];

      for (const [label, rule] of cases) {
        const cfg = await storeCondition({ shape, rule });
        assert.equal(await evaluate(cfg, oneArg), Status.Malformed, label);
      }
    });
  });

  describe("overflow", () => {
    const ARITHMETIC_OVERFLOW = 0x11;

    it("passes with large amounts inside uint256 headroom", async () => {
      const cfg = await twoWords({ minBps: 9000, maxBps: 11000 });
      const large = maxUint256 / 20000n;
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [large, large])),
        Status.Ok,
      );
    });

    it("reverts in decimal scaling (either side)", async () => {
      const refOver = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        refDecimals: 0,
        relDecimals: 60,
      });
      await viem.assertions.revertWithPanic(
        evaluate(refOver, call(FN_TWO, [10n ** 20n, 1n])),
        ARITHMETIC_OVERFLOW,
      );

      const relOver = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        refDecimals: 60,
        relDecimals: 0,
      });
      await viem.assertions.revertWithPanic(
        evaluate(relOver, call(FN_TWO, [1n, 10n ** 20n])),
        ARITHMETIC_OVERFLOW,
      );
    });

    it("reverts in amount × price (either side)", async () => {
      const bigPrice = await viem.deployContract("MockPricing", [10n ** 30n]);

      const refOver = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        refAdapter: bigPrice.address,
      });
      await viem.assertions.revertWithPanic(
        evaluate(refOver, call(FN_TWO, [10n ** 60n, 1n])),
        ARITHMETIC_OVERFLOW,
      );

      const relOver = await twoWords({
        minBps: 9000,
        maxBps: 11000,
        relAdapter: bigPrice.address,
      });
      await viem.assertions.revertWithPanic(
        evaluate(relOver, call(FN_TWO, [1n, 10n ** 60n])),
        ARITHMETIC_OVERFLOW,
      );
    });

    it("reverts in relative × 10,000 and in reference × bound (min, then max)", async () => {
      const relBpsMin = await twoWords({ minBps: 1 });
      await viem.assertions.revertWithPanic(
        evaluate(relBpsMin, call(FN_TWO, [1n, maxUint256 / 10000n + 1n])),
        ARITHMETIC_OVERFLOW,
      );

      const relBpsMax = await twoWords({ maxBps: 1 });
      await viem.assertions.revertWithPanic(
        evaluate(relBpsMax, call(FN_TWO, [1n, maxUint256 / 10000n + 1n])),
        ARITHMETIC_OVERFLOW,
      );

      const ref = capture();
      const rel = capture();
      const bound = capture();
      const shape = calldata(
        tuple(word({ as: ref }), word({ as: rel }), word({ as: bound })),
      );

      const minBoundOver = await storeCondition({
        shape,
        rule: withinRatio(ref, rel, { minBps: bound }),
      });
      await viem.assertions.revertWithPanic(
        evaluate(minBoundOver, call(FN_THREE, [10n ** 50n, 1n, 10n ** 30n])),
        ARITHMETIC_OVERFLOW,
      );

      const maxBoundOver = await storeCondition({
        shape,
        rule: withinRatio(ref, rel, { maxBps: bound }),
      });
      await viem.assertions.revertWithPanic(
        evaluate(maxBoundOver, call(FN_THREE, [10n ** 50n, 1n, 10n ** 30n])),
        ARITHMETIC_OVERFLOW,
      );
    });

    it("reverts the whole evaluation inside an Or with a passing sibling", async () => {
      const ref = capture();
      const rel = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: ref }), word({ as: rel }))),
        rule: or(
          withinRatio(ref, rel, { minBps: 9000, maxBps: 11000 }),
          eq(uint(ref), maxUint256),
        ),
      });
      await viem.assertions.revertWithPanic(
        evaluate(cfg, call(FN_TWO, [maxUint256, maxUint256])),
        ARITHMETIC_OVERFLOW,
      );
    });
  });

  describe("inside a Call", () => {
    const selMulti = toFunctionSelector(
      "function multiWords(uint256,uint256,uint256)",
    );
    const selEchoUint = toFunctionSelector("function echoUint(uint256)");

    it("reference and relative amounts read from two return words", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const a = capture();
      const b = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: a }), word({ as: b }))),
        rule: staticcall(
          target.address,
          selMulti,
          [uint(a), uint(b), uint(0n)],
          withinRatio(ret(0), ret(1), { minBps: 9000, maxBps: 11000 }),
        ),
      });
      assert.equal(await evaluate(cfg, call(FN_TWO, [1000n, 950n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1000n, 899n])),
        Status.RatioBelowMin,
      );
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1000n, 1101n])),
        Status.RatioAboveMax,
      );
    });

    it("a bound read from a return word", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const ref = capture();
      const rel = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: ref }), word({ as: rel }))),
        rule: staticcall(
          target.address,
          selEchoUint,
          [uint(9500n)],
          withinRatio(ref, rel, { minBps: ret(0) }),
        ),
      });
      assert.equal(await evaluate(cfg, call(FN_TWO, [1000n, 950n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1000n, 949n])),
        Status.RatioBelowMin,
      );
    });

    it("pricing params read from a return word", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const adapter = await viem.deployContract("MockPricingParameterized");
      const paramsWord =
        "0x00000000000000000000000000000000000000000000000000000000000000aa";
      await adapter.write.setPrice([paramsWord, 2n * 10n ** 18n]);

      const ref = capture();
      const rel = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: ref }), word({ as: rel }))),
        rule: staticcall(
          target.address,
          selEchoUint,
          [uint(0xaan)],
          withinRatio(ref, rel, {
            minBps: 19000,
            maxBps: 21000,
            refDecimals: 18,
            relDecimals: 18,
            relAdapter: adapter.address,
            relParams: ret(0),
          }),
        ),
      });
      // rel * 2e18 / ref * 1e18 = 200% = 20000 bps
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1000n, 1000n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [1000n, 1100n])),
        Status.RatioAboveMax,
      );
    });
  });
});
