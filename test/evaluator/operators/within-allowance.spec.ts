import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  maxUint128,
  maxUint256,
  parseUnits,
  toFunctionSelector,
  zeroAddress,
  type Address,
  type Hex,
} from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32, type Consumption } from "../helpers.ts";
import {
  and,
  eq,
  every,
  int,
  Operator,
  or,
  raw,
  ret,
  slice,
  some,
  staticcall,
  uint,
  withinAllowance,
  type WithinAllowanceOptions,
} from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { core, storeCondition, storeRejectedRule, evaluate, evaluateResult } =
  await setup(connection);

const FN_ONE = "function fn(uint256)";
const FN_TWO = "function fn(uint256, uint256)";
const FN_BYTES = "function fn(bytes)";
const FN_ARRAY = "function fn(uint256[])";

let keySeq = 1n;
const nextKey = (): Hex => w32(keySeq++);

const oneWord = (
  key: Hex,
  options: WithinAllowanceOptions = {},
  store = storeCondition,
) => {
  const amount = capture();
  return store({
    shape: calldata(tuple(word({ as: amount }))),
    rule: withinAllowance(key, amount, options),
  });
};

describe("Operator - WithinAllowance", () => {
  after(async () => {
    await connection.close();
  });

  describe("balance check (2 operands)", () => {
    it("passes at and below the balance, AllowanceExceeded above", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 42n]);

      const cfg = await oneWord(key);

      assert.equal(await evaluate(cfg, call(FN_ONE, [600n])), Status.Ok);
      assert.equal(await evaluate(cfg, call(FN_ONE, [1000n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [1001n])),
        Status.AllowanceExceeded,
      );
    });

    it("an unknown key has a zero balance: any non-zero amount is AllowanceExceeded", async () => {
      const unknownKey = nextKey();
      const cfg = await oneWord(unknownKey);

      const zero = await evaluateResult(cfg, call(FN_ONE, [0n]));
      assert.equal(zero.status, Status.Ok);
      assert.deepEqual(zero.consumptions, [
        { allowanceKey: unknownKey, balance: 0n, consumed: 0n },
      ]);

      assert.equal(
        await evaluate(cfg, call(FN_ONE, [1n])),
        Status.AllowanceExceeded,
      );
    });

    it("an amount above uint128 max is AllowanceExceeded, not a revert", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, maxUint128, 1n]);

      const cfg = await oneWord(key);

      assert.equal(await evaluate(cfg, call(FN_ONE, [maxUint128])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [maxUint128 + 1n])),
        Status.AllowanceExceeded,
      );
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [maxUint256])),
        Status.AllowanceExceeded,
      );
    });

    it("supports a dynamic allowanceKey from a capture", async () => {
      const keyA = nextKey();
      const keyB = nextKey();
      await core.write.setAllowance([keyA, 500n, 1n]);
      await core.write.setAllowance([keyB, 100n, 2n]);

      const keyCap = capture();
      const amount = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: keyCap }), word({ as: amount }))),
        rule: withinAllowance(keyCap, amount),
      });

      const fn = "function fn(bytes32, uint256)";
      const resA = await evaluateResult(cfg, call(fn, [keyA, 500n]));
      assert.equal(resA.status, Status.Ok);
      assert.deepEqual(resA.consumptions, [
        { allowanceKey: keyA, balance: 500n, consumed: 500n },
      ]);

      assert.equal(
        await evaluate(cfg, call(fn, [keyB, 101n])),
        Status.AllowanceExceeded,
      );
    });
  });

  describe("call counting (literal amount of 1)", () => {
    it("each evaluation consumes 1, AllowanceExceeded once the balance is spent", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 2n, 7n]);

      const cfg = await storeCondition({
        shape: buffer(),
        rule: withinAllowance(key, 1n),
      });

      const first = await evaluateResult(cfg, "0x");
      assert.equal(first.status, Status.Ok);
      assert.deepEqual(first.consumptions, [
        { allowanceKey: key, balance: 2n, consumed: 1n },
      ]);

      const second = await evaluateResult(cfg, "0x", {
        consumptions: first.consumptions,
      });
      assert.equal(second.status, Status.Ok);
      assert.deepEqual(second.consumptions, [
        { allowanceKey: key, balance: 2n, consumed: 2n },
      ]);

      assert.equal(
        await evaluate(cfg, "0x", { consumptions: second.consumptions }),
        Status.AllowanceExceeded,
      );
    });

    it("needs no capture: works on empty calldata and on any shape", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 5n, 3n]);

      const opaqueCfg = await storeCondition({
        shape: buffer(),
        rule: withinAllowance(key, 1n),
      });
      const typedCfg = await storeCondition({
        shape: calldata(tuple(word())),
        rule: withinAllowance(key, 1n),
      });

      const empty = await evaluateResult(opaqueCfg, "0x");
      assert.equal(empty.status, Status.Ok);
      assert.equal(empty.consumptions[0].consumed, 1n);

      const arbitrary = await evaluateResult(opaqueCfg, "0xdeadbeef1234");
      assert.equal(arbitrary.status, Status.Ok);
      assert.equal(arbitrary.consumptions[0].consumed, 1n);

      const typed = await evaluateResult(typedCfg, call(FN_ONE, [999n]));
      assert.equal(typed.status, Status.Ok);
      assert.equal(typed.consumptions[0].consumed, 1n);
    });

    it("And with an amount check on another key: both are consumed, or neither", async () => {
      const callKey = nextKey();
      const amountKey = nextKey();
      await core.write.setAllowance([callKey, 1n, 10n]);
      await core.write.setAllowance([amountKey, 1000n, 20n]);

      const amount = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: amount }))),
        rule: and(
          withinAllowance(callKey, 1n),
          withinAllowance(amountKey, amount),
        ),
      });

      const ok = await evaluateResult(cfg, call(FN_ONE, [400n]));
      assert.equal(ok.status, Status.Ok);
      assert.deepEqual(ok.consumptions, [
        { allowanceKey: callKey, balance: 1n, consumed: 1n },
        { allowanceKey: amountKey, balance: 1000n, consumed: 400n },
      ]);

      // Amount exceeds balance -> neither key is consumed
      const overAmount = await evaluateResult(cfg, call(FN_ONE, [1001n]));
      assert.equal(overAmount.status, Status.AllowanceExceeded);
      assert.deepEqual(overAmount.consumptions, []);

      // Call budget already spent -> neither key is consumed
      const overCalls = await evaluateResult(cfg, call(FN_ONE, [100n]), {
        consumptions: ok.consumptions,
      });
      assert.equal(overCalls.status, Status.AllowanceExceeded);
      assert.deepEqual(overCalls.consumptions, []);
    });

    it("inside Every it counts once per element, not once per call", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 3n, 5n]);

      const xs = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(array({ as: xs }, word()))),
        rule: every(xs, withinAllowance(key, 1n)),
      });

      const ok = await evaluateResult(cfg, call(FN_ARRAY, [[10n, 20n, 30n]]));
      assert.equal(ok.status, Status.Ok);
      assert.deepEqual(ok.consumptions, [
        { allowanceKey: key, balance: 3n, consumed: 3n },
      ]);

      assert.equal(
        await evaluate(cfg, call(FN_ARRAY, [[10n, 20n, 30n, 40n]])),
        Status.AllowanceExceeded,
      );
    });
  });

  describe("consumption entries", () => {
    it("first use of a key appends an entry with Core's balance", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 42n]);

      const cfg = await oneWord(key);
      const res = await evaluateResult(cfg, call(FN_ONE, [250n]));

      assert.equal(res.status, Status.Ok);
      assert.deepEqual(res.consumptions, [
        { allowanceKey: key, balance: 1000n, consumed: 250n },
      ]);
    });

    it("a key already in the list is read from the list, not from Core", async () => {
      const key = nextKey();
      // Deliberately diverge on Core to prove the incoming entry wins
      await core.write.setAllowance([key, 9999n, 999n]);

      const incoming: Consumption[] = [
        { allowanceKey: key, balance: 500n, consumed: 200n },
      ];

      const cfg = await oneWord(key);
      const ok = await evaluateResult(cfg, call(FN_ONE, [300n]), {
        consumptions: incoming,
      });
      assert.equal(ok.status, Status.Ok);
      assert.deepEqual(ok.consumptions, [
        { allowanceKey: key, balance: 500n, consumed: 500n },
      ]);

      // 301 exceeds the incoming remaining (300) even though Core has 9999
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [301n]), { consumptions: incoming }),
        Status.AllowanceExceeded,
      );
    });

    it("accumulates onto an entry passed in, AllowanceExceeded once it is used up", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 15n]);

      const cfg = await oneWord(key);
      const first = await evaluateResult(cfg, call(FN_ONE, [600n]));
      assert.equal(first.status, Status.Ok);

      const second = await evaluateResult(cfg, call(FN_ONE, [400n]), {
        consumptions: first.consumptions,
      });
      assert.equal(second.status, Status.Ok);
      assert.deepEqual(second.consumptions, [
        { allowanceKey: key, balance: 1000n, consumed: 1000n },
      ]);

      assert.equal(
        await evaluate(cfg, call(FN_ONE, [1n]), {
          consumptions: second.consumptions,
        }),
        Status.AllowanceExceeded,
      );
    });

    it("accumulates up to uint128 max and rejects a spend that would wrap", async () => {
      const key = nextKey();
      const cfg = await oneWord(key);
      const incoming = {
        allowanceKey: key,
        balance: maxUint128,
        consumed: maxUint128 - 1n,
      };

      const exact = await evaluateResult(cfg, call(FN_ONE, [1n]), {
        consumptions: [incoming],
      });
      assert.deepEqual(exact, {
        status: Status.Ok,
        consumptions: [{ ...incoming, consumed: maxUint128 }],
      });

      const over = await evaluateResult(cfg, call(FN_ONE, [2n]), {
        consumptions: [incoming],
      });
      assert.deepEqual(over, {
        status: Status.AllowanceExceeded,
        consumptions: [],
      });
    });

    it("leaves unrelated entries untouched and in order", async () => {
      const beforeKey = nextKey();
      const targetKey = nextKey();
      const afterKey = nextKey();
      const newKey = nextKey();
      await core.write.setAllowance([newKey, 300n, 30n]);

      const incoming: Consumption[] = [
        { allowanceKey: beforeKey, balance: 100n, consumed: 10n },
        { allowanceKey: targetKey, balance: 500n, consumed: 200n },
        { allowanceKey: afterKey, balance: 900n, consumed: 300n },
      ];

      const a = capture();
      const b = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: a }), word({ as: b }))),
        rule: and(withinAllowance(targetKey, a), withinAllowance(newKey, b)),
      });

      const res = await evaluateResult(cfg, call(FN_TWO, [50n, 75n]), {
        consumptions: incoming,
      });
      assert.equal(res.status, Status.Ok);
      assert.deepEqual(res.consumptions, [
        incoming[0],
        { allowanceKey: targetKey, balance: 500n, consumed: 250n },
        incoming[2],
        { allowanceKey: newKey, balance: 300n, consumed: 75n },
      ]);
    });

    it("a zero amount passes even on a zero balance and still records an entry", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 0n, 123n]);

      const cfg = await oneWord(key);
      const res = await evaluateResult(cfg, call(FN_ONE, [0n]));
      assert.equal(res.status, Status.Ok);
      assert.deepEqual(res.consumptions, [
        { allowanceKey: key, balance: 0n, consumed: 0n },
      ]);

      assert.equal(
        await evaluate(cfg, call(FN_ONE, [1n])),
        Status.AllowanceExceeded,
      );
    });

    it("a failing evaluation returns an empty list", async () => {
      const key = nextKey();
      const otherKey = nextKey();
      await core.write.setAllowance([key, 100n, 1n]);

      const incoming: Consumption[] = [
        { allowanceKey: otherKey, balance: 500n, consumed: 50n },
      ];

      const cfg = await oneWord(key);
      const res = await evaluateResult(cfg, call(FN_ONE, [101n]), {
        consumptions: incoming,
      });
      assert.equal(res.status, Status.AllowanceExceeded);
      assert.deepEqual(res.consumptions, []);
    });
  });

  describe("decimal scaling (4 operands)", () => {
    it("scales up when the balance has more decimals than the input", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n * 10n ** 18n, 1n]);

      const cfg = await oneWord(key, {
        balanceDecimals: 18,
        inputDecimals: 6,
      });

      const ok = await evaluateResult(cfg, call(FN_ONE, [500n * 10n ** 6n]));
      assert.equal(ok.status, Status.Ok);
      assert.equal(ok.consumptions[0].consumed, 500n * 10n ** 18n);

      assert.equal(
        await evaluate(cfg, call(FN_ONE, [1000n * 10n ** 6n + 1n])),
        Status.AllowanceExceeded,
      );
    });

    it("reads the decimals of either side from a capture", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 5000n, 1n]);
      const decimals = capture();
      const shape = calldata(tuple(word({ as: decimals })));

      const ofBalance = await storeCondition({
        shape,
        rule: withinAllowance(key, 5n, { balanceDecimals: decimals }),
      });
      const up = await evaluateResult(ofBalance, call(FN_ONE, [3n]));
      assert.equal(up.status, Status.Ok);
      assert.equal(up.consumptions[0].consumed, 5000n);
      assert.equal(
        await evaluate(ofBalance, call(FN_ONE, [4n])),
        Status.AllowanceExceeded,
      );

      const ofInput = await storeCondition({
        shape,
        rule: withinAllowance(key, 5000n, { inputDecimals: decimals }),
      });
      const down = await evaluateResult(ofInput, call(FN_ONE, [3n]));
      assert.equal(down.status, Status.Ok);
      assert.equal(down.consumptions[0].consumed, 5n);
    });

    it("scales down when the balance has fewer decimals", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n * 10n ** 6n, 1n]);

      const cfg = await oneWord(key, {
        balanceDecimals: 6,
        inputDecimals: 18,
      });

      const exact = await evaluateResult(
        cfg,
        call(FN_ONE, [500n * 10n ** 18n]),
      );
      assert.equal(exact.status, Status.Ok);
      assert.equal(exact.consumptions[0].consumed, 500n * 10n ** 6n);

      const zero = await evaluateResult(cfg, call(FN_ONE, [0n]));
      assert.equal(zero.status, Status.Ok);
      assert.equal(zero.consumptions[0].consumed, 0n);
    });

    it("rounds dust up when scaling down (1 wei of input costs 1 unit)", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n * 10n ** 6n, 1n]);

      const cfg = await oneWord(key, {
        balanceDecimals: 6,
        inputDecimals: 18,
      });

      // 1 wei -> ceil(1 / 1e12) = 1
      const dust = await evaluateResult(cfg, call(FN_ONE, [1n]));
      assert.equal(dust.status, Status.Ok);
      assert.equal(dust.consumptions[0].consumed, 1n);

      // Exact boundary: 1e12 -> 1, 1e12 + 1 -> 2
      const exactUnit = await evaluateResult(cfg, call(FN_ONE, [10n ** 12n]));
      assert.equal(exactUnit.consumptions[0].consumed, 1n);

      const plusOne = await evaluateResult(
        cfg,
        call(FN_ONE, [10n ** 12n + 1n]),
      );
      assert.equal(plusOne.consumptions[0].consumed, 2n);
    });

    it("a spend that fits before rounding and exceeds after is AllowanceExceeded", async () => {
      const key = nextKey();
      // Balance = 1 unit (at 6 decimals)
      await core.write.setAllowance([key, 1n, 1n]);

      const cfg = await oneWord(key, {
        balanceDecimals: 6,
        inputDecimals: 18,
      });

      // 1e12 fits exactly (1 unit)
      assert.equal(await evaluate(cfg, call(FN_ONE, [10n ** 12n])), Status.Ok);
      // 1e12 + 1 truncates to 1 but rounds up to 2 -> AllowanceExceeded
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [10n ** 12n + 1n])),
        Status.AllowanceExceeded,
      );
    });

    it("equal decimals change nothing", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      const cfg = await oneWord(key, {
        balanceDecimals: 6,
        inputDecimals: 6,
      });

      const ok = await evaluateResult(cfg, call(FN_ONE, [500n]));
      assert.equal(ok.status, Status.Ok);
      assert.equal(ok.consumptions[0].consumed, 500n);
    });
  });

  describe("price adapters (6 operands)", () => {
    it("converts the amount at the adapter price", async () => {
      const price = await viem.deployContract("MockPricing", [2n * 10n ** 18n]);
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      const cfg = await oneWord(key, { adapter: price.address });

      const ok = await evaluateResult(cfg, call(FN_ONE, [500n]));
      assert.equal(ok.status, Status.Ok);
      assert.equal(ok.consumptions[0].consumed, 1000n);

      assert.equal(
        await evaluate(cfg, call(FN_ONE, [501n])),
        Status.AllowanceExceeded,
      );
    });

    it("rounds priced dust up", async () => {
      const halfPrice = await viem.deployContract("MockPricing", [
        5n * 10n ** 17n,
      ]);
      const key = nextKey();
      await core.write.setAllowance([key, 2n, 1n]);

      const cfg = await oneWord(key, { adapter: halfPrice.address });

      // 1 * 0.5 = 0.5 -> ceil = 1
      const one = await evaluateResult(cfg, call(FN_ONE, [1n]));
      assert.equal(one.status, Status.Ok);
      assert.equal(one.consumptions[0].consumed, 1n);

      // 3 * 0.5 = 1.5 -> ceil = 2
      const three = await evaluateResult(cfg, call(FN_ONE, [3n]));
      assert.equal(three.status, Status.Ok);
      assert.equal(three.consumptions[0].consumed, 2n);

      // 4 * 0.5 = 2.0 -> exact 2
      const four = await evaluateResult(cfg, call(FN_ONE, [4n]));
      assert.equal(four.status, Status.Ok);
      assert.equal(four.consumptions[0].consumed, 2n);

      // 5 * 0.5 = 2.5 -> ceil = 3 > 2
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [5n])),
        Status.AllowanceExceeded,
      );
    });

    it("combines pricing with decimal scaling", async () => {
      const ethUsd = await viem.deployContract("MockPricing", [
        2000n * 10n ** 18n,
      ]);
      const key = nextKey();
      // $5000 USDC allowance (6 decimals)
      await core.write.setAllowance([key, 5000n * 10n ** 6n, 1n]);

      const cfg = await oneWord(key, {
        balanceDecimals: 6,
        inputDecimals: 18,
        adapter: ethUsd.address,
      });

      // 2.5 ETH * $2000 = $5000 USDC
      const exact = await evaluateResult(
        cfg,
        call(FN_ONE, [parseUnits("2.5", 18)]),
      );
      assert.equal(exact.status, Status.Ok);
      assert.equal(exact.consumptions[0].consumed, 5000n * 10n ** 6n);

      // 2.5 ETH + 1 wei -> $5000 + dust -> ceil = 5000e6 + 1 -> AllowanceExceeded
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [parseUnits("2.5", 18) + 1n])),
        Status.AllowanceExceeded,
      );
    });

    it("combines pricing with scaling up (input has fewer decimals than the balance)", async () => {
      // 1 USDC = 0.0005 ETH
      const usdcEth = await viem.deployContract("MockPricing", [
        5n * 10n ** 14n,
      ]);
      const key = nextKey();
      // 2.5 ETH allowance (18 decimals)
      await core.write.setAllowance([key, parseUnits("2.5", 18), 1n]);

      const cfg = await oneWord(key, {
        balanceDecimals: 18,
        inputDecimals: 6,
        adapter: usdcEth.address,
      });

      // 5000 USDC * 0.0005 = 2.5 ETH
      const exact = await evaluateResult(
        cfg,
        call(FN_ONE, [5000n * 10n ** 6n]),
      );
      assert.equal(exact.status, Status.Ok);
      assert.equal(exact.consumptions[0].consumed, parseUnits("2.5", 18));

      // One more USDC unit (1e-6) is 5e8 wei of ETH over -> AllowanceExceeded
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [5000n * 10n ** 6n + 1n])),
        Status.AllowanceExceeded,
      );
    });

    it("an omitted adapter and the zero address both mean a price of one", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      // Omitted adapter (one zero byte) via 6-operand rule with params set
      const emptyCfg = await oneWord(key, {
        balanceDecimals: 6,
        inputDecimals: 6,
        params: "0x",
      });
      const emptyRes = await evaluateResult(emptyCfg, call(FN_ONE, [500n]));
      assert.equal(emptyRes.status, Status.Ok);
      assert.equal(emptyRes.consumptions[0].consumed, 500n);

      // Zero address adapter
      const zeroCfg = await oneWord(key, {
        balanceDecimals: 6,
        inputDecimals: 6,
        adapter: zeroAddress,
      });
      const zeroRes = await evaluateResult(zeroCfg, call(FN_ONE, [500n]));
      assert.equal(zeroRes.status, Status.Ok);
      assert.equal(zeroRes.consumptions[0].consumed, 500n);
    });

    it("forwards params to getPrice (literal, capture, empty)", async () => {
      const adapter = await viem.deployContract("MockPricingParameterized");
      const emptyParamsAdapter = await viem.deployContract(
        "MockPricingEmptyParams",
        [2n * 10n ** 18n],
      );
      await adapter.write.setPrice(["0xaa", 4n * 10n ** 18n]);
      await adapter.write.setPrice([w32(1), 2n * 10n ** 18n]);
      await adapter.write.setPrice([w32(2), 3n * 10n ** 18n]);

      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      // Literal params
      const literalCfg = await oneWord(key, {
        adapter: adapter.address,
        params: "0xaa",
      });
      const litRes = await evaluateResult(literalCfg, call(FN_ONE, [100n]));
      assert.equal(litRes.status, Status.Ok);
      assert.equal(litRes.consumptions[0].consumed, 400n);

      // Captured params
      const token = capture();
      const amount = capture();
      const captureCfg = await storeCondition({
        shape: calldata(tuple(word({ as: token }), word({ as: amount }))),
        rule: withinAllowance(key, amount, {
          adapter: adapter.address,
          params: token,
        }),
      });
      const cap1 = await evaluateResult(captureCfg, call(FN_TWO, [1n, 100n]));
      assert.equal(cap1.status, Status.Ok);
      assert.equal(cap1.consumptions[0].consumed, 200n);

      const cap2 = await evaluateResult(captureCfg, call(FN_TWO, [2n, 100n]));
      assert.equal(cap2.status, Status.Ok);
      assert.equal(cap2.consumptions[0].consumed, 300n);

      // Empty params (omitted)
      const emptyCfg = await oneWord(key, {
        adapter: emptyParamsAdapter.address,
      });
      const empRes = await evaluateResult(emptyCfg, call(FN_ONE, [100n]));
      assert.equal(empRes.status, Status.Ok);
      assert.equal(empRes.consumptions[0].consumed, 200n);
    });
  });

  describe("adapter operand", () => {
    it("reads the adapter from a captured word, Malformed on dirty upper bytes", async () => {
      const price = await viem.deployContract("MockPricing", [2n * 10n ** 18n]);
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      const amount = capture();
      const adapter = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: amount }), word({ as: adapter }))),
        rule: withinAllowance(key, amount, { adapter }),
      });
      const clean = BigInt(price.address);

      const ok = await evaluateResult(cfg, call(FN_TWO, [500n, clean]));
      assert.equal(ok.status, Status.Ok);
      assert.equal(ok.consumptions[0].consumed, 1000n);

      assert.equal(
        await evaluate(cfg, call(FN_TWO, [500n, (1n << 160n) | clean])),
        Status.Malformed,
      );
    });

    it("Malformed on an empty literal adapter", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      const cfg = await oneWord(key, { adapter: "0x" }, storeRejectedRule);
      assert.equal(await evaluate(cfg, call(FN_ONE, [500n])), Status.Malformed);
    });
  });

  describe("adapter failures", () => {
    it("PricingAdapterNotAContract, Reverted, InvalidResult, ZeroPrice (even with zero amount)", async () => {
      const noInterface = await viem.deployContract("MockPricingNoInterface");
      const reverting = await viem.deployContract("MockPricingReverting");
      const wrongReturn = await viem.deployContract("MockPricingWrongReturn");
      const zeroPrice = await viem.deployContract("MockPricing", [0n]);
      const eoa = "0x000000000000000000000000000000000000dead" as Address;

      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      const cases: [string, Address, Status][] = [
        ["no code (EOA)", eoa, Status.PricingAdapterNotAContract],
        [
          "missing getPrice",
          noInterface.address,
          Status.PricingAdapterReverted,
        ],
        ["reverts", reverting.address, Status.PricingAdapterReverted],
        [
          "wrong return length",
          wrongReturn.address,
          Status.PricingAdapterInvalidResult,
        ],
        ["zero price", zeroPrice.address, Status.PricingAdapterZeroPrice],
      ];

      for (const [label, adapter, expected] of cases) {
        const cfg = await oneWord(key, { adapter });
        assert.equal(
          await evaluate(cfg, call(FN_ONE, [100n])),
          expected,
          `${label} (non-zero amount)`,
        );
        assert.equal(
          await evaluate(cfg, call(FN_ONE, [0n])),
          expected,
          `${label} (zero amount)`,
        );
      }
    });
  });

  describe("malformed operands", () => {
    it("a key that is not 32 bytes is Malformed", async () => {
      const validKey = nextKey();
      await core.write.setAllowance([validKey, 500n, 1n]);

      const keyBuf = capture();
      const amount = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(buffer({ as: keyBuf }), word({ as: amount }))),
        rule: withinAllowance(keyBuf, amount),
      });

      const fn = "function fn(bytes, uint256)";
      assert.equal(
        await evaluate(cfg, call(fn, [validKey, 100n])),
        Status.Ok,
        "32-byte key",
      );

      const invalidKeys: [string, Hex][] = [
        ["0 bytes", "0x"],
        ["2 bytes", "0x1234"],
        ["33 bytes", `0x${"11".repeat(33)}`],
      ];
      for (const [label, badKey] of invalidKeys) {
        assert.equal(
          await evaluate(cfg, call(fn, [badKey, 100n])),
          Status.Malformed,
          label,
        );
      }
    });

    it("a zero capture as key, amount, decimals or params is Malformed (including params with an empty adapter)", async () => {
      const onePrice = await viem.deployContract("MockPricing", [10n ** 18n]);
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      const missed = capture();
      const present = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word(), word({ as: missed }))),
        buffer({ leadingBytes: 4 }, tuple(word({ as: present }))),
      );

      const cases = [
        ["key", withinAllowance(missed, present)],
        ["amount", withinAllowance(key, missed)],
        [
          "inputDecimals",
          withinAllowance(key, present, { inputDecimals: missed }),
        ],
        [
          "balanceDecimals",
          withinAllowance(key, present, { balanceDecimals: missed }),
        ],
        [
          "params (with adapter)",
          withinAllowance(key, present, {
            adapter: onePrice.address,
            params: missed,
          }),
        ],
        [
          "params (empty adapter)",
          withinAllowance(key, present, { params: missed }),
        ],
        [
          "params (zeroAddress adapter)",
          withinAllowance(key, present, {
            adapter: zeroAddress,
            params: missed,
          }),
        ],
      ] as const;

      for (const [label, rule] of cases) {
        const cfg = await storeCondition({ shape, rule });
        assert.equal(
          await evaluate(cfg, call(FN_ONE, [100n])),
          Status.Malformed,
          label,
        );
      }
    });

    it("a negative Int amount is Malformed", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);
      const amount = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: amount }))),
        rule: {
          operator: Operator.WithinAllowance,
          operands: [raw(key), int(amount)],
        },
      });
      const fn = "function fn(int256)";
      assert.equal(await evaluate(cfg, call(fn, [5n])), Status.Ok);
      assert.equal(await evaluate(cfg, call(fn, [-5n])), Status.Malformed);
    });

    it("an amount outside 1..32 bytes is Malformed", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 1n]);

      const raw = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(buffer({ as: raw }))),
        rule: withinAllowance(key, raw),
      });

      assert.equal(
        await evaluate(cfg, call(FN_BYTES, ["0x05"])),
        Status.Ok,
        "1-byte amount",
      );
      assert.equal(
        await evaluate(cfg, call(FN_BYTES, ["0x"])),
        Status.Malformed,
        "0-byte amount",
      );
      assert.equal(
        await evaluate(cfg, call(FN_BYTES, [`0x${"01".repeat(33)}`])),
        Status.Malformed,
        "33-byte amount",
      );
    });
  });

  describe("overflow", () => {
    it("reverts in decimal scaling", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, maxUint128, 1n]);

      // Scaling amount up: amount * 10**20 overflows uint256
      const scaleUp = await oneWord(key, {
        balanceDecimals: 20,
        inputDecimals: 0,
      });
      await viem.assertions.revertWithPanic(
        evaluate(scaleUp, call(FN_ONE, [maxUint256 / 10n ** 10n])),
        0x11,
      );
    });

    it("reverts in amount × price", async () => {
      const doublePrice = await viem.deployContract("MockPricing", [
        2n * 10n ** 18n,
      ]);
      const key = nextKey();
      await core.write.setAllowance([key, maxUint128, 1n]);

      const cfg = await oneWord(key, { adapter: doublePrice.address });
      await viem.assertions.revertWithPanic(
        evaluate(cfg, call(FN_ONE, [maxUint256 / 10n ** 18n + 1n])),
        0x11,
      );
    });

    it("reverts the whole evaluation inside an Or with a passing sibling", async () => {
      const doublePrice = await viem.deployContract("MockPricing", [
        2n * 10n ** 18n,
      ]);
      const key = nextKey();
      await core.write.setAllowance([key, maxUint128, 1n]);

      const amount = capture();
      const flag = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: amount }), word({ as: flag }))),
        rule: or(
          withinAllowance(key, amount, { adapter: doublePrice.address }),
          eq(flag, w32(1)),
        ),
      });

      await viem.assertions.revertWithPanic(
        evaluate(cfg, call(FN_TWO, [maxUint256 / 10n ** 18n + 1n, 1n])),
        0x11,
      );
    });
  });

  describe("consumptions through the tree", () => {
    describe("And", () => {
      it("two checks on the same key accumulate", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 3000n, 5n]);

        const a = capture();
        const b = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: a }), word({ as: b }))),
          rule: and(withinAllowance(key, a), withinAllowance(key, b)),
        });

        const res = await evaluateResult(cfg, call(FN_TWO, [1500n, 1500n]));
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, [
          { allowanceKey: key, balance: 3000n, consumed: 3000n },
        ]);
      });

      it("cumulative overspend across children is AllowanceExceeded", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 3000n, 5n]);

        const a = capture();
        const b = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: a }), word({ as: b }))),
          rule: and(withinAllowance(key, a), withinAllowance(key, b)),
        });

        const res = await evaluateResult(cfg, call(FN_TWO, [3000n, 1n]));
        assert.equal(res.status, Status.AllowanceExceeded);
        assert.deepEqual(res.consumptions, []);
      });

      it("different keys are tracked independently", async () => {
        const key1 = nextKey();
        const key2 = nextKey();
        await core.write.setAllowance([key1, 1000n, 1n]);
        await core.write.setAllowance([key2, 2000n, 2n]);

        const a = capture();
        const b = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: a }), word({ as: b }))),
          rule: and(withinAllowance(key1, a), withinAllowance(key2, b)),
        });

        const res = await evaluateResult(cfg, call(FN_TWO, [500n, 1000n]));
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, [
          { allowanceKey: key1, balance: 1000n, consumed: 500n },
          { allowanceKey: key2, balance: 2000n, consumed: 1000n },
        ]);
      });

      it("a later failing child discards what earlier children consumed", async () => {
        const key1 = nextKey();
        const key2 = nextKey();
        await core.write.setAllowance([key1, 1000n, 1n]);
        await core.write.setAllowance([key2, 2000n, 2n]);

        const a = capture();
        const b = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: a }), word({ as: b }))),
          rule: and(
            withinAllowance(key1, a),
            withinAllowance(key2, b),
            eq(b, w32(1000)),
          ),
        });

        const res = await evaluateResult(cfg, call(FN_TWO, [500n, 999n]));
        assert.equal(res.status, Status.NotEqual);
        assert.deepEqual(res.consumptions, []);
      });
    });

    describe("Or", () => {
      it("a failed branch's consumption is discarded, the passing branch's is kept", async () => {
        const key1 = nextKey();
        const key2 = nextKey();
        await core.write.setAllowance([key1, 1000n, 1n]);
        await core.write.setAllowance([key2, 1000n, 2n]);

        const a = capture();
        const flag = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: a }), word({ as: flag }))),
          rule: or(
            and(withinAllowance(key1, a), eq(flag, w32(1))),
            and(withinAllowance(key2, a), eq(flag, w32(2))),
          ),
        });

        const second = await evaluateResult(cfg, call(FN_TWO, [700n, 2n]));
        assert.equal(second.status, Status.Ok);
        assert.deepEqual(second.consumptions, [
          { allowanceKey: key2, balance: 1000n, consumed: 700n },
        ]);

        const first = await evaluateResult(cfg, call(FN_TWO, [700n, 1n]));
        assert.equal(first.status, Status.Ok);
        assert.deepEqual(first.consumptions, [
          { allowanceKey: key1, balance: 1000n, consumed: 700n },
        ]);
      });

      it("each branch starts from the incoming list, not from a sibling's", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 1000n, 4n]);

        const a = capture();
        const flag = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: a }), word({ as: flag }))),
          rule: or(
            // Branch 1 consumes 800 on key, then fails on flag
            and(withinAllowance(key, 800n), eq(flag, w32(1))),
            // Branch 2 needs the full 1000 on the same key
            and(withinAllowance(key, a), eq(flag, w32(2))),
          ),
        });

        const res = await evaluateResult(cfg, call(FN_TWO, [1000n, 2n]));
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, [
          { allowanceKey: key, balance: 1000n, consumed: 1000n },
        ]);
      });

      it("an entry passed in is not mutated by a failed branch", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 1000n, 9n]);

        const incoming: Consumption[] = [
          { allowanceKey: key, balance: 1000n, consumed: 400n },
        ];

        const a = capture();
        const flag = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: a }), word({ as: flag }))),
          rule: or(
            // Consumes +500 (to 900) on the incoming entry, then fails on flag
            and(withinAllowance(key, 500n), eq(flag, w32(1))),
            // Needs the full 600 remaining (400 + 600 == 1000)
            and(withinAllowance(key, a), eq(flag, w32(2))),
          ),
        });

        const res = await evaluateResult(cfg, call(FN_TWO, [600n, 2n]), {
          consumptions: incoming,
        });
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, [
          { allowanceKey: key, balance: 1000n, consumed: 1000n },
        ]);
      });

      it("OrViolation returns nothing consumed", async () => {
        const key1 = nextKey();
        const key2 = nextKey();
        await core.write.setAllowance([key1, 1000n, 1n]);
        await core.write.setAllowance([key2, 1000n, 2n]);

        const a = capture();
        const flag = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: a }), word({ as: flag }))),
          rule: or(
            and(withinAllowance(key1, a), eq(flag, w32(1))),
            and(withinAllowance(key2, a), eq(flag, w32(2))),
          ),
        });

        const res = await evaluateResult(cfg, call(FN_TWO, [700n, 3n]));
        assert.equal(res.status, Status.OrViolation);
        assert.deepEqual(res.consumptions, []);
      });
    });

    describe("Every", () => {
      it("accumulates across elements", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 100n, 3n]);

        const xs = capture();
        const x = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
          rule: every(xs, withinAllowance(key, x)),
        });

        const res = await evaluateResult(
          cfg,
          call(FN_ARRAY, [[30n, 40n, 30n]]),
        );
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, [
          { allowanceKey: key, balance: 100n, consumed: 100n },
        ]);
      });

      it("an empty array consumes nothing and passes", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 0n, 3n]);

        const xs = capture();
        const x = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
          rule: every(xs, withinAllowance(key, x)),
        });

        const res = await evaluateResult(cfg, call(FN_ARRAY, [[]]));
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, []);
      });

      it("a failing element discards the earlier elements' consumption", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 100n, 3n]);

        const xs = capture();
        const x = capture();
        const shape = calldata(tuple(array({ as: xs }, word({ as: x }))));

        const standalone = await storeCondition({
          shape,
          rule: every(xs, withinAllowance(key, x)),
        });
        assert.equal(
          await evaluate(standalone, call(FN_ARRAY, [[30n, 40n, 31n]])),
          Status.AllowanceExceeded,
        );

        // Observe rollback inside an Or: element 0 consumes 30 (to 70),
        // element 1 overflows the 100 balance, and the fallback still sees the
        // untouched incoming entry (40 consumed, 60 remaining).
        const incoming: Consumption[] = [
          { allowanceKey: key, balance: 100n, consumed: 40n },
        ];
        const fallback = await storeCondition({
          shape,
          rule: or(
            every(xs, withinAllowance(key, x)),
            withinAllowance(key, 60n),
          ),
        });
        const res = await evaluateResult(
          fallback,
          call(FN_ARRAY, [[30n, 40n]]),
          {
            consumptions: incoming,
          },
        );
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, [
          { allowanceKey: key, balance: 100n, consumed: 100n },
        ]);
      });
    });

    describe("Some", () => {
      it("only the matching element's consumption is kept", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 1000n, 8n]);

        const amounts = capture();
        const amt = capture();
        const flags = capture();
        const flag = capture();
        const cfg = await storeCondition({
          shape: calldata(
            tuple(
              array({ as: amounts }, word({ as: amt })),
              array({ as: flags }, word({ as: flag })),
            ),
          ),
          rule: some(
            [amounts, flags],
            and(withinAllowance(key, amt), eq(flag, w32(1))),
          ),
        });

        const fn = "function fn(uint256[], uint256[])";
        // Element 0 consumes 800 then fails flag; element 1 needs the full 1000 and passes
        const res = await evaluateResult(
          cfg,
          call(fn, [
            [800n, 1000n, 500n],
            [0n, 1n, 1n],
          ]),
        );
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, [
          { allowanceKey: key, balance: 1000n, consumed: 1000n },
        ]);
      });

      it("SomeViolation returns nothing consumed", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 1000n, 8n]);

        const amounts = capture();
        const amt = capture();
        const flags = capture();
        const flag = capture();
        const cfg = await storeCondition({
          shape: calldata(
            tuple(
              array({ as: amounts }, word({ as: amt })),
              array({ as: flags }, word({ as: flag })),
            ),
          ),
          rule: some(
            [amounts, flags],
            and(withinAllowance(key, amt), eq(flag, w32(1))),
          ),
        });

        const fn = "function fn(uint256[], uint256[])";
        const res = await evaluateResult(
          cfg,
          call(fn, [
            [800n, 500n],
            [0n, 0n],
          ]),
        );
        assert.equal(res.status, Status.SomeViolation);
        assert.deepEqual(res.consumptions, []);
      });
    });

    describe("nesting", () => {
      it("Or inside And: the chosen branch's consumption carries to the next child", async () => {
        const key = nextKey();
        await core.write.setAllowance([key, 1000n, 6n]);

        const extra = capture();
        const flag = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: extra }), word({ as: flag }))),
          rule: and(
            or(
              and(withinAllowance(key, 900n), eq(flag, w32(1))),
              withinAllowance(key, 400n),
            ),
            withinAllowance(key, extra),
          ),
        });

        // flag = 2 selects branch 2 (consumes 400), leaving 600 for extra
        const ok = await evaluateResult(cfg, call(FN_TWO, [600n, 2n]));
        assert.equal(ok.status, Status.Ok);
        assert.deepEqual(ok.consumptions, [
          { allowanceKey: key, balance: 1000n, consumed: 1000n },
        ]);

        assert.equal(
          await evaluate(cfg, call(FN_TWO, [601n, 2n])),
          Status.AllowanceExceeded,
        );
      });

      it("And inside Or: a half-consumed failed And leaves nothing behind", async () => {
        const key1 = nextKey();
        const key2 = nextKey();
        await core.write.setAllowance([key1, 1000n, 1n]);
        await core.write.setAllowance([key2, 1000n, 2n]);

        const flag = capture();
        const cfg = await storeCondition({
          shape: calldata(tuple(word({ as: flag }))),
          rule: or(
            and(
              withinAllowance(key1, 500n),
              withinAllowance(key2, 500n),
              eq(flag, w32(1)),
            ),
            withinAllowance(key2, 800n),
          ),
        });

        // First And consumes key1 (500) and key2 (500) before failing on flag;
        // fallback needs 800 on key2 and must not include key1.
        const res = await evaluateResult(cfg, call(FN_ONE, [2n]));
        assert.equal(res.status, Status.Ok);
        assert.deepEqual(res.consumptions, [
          { allowanceKey: key2, balance: 1000n, consumed: 800n },
        ]);
      });
    });

    it("Slice passes the child's consumptions out", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 0x0100n, 4n]);

      const raw = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(buffer({ as: raw }))),
        rule: and(
          slice(raw, 1, 3, withinAllowance(key, raw)),
          eq(raw, "0xaa0100bb"),
        ),
      });

      const res = await evaluateResult(cfg, call(FN_BYTES, ["0xaa0100bb"]));
      assert.equal(res.status, Status.Ok);
      assert.deepEqual(res.consumptions, [
        { allowanceKey: key, balance: 256n, consumed: 256n },
      ]);
    });
  });

  describe("inside a Call", () => {
    const selEchoUint = toFunctionSelector("function echoUint(uint256)");
    const selMulti = toFunctionSelector(
      "function multiWords(uint256,uint256,uint256)",
    );

    it("consumes an amount read from a return word", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 11n]);

      const amount = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: amount }))),
        rule: staticcall(
          target.address,
          selEchoUint,
          [uint(amount)],
          withinAllowance(key, ret(0)),
        ),
      });

      const ok = await evaluateResult(cfg, call(FN_ONE, [400n]));
      assert.equal(ok.status, Status.Ok);
      assert.deepEqual(ok.consumptions, [
        { allowanceKey: key, balance: 1000n, consumed: 400n },
      ]);

      assert.equal(
        await evaluate(cfg, call(FN_ONE, [1001n])),
        Status.AllowanceExceeded,
      );
    });

    it("reads the allowance key from a return word", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const key = nextKey();
      await core.write.setAllowance([key, 500n, 12n]);

      const amount = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: amount }))),
        rule: staticcall(
          target.address,
          selEchoUint,
          [uint(BigInt(key))],
          withinAllowance(ret(0), amount),
        ),
      });

      const ok = await evaluateResult(cfg, call(FN_ONE, [200n]));
      assert.equal(ok.status, Status.Ok);
      assert.deepEqual(ok.consumptions, [
        { allowanceKey: key, balance: 500n, consumed: 200n },
      ]);
    });

    it("reads pricing params from a return word", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const adapter = await viem.deployContract("MockPricingParameterized");
      const paramsWord = w32(0xbb);
      await adapter.write.setPrice([paramsWord, 2n * 10n ** 18n]);

      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 13n]);

      const amount = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: amount }))),
        rule: staticcall(
          target.address,
          selMulti,
          [uint(0xbbn), uint(0n), uint(0n)],
          withinAllowance(key, amount, {
            inputDecimals: 18,
            balanceDecimals: 18,
            adapter: adapter.address,
            params: ret(0),
          }),
        ),
      });

      const ok = await evaluateResult(cfg, call(FN_ONE, [500n]));
      assert.equal(ok.status, Status.Ok);
      assert.deepEqual(ok.consumptions, [
        { allowanceKey: key, balance: 1000n, consumed: 1000n },
      ]);
      assert.equal(
        await evaluate(cfg, call(FN_ONE, [501n])),
        Status.AllowanceExceeded,
      );
    });

    it("an adapter looked up by a Call: the zero address is not unpriced", async () => {
      const registry = await viem.deployContract("MockCallTarget");
      const price = await viem.deployContract("MockPricing", [2n * 10n ** 18n]);
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 15n]);

      // The call echoes `found`, standing in for a registry lookup
      const amount = capture();
      const found = capture();
      const cfg = await storeCondition({
        shape: calldata(tuple(word({ as: amount }), word({ as: found }))),
        rule: staticcall(
          registry.address,
          selEchoUint,
          [uint(found)],
          withinAllowance(key, amount, { adapter: ret(0) }),
        ),
      });

      const ok = await evaluateResult(
        cfg,
        call(FN_TWO, [500n, BigInt(price.address)]),
      );
      assert.equal(ok.status, Status.Ok);
      assert.equal(ok.consumptions[0].consumed, 1000n);

      // An unknown entry returns zero: denied, never priced at one
      assert.equal(
        await evaluate(cfg, call(FN_TWO, [500n, 0n])),
        Status.PricingAdapterNotAContract,
      );
    });

    it("an amount index past the last return word is Malformed", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 14n]);

      const cfg = await storeCondition({
        shape: buffer(),
        rule: staticcall(
          target.address,
          selEchoUint,
          [uint(100n)],
          withinAllowance(key, ret(1)),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Malformed);
    });
  });
});
