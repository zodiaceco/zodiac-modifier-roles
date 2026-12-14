/**
 * Differential test of the allowance proofs (formal/Allowance), Evaluator
 * side: `WithinAllowance.evaluate` in `evaluator-next` against the Lean
 * transcription (`Allowance.withinAllowance`).
 *
 * Random spends, with every operand read from calldata so one stored
 * condition per unit kind covers them all: plain amounts, amounts with
 * input and balance decimals (including gaps at and beyond where `10 ** e`,
 * `a *= price` and `b * 1e18` overflow), and priced amounts through
 * adapters returning random prices (zero and huge ones included), adapters
 * that revert, return the wrong size or have no code, and the `Literal`
 * `address(0)` "unpriced" adapter.
 *
 * The incoming consumption list is the previous result (as Core threads it)
 * or a forged one, with records claiming more consumed than their balance:
 * `_consume`'s `balance - consumed` underflows only on those.
 *
 * Compared: the status, an arithmetic panic, and on a pass the whole
 * returned list.
 *
 * Needs the Lean driver (`cd formal && lake build allowance-model`).
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { maxUint256, zeroAddress, type Address } from "viem";

import { network } from "../network.ts";
import {
  call,
  setup,
  w32,
  type Consumption,
} from "../evaluator-next/helpers.ts";
import { eq, or, uint, withinAllowance } from "../evaluator-next/rule.ts";
import { calldata, capture, tuple, word } from "../evaluator-next/shape.ts";
import {
  E18,
  LEAN_BUILT,
  U128,
  failureOf,
  lean,
  makeGen,
} from "./allowance-lean.ts";

const ROUNDS = Number(process.env.ALLOWANCE_ROUNDS ?? 40);
const CASES = Number(process.env.ALLOWANCE_CASES ?? 50);
const SEED = Number(process.env.ALLOWANCE_SEED ?? 1);

const test = LEAN_BUILT ? it : it.skip;
// Larger runs (the env variables above) take minutes.
const TIMEOUT = 3_600_000;

describe("Allowances: WithinAllowance (evaluator-next) against Lean", () => {
  const connection = LEAN_BUILT ? network.create() : undefined;
  after(async () => {
    await (await connection)?.close();
  });

  test(
    `returns what the Lean model returns (${ROUNDS} × ${CASES} spends)`,
    { timeout: TIMEOUT },
    async () => {
      const conn = (await connection)!;
      const { viem } = conn;
      const { evaluator, core, storeScopeConfig } = await setup(conn);
      const { int, chance, pick, randBig } = makeGen(SEED);

      // ---- one stored condition per unit kind, every operand from calldata
      const fields = (n: number) => {
        const caps = Array.from({ length: n }, () => capture());
        const [first, ...rest] = caps.map((as) => word({ as }));
        return { caps, shape: calldata(tuple(first, ...rest)) };
      };
      const plain = fields(2);
      const dec = fields(4);
      const priced = fields(5);
      const unpriced = fields(4);
      const cfg = {
        plain: await storeScopeConfig({
          shape: plain.shape,
          rule: withinAllowance(plain.caps[0], plain.caps[1]),
        }),
        dec: await storeScopeConfig({
          shape: dec.shape,
          rule: withinAllowance(dec.caps[0], dec.caps[1], {
            inputDecimals: dec.caps[2],
            balanceDecimals: dec.caps[3],
          }),
        }),
        priced: await storeScopeConfig({
          shape: priced.shape,
          rule: withinAllowance(priced.caps[0], priced.caps[1], {
            inputDecimals: priced.caps[2],
            balanceDecimals: priced.caps[3],
            adapter: priced.caps[4],
            params: "0x",
          }),
        }),
        unpriced: await storeScopeConfig({
          shape: unpriced.shape,
          rule: withinAllowance(unpriced.caps[0], unpriced.caps[1], {
            inputDecimals: unpriced.caps[2],
            balanceDecimals: unpriced.caps[3],
            params: "0x",
          }),
        }),
      };

      // ---- adapters: [address, what the driver calls its outcome]
      const prices = [
        E18,
        2n * E18,
        E18 / 3n,
        1n,
        0n,
        10n ** 30n,
        1n << 200n,
        maxUint256,
        randBig(64),
        randBig(128),
      ];
      const adapters: [Address, string][] = [];
      for (const p of prices) {
        adapters.push([
          (await viem.deployContract("MockPricing", [p])).address,
          `${p}`,
        ]);
      }
      adapters.push([
        (await viem.deployContract("MockPricingReverting")).address,
        "r",
      ]);
      adapters.push([
        (await viem.deployContract("MockPricingNoInterface")).address,
        "r",
      ]);
      adapters.push([
        (await viem.deployContract("MockPricingWrongReturn")).address,
        "i",
      ]);
      adapters.push(["0x00000000000000000000000000000000000000ab", "n"]);
      adapters.push([zeroAddress, "n"]); // address(0) from calldata: not found

      const randAmount = () =>
        pick([
          0n,
          randBig(4),
          randBig(12),
          randBig(20),
          1n,
          randBig(8),
          randBig(32),
          randBig(64),
          randBig(128),
          U128,
          U128 + 1n,
          randBig(200),
          1n << 255n,
          maxUint256,
          randBig(256),
        ]);
      const randDecimals = () =>
        chance(0.8)
          ? BigInt(int(31))
          : pick([BigInt(55 + int(30)), 77n, 78n, 1n << 255n, maxUint256]);

      const counts: Record<string, number> = {};
      const failures: string[] = [];
      const queries: string[] = [];
      const results: string[] = [];

      for (let round = 0; round < ROUNDS; round++) {
        // what `accruedAllowance` returns for keys 1..3
        const accrued = [1, 2, 3].map(() =>
          pick([0n, randBig(16), randBig(64), randBig(128), U128]),
        );
        for (let k = 0; k < 3; k++) {
          await core.write.setAllowance([w32(k + 1), accrued[k], 0n]);
        }
        const accStr = accrued.map((b, k) => `${k + 1}:${b}`).join(",");

        let list: Consumption[] = [];
        for (let i = 0; i < CASES; i++) {
          if (chance(0.15)) {
            // a forged list: any records, consumed possibly above balance
            list = Array.from({ length: int(4) }, () => {
              const balance = pick([0n, randBig(16), randBig(127)]);
              return {
                allowanceKey: w32(1 + int(3)),
                balance,
                consumed: chance(0.3)
                  ? balance + 1n + randBig(8)
                  : balance - (balance > 0n ? randBig(8) % balance : 0n),
              };
            });
          }
          const key = 1 + int(3);
          const amount = randAmount();
          const kind = pick(["plain", "dec", "priced", "unpriced"] as const);
          const di = randDecimals();
          const db = randDecimals();
          const [adapter, adapterName] = pick(adapters);
          let args: bigint[];
          let spend: string;
          switch (kind) {
            case "plain":
              args = [BigInt(key), amount];
              spend = `p.${amount}`;
              break;
            case "dec":
              args = [BigInt(key), amount, di, db];
              spend = `d.${amount}.${di}.${db}`;
              break;
            case "priced":
              args = [BigInt(key), amount, di, db, BigInt(adapter)];
              spend = `x.${amount}.${di}.${db}.${adapterName}`;
              break;
            case "unpriced":
              args = [BigInt(key), amount, di, db];
              spend = `x.${amount}.${di}.${db}.u`;
              break;
          }
          const data = call(
            `function fn(${args.map(() => "uint256").join(",")})`,
            args,
          );

          let got: string;
          let next: readonly Consumption[] = [];
          try {
            const [status, out] = await core.read.evaluate([
              evaluator.address,
              BigInt(cfg[kind]),
              zeroAddress,
              0n,
              data,
              0,
              list,
            ]);
            next = out;
            got =
              status === 0
                ? `ok:${out.map((c) => `${BigInt(c.allowanceKey)}.${c.balance}.${c.consumed}`).join(",")}`
                : `status:${status}`;
          } catch (error) {
            got = failureOf(error, core.abi);
          }

          const listStr =
            list.length === 0
              ? "-"
              : list
                  .map(
                    (c) =>
                      `${BigInt(c.allowanceKey)}.${c.balance}.${c.consumed}`,
                  )
                  .join(",");
          queries.push(`wa ${accStr} ${listStr} ${key} ${spend}`);
          results.push(got);
          const tag = got.startsWith("ok") ? "ok" : got;
          counts[tag] = (counts[tag] ?? 0) + 1;
          // thread the result, as Core does across a batch
          list = got.startsWith("ok") ? [...next] : chance(0.5) ? [] : list;
        }
      }

      const wants = lean(queries);
      queries.forEach((q, i) => {
        if (results[i] !== wants[i]) {
          failures.push(
            `${q}\n  contract: ${results[i]}\n  lean:     ${wants[i]}`,
          );
        }
      });
      console.log(`${queries.length} spends compared, outcomes:`, counts);
      assert.deepEqual(failures.slice(0, 10), []);
    },
  );

  /**
   * Finding: an overflow in `Units.align` panics instead of failing with a
   * status, and the panic escapes an `Or`. Here the second branch allows
   * any amount to the treasury, but an amount whose scaling overflows
   * reverts the whole evaluation; one that merely exceeds the allowance
   * falls through to it. The Lean model gives the same panic.
   */
  test(
    "a panic in an Or branch reverts instead of trying the next branch",
    { timeout: TIMEOUT },
    async () => {
      const conn = (await connection)!;
      const { evaluator, core, storeScopeConfig } = await setup(conn);
      const key = w32(0xa11);
      await core.write.setAllowance([key, 10n, 0n]);
      const amount = capture();
      const recipient = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: amount }), word({ as: recipient }))),
        rule: or(
          withinAllowance(key, amount, {
            inputDecimals: 0,
            balanceDecimals: 1,
          }),
          eq(uint(recipient), uint(7n)),
        ),
      });
      const run = async (a: bigint, r: bigint) => {
        try {
          const [status] = await core.read.evaluate([
            evaluator.address,
            BigInt(cfg),
            zeroAddress,
            0n,
            call("function fn(uint256,uint256)", [a, r]),
            0,
            [],
          ]);
          return `status:${status}`;
        } catch (error) {
          return failureOf(error, core.abi);
        }
      };
      // exceeds the allowance: the treasury branch passes
      assert.equal(await run(100n, 7n), "status:0");
      // 2^255 · 10 overflows: a panic, although the treasury branch would pass
      assert.equal(await run(1n << 255n, 7n), "panic");
      assert.deepEqual(lean([`wa 2577:10 - 2577 d.${1n << 255n}.0.1`]), [
        "panic",
      ]);
    },
  );
});
