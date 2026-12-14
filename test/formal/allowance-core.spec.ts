/**
 * Differential test of the allowance proofs (formal/Allowance), Core side:
 * `Roles` executions against the Lean transcription (`Allowance.exec`,
 * `Allowance.settle`, `Allowance.updateAllowance`, `Allowance.accrue`).
 *
 * 1. Through `Roles` with the evaluator-next `Evaluator`: random
 *    allowances (refill, cap, period; a stored timestamp in the past, in the
 *    future, or set from the block), metered by `fn(uint256 a, uint256 b)`
 *    with a `WithinAllowance` on `a` and, in an `And`, possibly on `b` (same
 *    allowance or another one), each plain, with decimals, or priced
 *    through a `MockPricing` adapter or the unpriced literal. Executions at
 *    random block times with amounts at, around and far above the limit;
 *    some steps are the owner's `updateAllowance` instead.
 * 2. Through `Roles` with an Evaluator that returns made-up consumption
 *    lists (`TestForgingConsumptionEvaluator`: duplicates, balances that
 *    are not the allowance's, more than it holds): what Core settles.
 *
 * For every step, the outcome (stored; `ConditionViolation(status)`; an
 * arithmetic panic; Core's `AllowanceExceeded`) and the stored balance and
 * timestamp of every allowance after it are what the Lean model gives. Before
 * every step, `accruedAllowance` at that block time is the model's `accrue`.
 *
 * An execution's outcome is read with an `eth_call` at the step's block time
 * (`blockOverrides`), then, if it passes, sent in a block at that time.
 *
 * Needs the Lean driver (`cd formal && lake build allowance-model`).
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { deployFactories } from "@zodiaceco/core-contracts/tooling";
import {
  encodeFunctionData,
  keccak256,
  parseAbi,
  toFunctionSelector,
  toHex,
  type Address,
  type Hex,
} from "viem";

import { network } from "../network.ts";
import { flattenCondition } from "../evaluator-next/helpers.ts";
import { and, withinAllowance, type Rule } from "../evaluator-next/rule.ts";
import { calldata, capture, tuple, word } from "../evaluator-next/shape.ts";
import {
  E18,
  LEAN_BUILT,
  U128,
  U256,
  failureOf,
  lean,
  makeGen,
} from "./allowance-lean.ts";

const SCENARIOS = Number(process.env.ALLOWANCE_SCENARIOS ?? 60);
const STEPS = Number(process.env.ALLOWANCE_STEPS ?? 12);
const SEED = Number(process.env.ALLOWANCE_SEED ?? 1);

const FN = parseAbi(["function fn(uint256 a, uint256 b)"]);
const SELECTOR = toFunctionSelector("fn(uint256,uint256)");

const test = LEAN_BUILT ? it : it.skip;
// Larger runs (the env variables above) take minutes.
const TIMEOUT = 3_600_000;

type Units =
  | { kind: "plain" }
  | { kind: "dec"; di: bigint; db: bigint }
  | { kind: "priced"; di: bigint; db: bigint; adapter: Address; name: string }
  | { kind: "unpriced"; di: bigint; db: bigint };

describe("Allowances: Roles (evaluator-next) against Lean", () => {
  const connection = LEAN_BUILT ? network.create() : undefined;
  after(async () => {
    await (await connection)?.close();
  });

  async function deploy(
    evaluatorName: "EvaluatorNext" | "TestForgingConsumptionEvaluator",
  ) {
    const { viem, provider } = (await connection)!;
    const [owner, member] = await viem.getWalletClients();
    const publicClient = await viem.getPublicClient();
    await deployFactories({ provider });
    const evaluator = await viem.deployContract(evaluatorName);
    const avatar = await viem.deployContract("TestAvatar");
    const testContract = await viem.deployContract("TestContract");
    const roles = await viem.deployContract("Roles", [
      owner.account.address,
      avatar.address,
      avatar.address,
      evaluator.address,
    ]);
    const roleKey = keccak256(toHex("ROLE"));
    await roles.write.grantRole([member.account.address, roleKey, 0n, 0n, 0n]);
    await roles.write.setDefaultRole([member.account.address, roleKey]);
    await roles.write.scopeTarget([roleKey, testContract.address]);

    const execData = (a: bigint, b: bigint) =>
      encodeFunctionData({
        abi: roles.abi,
        functionName: "execTransactionFromModule",
        args: [
          testContract.address,
          0n,
          encodeFunctionData({ abi: FN, functionName: "fn", args: [a, b] }),
          0,
        ],
      });

    /** The member's execution at block time `t`: simulated at `t`, then
     *  sent in a block at `t` if it passes. Returns the failure, if any. */
    async function execAt(
      t: bigint,
      a: bigint,
      b: bigint,
    ): Promise<string | undefined> {
      const data = execData(a, b);
      try {
        await publicClient.call({
          account: member.account,
          to: roles.address,
          data,
          blockOverrides: { time: t },
        });
      } catch (error) {
        return failureOf(error, roles.abi);
      }
      await setNextBlockTimestamp(t);
      await member.sendTransaction({ to: roles.address, data });
      return undefined;
    }

    async function setNextBlockTimestamp(t: bigint) {
      await (await connection)!.networkHelpers.time.setNextBlockTimestamp(t);
    }

    async function accruedAt(t: bigint, key: Hex) {
      const [balance, timestamp] = (await publicClient.readContract({
        address: roles.address,
        abi: roles.abi,
        functionName: "accruedAllowance",
        args: [key],
        blockOverrides: { time: t },
      } as never)) as unknown as [bigint, bigint];
      return `${balance}:${timestamp}`;
    }

    return {
      viem,
      owner,
      member,
      evaluator,
      roles,
      roleKey,
      testContract,
      execAt,
      accruedAt,
      setNextBlockTimestamp,
    };
  }

  test(
    `stores what the Lean model stores (${SCENARIOS} scenarios × ${STEPS} steps)`,
    { timeout: TIMEOUT },
    async () => {
      const env = await deploy("EvaluatorNext");
      const {
        viem,
        evaluator,
        roles,
        roleKey,
        testContract,
        execAt,
        accruedAt,
        setNextBlockTimestamp,
      } = env;
      const { time } = (await connection)!.networkHelpers;
      const { int, chance, pick, randBig } = makeGen(SEED);

      const adapters: [Address, string][] = [];
      for (const p of [
        E18,
        2n * E18,
        E18 / 3n,
        1n,
        0n,
        10n ** 30n,
        randBig(64),
        1n << 200n,
      ]) {
        adapters.push([
          (await viem.deployContract("MockPricing", [p])).address,
          `${p}`,
        ]);
      }
      adapters.push([
        (await viem.deployContract("MockPricingReverting")).address,
        "r",
      ]);

      const randUnits = (): Units => {
        const k = int(4);
        const di = BigInt(chance(0.9) ? int(28) : pick([58, 60, 77, 78, 80]));
        const db = BigInt(chance(0.9) ? int(28) : pick([58, 60, 77, 78, 80]));
        if (k === 0) return { kind: "plain" };
        if (k === 1) return { kind: "dec", di, db };
        if (k === 2) return { kind: "unpriced", di, db };
        const [adapter, name] = pick(adapters);
        return { kind: "priced", di, db, adapter, name };
      };
      const ruleFor = (
        key: Hex,
        amount: ReturnType<typeof capture>,
        u: Units,
      ): Rule =>
        u.kind === "plain"
          ? withinAllowance(key, amount)
          : u.kind === "dec"
            ? withinAllowance(key, amount, {
                inputDecimals: u.di,
                balanceDecimals: u.db,
              })
            : withinAllowance(key, amount, {
                inputDecimals: u.di,
                balanceDecimals: u.db,
                adapter: u.kind === "priced" ? BigInt(u.adapter) : undefined,
                params: "0x",
              });
      const spendFor = (amount: bigint, u: Units) =>
        u.kind === "plain"
          ? `p.${amount}`
          : u.kind === "dec"
            ? `d.${amount}.${u.di}.${u.db}`
            : `x.${amount}.${u.di}.${u.db}.${u.kind === "priced" ? u.name : "u"}`;

      const queries: string[] = [];
      const results: string[] = [];
      const counts: Record<string, number> = {};

      for (let sc = 0; sc < SCENARIOS; sc++) {
        const keys: Hex[] = [
          keccak256(toHex(`A${sc}`)),
          keccak256(toHex(`B${sc}`)),
        ];

        // ---- the allowances
        const latest = BigInt(await time.latest());
        for (const key of keys) {
          const tsChoice = int(3);
          await roles.write.setAllowance([
            key,
            pick([0n, randBig(16), randBig(64), randBig(128), U128]),
            pick([0n, randBig(16), randBig(64), 1n]),
            pick([0n, randBig(8), randBig(16), randBig(64)]),
            pick([0n, 1n, 7n, 100n, 3600n, BigInt(int(1000))]),
            tsChoice === 0
              ? 0n
              : tsChoice === 1
                ? latest - BigInt(int(5000))
                : latest + BigInt(int(500)),
          ]);
        }
        const head: string[] = [];
        for (const [i, key] of keys.entries()) {
          const [refill, maxRefill, period, balance, timestamp] =
            await roles.read.allowances([key]);
          head.push(
            `${i + 1}:${refill}:${maxRefill}:${period}:${balance}:${timestamp}`,
          );
        }

        // ---- how fn(a, b) is metered: a always, b maybe, same key or the other
        const ua = randUnits();
        const bKey = chance(0.4) ? -1 : int(2);
        const ub = randUnits();
        const a = capture();
        const b = capture();
        const rule =
          bKey < 0
            ? ruleFor(keys[0], a, ua)
            : and(ruleFor(keys[0], a, ua), ruleFor(keys[bKey], b, ub));
        const packed = await evaluator.read.pack([
          flattenCondition({
            shape: calldata(tuple(word({ as: a }), word({ as: b }))),
            rule,
          }),
        ]);
        await roles.write.allowFunction([
          roleKey,
          testContract.address,
          SELECTOR,
          packed,
          0,
        ]);

        const states = async () => {
          const out: string[] = [];
          for (const [i, key] of keys.entries()) {
            const [, , , balance, timestamp] = await roles.read.allowances([
              key,
            ]);
            out.push(`${i + 1}:${balance}:${timestamp}`);
          }
          return out.join(",");
        };

        // ---- the steps
        const steps: string[] = [];
        const got: string[] = [];
        let t = BigInt(await time.latest());
        const randAmount = () =>
          pick([
            0n,
            1n,
            randBig(4),
            randBig(8),
            randBig(16),
            randBig(32),
            randBig(64),
            U128,
            U256,
            randBig(256),
          ]);
        for (let s = 0; s < STEPS; s++) {
          t += pick([
            1n,
            5n,
            60n,
            99n,
            100n,
            101n,
            3600n,
            BigInt(1 + int(2000)),
          ]);
          const k = int(2);
          steps.push(`a/${t}/${k + 1}`);
          got.push(await accruedAt(t, keys[k]));

          if (chance(0.15)) {
            // the owner changes the refill
            const m = pick([0n, randBig(16), randBig(64)]);
            const r = pick([0n, randBig(8), randBig(16)]);
            const p = pick([0n, 1n, 60n, 100n, BigInt(int(1000))]);
            await setNextBlockTimestamp(t);
            await roles.write.updateAllowance([keys[k], m, r, p]);
            steps.push(`u/${t}/${k + 1}/${m}/${r}/${p}`);
            got.push(`ok:${await states()}`);
            continue;
          }
          const av = randAmount();
          const bv = randAmount();
          const path = [`1@${spendFor(av, ua)}`];
          if (bKey >= 0) path.push(`${bKey + 1}@${spendFor(bv, ub)}`);
          steps.push(`e/${t}/${path.join(",")}`);
          const failure = await execAt(t, av, bv);
          got.push(failure ?? `ok:${await states()}`);
        }

        queries.push(`ex ${head.join(",")} ${steps.join(" ")}`);
        results.push(got.join(" "));
      }

      const wants = lean(queries);
      const failures: string[] = [];
      queries.forEach((q, i) => {
        const g = results[i].split(" ");
        const w = wants[i].split(" ");
        for (const [j, x] of g.entries()) {
          const tag = x.startsWith("ok") ? "ok" : /^\d/.test(x) ? "accrued" : x;
          counts[tag] = (counts[tag] ?? 0) + 1;
          if (x !== w[j]) {
            failures.push(
              `${q}\n  step ${j}: contract ${x}\n          lean     ${w[j]}`,
            );
            break;
          }
        }
      });
      console.log(`${queries.length} scenarios, outcomes:`, counts);
      assert.deepEqual(failures.slice(0, 5), []);
    },
  );

  test(
    `settles any consumption list as the Lean model does (${SCENARIOS} scenarios × ${STEPS} executions)`,
    { timeout: TIMEOUT },
    async () => {
      const { evaluator, roles, roleKey, testContract, execAt, accruedAt } =
        await deploy("TestForgingConsumptionEvaluator");
      const { time } = (await connection)!.networkHelpers;
      const { int, chance, pick, randBig } = makeGen(SEED + 1000);
      await roles.write.allowFunction([
        roleKey,
        testContract.address,
        SELECTOR,
        "0x00",
        0,
      ]);

      const queries: string[] = [];
      const results: string[] = [];
      const counts: Record<string, number> = {};

      for (let sc = 0; sc < SCENARIOS; sc++) {
        const keys: Hex[] = [
          keccak256(toHex(`F${sc}`)),
          keccak256(toHex(`G${sc}`)),
        ];
        const unset = keccak256(toHex(`H${sc}`)); // never configured
        const latest = BigInt(await time.latest());
        for (const key of keys) {
          await roles.write.setAllowance([
            key,
            pick([0n, randBig(8), randBig(16), randBig(64)]),
            pick([0n, randBig(16), 1n]),
            pick([0n, randBig(4), randBig(8)]),
            pick([0n, 1n, 10n, 100n]),
            chance(0.5) ? 0n : latest - BigInt(int(1000)),
          ]);
        }
        const head: string[] = [];
        for (const [i, key] of keys.entries()) {
          const [refill, maxRefill, period, balance, timestamp] =
            await roles.read.allowances([key]);
          head.push(
            `${i + 1}:${refill}:${maxRefill}:${period}:${balance}:${timestamp}`,
          );
        }
        const states = async () => {
          const out: string[] = [];
          for (const [i, key] of keys.entries()) {
            const [, , , balance, timestamp] = await roles.read.allowances([
              key,
            ]);
            out.push(`${i + 1}:${balance}:${timestamp}`);
          }
          return out.join(",");
        };

        const steps: string[] = [];
        const got: string[] = [];
        for (let s = 0; s < STEPS; s++) {
          const forged = Array.from({ length: int(4) }, () => ({
            allowanceKey: pick([...keys, unset]),
            balance: pick([0n, randBig(16), U128]),
            consumed: pick([0n, randBig(4), randBig(8), randBig(16), U128]),
          }));
          await evaluator.write.setForged([forged]);
          const t =
            BigInt(await time.latest()) +
            pick([1n, 10n, 100n, BigInt(1 + int(500))]);
          const k = int(2);
          steps.push(`a/${t}/${k + 1}`);
          got.push(await accruedAt(t, keys[k]));
          const list = forged
            .map(
              (c) =>
                `${c.allowanceKey === keys[0] ? 1 : c.allowanceKey === keys[1] ? 2 : 3}.${c.balance}.${c.consumed}`,
            )
            .join(",");
          steps.push(`f/${t}/${list || "-"}`);
          const failure = await execAt(t, 0n, 0n);
          got.push(failure ?? `ok:${await states()}`);
        }
        queries.push(`ex ${head.join(",")} ${steps.join(" ")}`);
        results.push(got.join(" "));
      }

      const wants = lean(queries);
      const failures: string[] = [];
      queries.forEach((q, i) => {
        const g = results[i].split(" ");
        const w = wants[i].split(" ");
        for (const [j, x] of g.entries()) {
          const tag = x.startsWith("ok") ? "ok" : /^\d/.test(x) ? "accrued" : x;
          counts[tag] = (counts[tag] ?? 0) + 1;
          if (x !== w[j]) {
            failures.push(
              `${q}\n  step ${j}: contract ${x}\n          lean     ${w[j]}`,
            );
            break;
          }
        }
      });
      console.log(`${queries.length} scenarios, outcomes:`, counts);
      assert.deepEqual(failures.slice(0, 5), []);
    },
  );
});
