/**
 * Differential test of Core's authorization and settlement
 * (formal/EndToEnd: `authorize`, `settleAll`, `settleMembership`).
 *
 * The evaluator is `MockScriptedEvaluator`: its verdict is a fixed function
 * of the transaction (mirrored by `mockEval` in the driver), so the test
 * exercises what Core does around it for any evaluator answer:
 * - scope resolution: random roles with target, function and global
 *   entries, in random order, options included;
 * - calldata of every length, empty and shorter than a selector;
 * - MultiSend batches, valid and malformed, sending value or calling;
 * - consumptions threaded through a batch, duplicates included, settled
 *   against allowances with and without refill (`Accrual.accrue`, caps,
 *   balances above the cap, `AllowanceExceeded`);
 * - memberships with limited uses (an execution is one use).
 *
 * Each case starts from a fresh role and runs one to three executions; after
 * each, the outcome (revert, failed call, or success), the
 * `ConsumeAllowance` events, the membership and the allowances (balance and
 * timestamp) are compared
 * with the Lean model (`ex` query).
 *
 * Needs the Lean driver (`cd formal && lake build multisend-model`).
 * `CORE_CASES`, `CORE_SEED`.
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  bytesToHex,
  concat,
  encodeFunctionData,
  encodePacked,
  hexToBytes,
  isAddressEqual,
  parseAbi,
  parseEventLogs,
  toFunctionSelector,
  toHex,
  type Address,
  type Hex,
} from "viem";

import { network } from "../network.ts";
import { createSetup } from "../setup.ts";
import { hasLean, lean, makeGen } from "./lean-driver.ts";

const CASES = Number(process.env.CORE_CASES ?? 150);
const SEED = Number(process.env.CORE_SEED ?? 1);

// generous: the fuzz runs many transactions
const TIMEOUT = 3_600_000;

const connection = hasLean ? await network.create() : undefined;
const msAbi = parseAbi(["function multiSend(bytes transactions)"]);
const SELS = ["0x11111111", "0x22222222", "0xaabbccdd"] as const;
const ROLE = toHex(7n, { size: 32 });
const KEYS = [1n, 2n, 3n].map((k) => toHex(k, { size: 32 }));
const PERIOD = 3600n;

describe("Core: authorization and settlement against Lean", () => {
  after(async () => {
    await connection?.close();
  });

  (hasLean ? it : it.skip)(
    `every execution as the Lean model predicts (${CASES} roles)`,
    { timeout: TIMEOUT },
    async () => {
      const { viem, networkHelpers } = connection!;
      const { int, chance, pick, randHex } = makeGen(SEED);
      const publicClient = await viem.getPublicClient();
      const [owner, member] = await viem.getWalletClients();

      async function base() {
        const avatar = await viem.deployContract("TestAvatar");
        await owner.sendTransaction({ to: avatar.address, value: 10n ** 19n });
        const evaluator = await viem.deployContract("MockScriptedEvaluator", [
          true,
        ]);
        const roles = await createSetup(connection!).deployRolesMod(
          owner.account.address,
          avatar.address,
          avatar.address,
          evaluator.address,
        );
        const { multisend } = await createSetup(connection!).deployMultiSend(
          roles,
        );
        const recorders: Address[] = [];
        for (let i = 0; i < 4; i++)
          recorders.push((await viem.deployContract("MockRecorder")).address);
        await roles.write.setDefaultRole([member.account.address, ROLE]);
        return { roles, ms: multisend.address, recorders };
      }

      const failures: string[] = [];
      const reasons: Record<string, number> = {};
      const tally = { revert: 0, fail: 0, ok: 0, batches: 0, charged: 0 };

      for (let c = 0; c < CASES; c++) {
        const { roles, ms, recorders } = await networkHelpers.loadFixture(base);

        // a random role, written in order
        const spec: string[] = [];
        const randOpt = () => (chance(0.5) ? 3 : int(4));
        for (const r of recorders) {
          // none, target, function, target then function
          const kind = pick([0, 1, 1, 1, 2, 2, 3, 3]);
          if (kind === 1 || kind === 3) {
            const opt = randOpt();
            await roles.write.allowTarget([ROLE, r, "0x", opt]);
            spec.push(`T.${BigInt(r)}.${opt}`);
          }
          if (kind >= 2) {
            await roles.write.scopeTarget([ROLE, r]);
            spec.push(`S.${BigInt(r)}`);
            for (const sel of SELS) {
              if (chance(0.6)) {
                const opt = randOpt();
                await roles.write.allowFunction([ROLE, r, sel, "0x", opt]);
                spec.push(`F.${BigInt(r)}.${BigInt(sel)}.${opt}`);
              }
            }
          }
        }
        // MultiSend itself: calls to it that are not batches reach the avatar
        if (chance(0.3)) {
          await roles.write.allowTarget([ROLE, ms, "0x", 3]);
          spec.push(`T.${BigInt(ms)}.3`);
        }
        for (const sel of SELS) {
          if (chance(0.25)) {
            await roles.write.allowFunctionGlobally([ROLE, sel, "0x"]);
            spec.push(`G.${BigInt(sel)}`);
          }
        }
        // allowances, some refilling, and a membership. A refilling one
        // starts half a period off a refill, so the block time of an
        // execution (estimated as one past the latest block) cannot cross one.
        const latest0 = BigInt((await publicClient.getBlock()).timestamp);
        for (const key of KEYS) {
          const balance = BigInt(int(4) === 0 ? 0 : int(400));
          if (chance(0.5)) {
            await roles.write.setAllowance([key, balance, 0n, 0n, 0n, 0n]);
          } else {
            const maxRefill = chance(0.3) ? 0n : BigInt(int(500));
            const refill = BigInt(int(100));
            const ts = latest0 - BigInt(int(4)) * PERIOD - PERIOD / 2n;
            await roles.write.setAllowance([
              key,
              balance,
              maxRefill,
              refill,
              PERIOD,
              ts,
            ]);
          }
        }
        const uses = pick([0n, 1n, 2n, 3n]);
        await roles.write.grantRole([
          member.account.address,
          ROLE,
          0n,
          0n,
          uses,
        ]);

        // a random call
        const randData = (): Hex => {
          const k = int(10);
          if (k === 0) return "0x";
          if (k === 1) return randHex(1 + int(3));
          const tail = hexToBytes(randHex(int(9)));
          // byte 4 of the calldata (tail[0]) decides the status, byte 5 the charge
          if (tail.length && chance(0.15)) tail[0] = 0xf0 + int(16);
          return concat([k === 2 ? randHex(4) : pick(SELS), bytesToHex(tail)]);
        };
        const randBatch = (): { value: bigint; op: number; data: Hex } => {
          const txs = Array.from({ length: 1 + int(3) }, () => ({
            op: chance(0.7) ? 0 : 1,
            to: pick(recorders),
            value: BigInt(chance(0.7) ? 0 : int(3)),
            data: randData(),
          }));
          let batch = hexToBytes(
            concat(
              txs.map((t) =>
                encodePacked(
                  ["uint8", "address", "uint256", "uint256", "bytes"],
                  [
                    t.op,
                    t.to,
                    t.value,
                    BigInt(hexToBytes(t.data).length),
                    t.data,
                  ],
                ),
              ),
            ),
          );
          if (chance(0.1)) batch = batch.slice(0, batch.length - 1 - int(20));
          if (chance(0.05)) batch = new Uint8Array();
          const data = encodeFunctionData({
            abi: msAbi,
            functionName: "multiSend",
            args: [bytesToHex(batch)],
          });
          return {
            value: chance(0.1) ? 1n : 0n,
            op: chance(0.9) ? 1 : 0,
            data: chance(0.1) ? (data.slice(0, 2 + 2 * int(4)) as Hex) : data,
          };
        };

        const steps = 1 + int(3);
        for (let s = 0; s < steps; s++) {
          let call: { to: Address; value: bigint; op: number; data: Hex };
          const k = int(20);
          if (k < 7) {
            call = { to: ms, ...randBatch() };
            tally.batches++;
          } else if (k < 9) {
            // MultiSend, not a batch: checked as one call; the avatar's call fails
            call = { to: ms, value: 0n, op: int(2), data: randData() };
          } else {
            call = {
              to: pick(recorders),
              value: BigInt(chance(0.7) ? 0 : int(3)),
              op: chance(0.8) ? 0 : 1,
              data: randData(),
            };
          }

          // the state before, from the chain
          const [, start, end, usesLeft] = await roles.read.membershipOf([
            member.account.address,
            ROLE,
          ]);
          const m = (BigInt(start) << 192n) | (BigInt(end) << 128n) | usesLeft;
          const allows: string[] = [];
          const before: string[] = [];
          for (const key of KEYS) {
            const [refill, maxRefill, period, balance, timestamp] =
              await roles.read.allowances([key]);
            allows.push(
              `${balance}:${maxRefill}:${refill}:${period}:${timestamp}`,
            );
            before.push(`${balance}:${timestamp}`);
          }
          const now = BigInt((await publicClient.getBlock()).timestamp) + 1n;

          const [want] = lean([
            `ex ${BigInt(ms)} ${spec.join(",") || "-"} ${m} ${allows.join(".")} ${now} ${BigInt(call.to)} ${call.value} ${call.op} ${call.data}`,
          ]);

          let got: string;
          try {
            const hash = await roles.write.execTransactionFromModule(
              [call.to, call.value, call.data, call.op],
              { account: member.account },
            );
            const rc = await publicClient.waitForTransactionReceipt({ hash });
            const evs = parseEventLogs({
              abi: roles.abi,
              eventName: "ConsumeAllowance",
              logs: rc.logs.filter((l) =>
                isAddressEqual(l.address, roles.address),
              ),
            }).map(
              (l) =>
                `${BigInt(l.args.allowanceKey)}:${l.args.consumed}:${l.args.newBalance}`,
            );
            const [, s2, e2, u2] = await roles.read.membershipOf([
              member.account.address,
              ROLE,
            ]);
            const m2 = (BigInt(s2) << 192n) | (BigInt(e2) << 128n) | u2;
            const after: string[] = [];
            for (const key of KEYS) {
              const [, , , balance, timestamp] = await roles.read.allowances([
                key,
              ]);
              after.push(`${balance}:${timestamp}`);
            }
            got =
              evs.length === 0 &&
              m2 === m &&
              after.join(".") === before.join(".")
                ? "fail"
                : `ok ${evs.join(";") || "-"} ${m2} ${after.join(".")}`;
          } catch (e) {
            const name =
              /Error: (\w+)/.exec((e as Error).message)?.[1] ?? "other";
            reasons[name] = (reasons[name] ?? 0) + 1;
            got = "revert";
          }
          // a success that settled nothing would read as "fail": every
          // checked transaction leaves a record, so that cannot happen
          if (got !== want) {
            failures.push(
              `case ${c} step ${s}: chain ${got}, Lean ${want}: ${spec.join(",")} ${JSON.stringify(call, (_, v) => (typeof v === "bigint" ? `${v}` : v))}`,
            );
          }
          const kind = want.split(" ")[0] as "revert" | "fail" | "ok";
          tally[kind]++;
          if (
            kind === "ok" &&
            / [0-9]:[1-9]/.test(` ${want.split(" ")[1].replaceAll(";", " ")}`)
          )
            tally.charged++;
        }
      }
      console.log(
        `      ${CASES} roles: ${tally.ok} executions settled (${tally.charged} charging an allowance), ${tally.fail} failed calls, ${tally.revert} reverted; ${tally.batches} were MultiSend calls`,
      );
      console.log(`      reverts: ${JSON.stringify(reasons)}`);
      assert.deepEqual(failures.slice(0, 5), []);
      assert.ok(tally.ok > 0 && tally.revert > 0);
    },
  );
});
