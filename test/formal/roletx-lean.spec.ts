/**
 * Differential test of signed `RoleTx` execution (formal/EndToEnd/RoleTx).
 *
 * 1. Digests: the Lean `structHash` and `digest` (with the executable
 *    keccak256) equal viem's EIP-712 `hashStruct` / `hashTypedData` for
 *    random `RoleTx`, chains and Roles addresses.
 * 2. Relays on chain: a random sequence of signed executions (by modules of
 *    different roles and by a non-module; for the signer's module or another;
 *    under its role, another or none; deadlines passed or not; salts reused),
 *    replays of earlier submissions, and invalidations. Each submission is
 *    signed over the Lean digest and relayed by a non-module. The outcome is
 *    compared with `EndToEnd.relay` (then membership): whether it executes;
 *    if so, the call the recorder saw, and whose membership paid the use
 *    (attribution to `roleTx.module` under `roleTx.roleKey`). The
 *    `consumed` mark on chain is compared after every step.
 *
 * Needs the Lean driver (`cd formal && lake build multisend-model`).
 * `ROLETX_CASES`, `ROLETX_STEPS`, `ROLETX_SEED`.
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  hashStruct,
  hashTypedData,
  isAddressEqual,
  keccak256,
  parseEventLogs,
  toBytes,
  toHex,
  type Address,
  type Hex,
} from "viem";
import { mnemonicToAccount } from "viem/accounts";

import { network } from "../network.ts";
import { ROLE_TX_TYPES, type RoleTx } from "../roleTx.ts";
import { createSetup } from "../setup.ts";
import { hasLean, lean, makeGen } from "./lean-driver.ts";

const CASES = Number(process.env.ROLETX_CASES ?? 300);
const STEPS = Number(process.env.ROLETX_STEPS ?? 200);
const SEED = Number(process.env.ROLETX_SEED ?? 1);

// generous: the fuzz runs many transactions
const TIMEOUT = 3_600_000;

const connection = hasLean ? await network.create() : undefined;
const MNEMONIC = "test test test test test test test test test test test junk";
const MAX64 = 2n ** 64n - 1n;
const TYPE =
  "RoleTx(address to,uint256 value,bytes data,uint8 operation,bytes32 roleKey,address module,bytes32 salt,uint64 deadline)";

const rtLine = (chainId: number | bigint, self: Address, r: RoleTx) =>
  `${chainId} ${BigInt(self)} ${BigInt(r.to)} ${r.value} ${r.operation} ${BigInt(r.roleKey)} ${BigInt(r.module)} ${BigInt(r.salt)} ${r.deadline} ${r.data}`;

describe("Signed RoleTx against Lean", () => {
  after(async () => {
    await connection?.close();
  });

  (hasLean ? it : it.skip)(
    `digests agree with viem (${CASES} RoleTx)`,
    { timeout: TIMEOUT },
    async () => {
      const { int, pick, randHex } = makeGen(SEED);
      const cases = Array.from({ length: CASES }, () => {
        const r: RoleTx = {
          to: randHex(20),
          value: BigInt(pick([0n, 1n, BigInt(randHex(32))])),
          data: randHex(pick([0, 4, int(200)])),
          operation: int(2),
          roleKey: randHex(32),
          module: randHex(20),
          salt: randHex(32),
          deadline: pick([0n, MAX64, BigInt(randHex(8))]),
        };
        return {
          r,
          chainId: pick([1, 100, 31337, int(2 ** 31)]),
          self: randHex(20),
        };
      });
      const out = lean(
        cases.map(({ r, chainId, self }) => `rt ${rtLine(chainId, self, r)}`),
      );
      for (let k = 0; k < CASES; k++) {
        const { r, chainId, self } = cases[k];
        const [typeHash, structHash, digest] = out[k].split(" ");
        assert.equal(typeHash, keccak256(toBytes(TYPE)));
        assert.equal(
          structHash,
          hashStruct({ data: r, primaryType: "RoleTx", types: ROLE_TX_TYPES }),
        );
        assert.equal(
          digest,
          hashTypedData({
            domain: { chainId, verifyingContract: self },
            types: ROLE_TX_TYPES,
            primaryType: "RoleTx",
            message: r,
          }),
        );
      }
    },
  );

  (hasLean ? it : it.skip)(
    `relays as the Lean model predicts (${STEPS} steps)`,
    { timeout: TIMEOUT },
    async () => {
      const { viem } = connection!;
      const { int, chance, pick, randHex } = makeGen(SEED + 1);
      const publicClient = await viem.getPublicClient();
      const wallets = await viem.getWalletClients();
      const [owner] = wallets;
      const relayer = wallets[9];
      // signers: three modules (A, B with role R; C with role R2) and D, not a module
      const signers = [1, 2, 3, 4].map((i) =>
        mnemonicToAccount(MNEMONIC, { addressIndex: i }),
      );
      const [A, B, C, D] = signers;
      assert.ok(isAddressEqual(A.address, wallets[1].account.address));

      const avatar = await viem.deployContract("TestAvatar");
      await owner.sendTransaction({ to: avatar.address, value: 10n ** 18n });
      const evaluator = await viem.deployContract("MockScriptedEvaluator", [
        false,
      ]);
      const roles = await createSetup(connection!).deployRolesMod(
        owner.account.address,
        avatar.address,
        avatar.address,
        evaluator.address,
      );
      const recorder = await viem.deployContract("MockRecorder");
      const R = toHex(1n, { size: 32 });
      const R2 = toHex(2n, { size: 32 });
      const memberOf: [Address, Hex][] = [
        [A.address, R],
        [B.address, R],
        [C.address, R2],
      ];
      for (const [m, role] of memberOf) {
        await roles.write.grantRole([m, role, 0n, 0n, 1000n]);
      }
      for (const role of [R, R2]) {
        await roles.write.allowTarget([role, recorder.address, "0x", 3]);
      }
      const chainId = await publicClient.getChainId();
      const isModule = (a: Address) =>
        [A, B, C].some((s) => isAddressEqual(s.address, a));
      const holds = (m: Address, role: Hex) =>
        memberOf.some(([x, r]) => isAddressEqual(x, m) && r === role);
      const usesOf = async () =>
        Promise.all(
          memberOf.map(
            async ([m, role]) => (await roles.read.membershipOf([m, role]))[3],
          ),
        );

      const consumed = new Set<string>();
      const submitted: { r: RoleTx; sig: Hex; signer: Address; digest: Hex }[] =
        [];
      const failures: string[] = [];
      const tally = { executed: 0, refused: 0, replays: 0, invalidations: 0 };

      for (let step = 0; step < STEPS; step++) {
        const latest = BigInt((await publicClient.getBlock()).timestamp);
        const action = int(10);

        if (action === 8 && submitted.length) {
          // the signer invalidates one of its digests
          const { signer, digest } = pick(submitted);
          const w = wallets.find((x) =>
            isAddressEqual(x.account.address, signer),
          )!;
          await roles.write.invalidate([digest], { account: w.account });
          consumed.add(`${signer}:${digest}`);
          tally.invalidations++;
          continue;
        }

        let sub: (typeof submitted)[number];
        if (action >= 6 && submitted.length) {
          sub = pick(submitted);
          tally.replays++;
        } else {
          const signer = pick([A, A, B, B, C, D]);
          const own = signer === C ? R2 : R;
          const r: RoleTx = {
            to: recorder.address,
            value: BigInt(int(3)),
            data: chance(0.1) ? randHex(int(4)) : randHex(4 + int(36)),
            operation: int(2),
            roleKey: chance(0.75) ? own : pick([R, R2, randHex(32)]),
            module: chance(0.85) ? signer.address : pick(signers).address,
            salt: toHex(BigInt(int(3)), { size: 32 }),
            deadline: chance(0.8)
              ? pick([MAX64, latest + 1000n])
              : latest - 10n,
          };
          const [rt] = lean([`rt ${rtLine(chainId, roles.address, r)}`]);
          const digest = rt.split(" ")[2] as Hex;
          const sig = await signer.sign({ hash: digest });
          sub = { r, sig, signer: signer.address, digest };
          submitted.push(sub);
        }
        const { r, sig, signer, digest } = sub;
        const key = `${signer}:${digest}`;
        assert.equal(
          await roles.read.consumed([signer, digest]),
          consumed.has(key),
        );

        const [want] = lean([
          `rl ${chainId} ${BigInt(roles.address)} ${latest + 1n} ${BigInt(signer)} ${isModule(signer) ? 1 : 0} ${consumed.has(key) ? 1 : 0} ${holds(r.module, r.roleKey) ? 1 : 0} ${rtLine(chainId, roles.address, r).split(" ").slice(2).join(" ")}`,
        ]);

        const usesBefore = await usesOf();
        let got: string;
        try {
          const hash = await roles.write.execTransactionWithRoleSigned(
            [r, sig],
            {
              account: relayer.account,
            },
          );
          const rc = await publicClient.waitForTransactionReceipt({ hash });
          const calls = parseEventLogs({
            abi: recorder.abi,
            eventName: "Called",
            logs: rc.logs,
          });
          const usesAfter = await usesOf();
          const paid = memberOf.filter(
            (_, i) => usesAfter[i] !== usesBefore[i],
          );
          if (calls.length !== 1 || paid.length !== 1) {
            got = `ok but ${calls.length} calls, ${paid.length} memberships charged`;
          } else {
            const e = calls[0].args;
            const op = isAddressEqual(e.context, avatar.address) ? 1 : 0;
            // a delegatecall carries no value of its own: take the signed one
            const value = op ? r.value : e.value;
            got = `ok ${BigInt(e.self)}:${value}:${e.data}:${op}:${BigInt(paid[0][1])}:${BigInt(paid[0][0])}`;
          }
          consumed.add(key);
          tally.executed++;
        } catch (e) {
          if (process.env.ROLETX_DEBUG)
            console.log(
              step,
              want.slice(0, 4),
              (e as Error).message
                .split("\n")
                .filter((l) => /Error|Details/.test(l))
                .join(" | "),
              r.deadline,
              latest,
            );
          got = "revert";
          tally.refused++;
        }
        assert.equal(
          await roles.read.consumed([signer, digest]),
          consumed.has(key),
        );
        if (got !== want)
          failures.push(`step ${step}: chain ${got}, Lean ${want}`);
      }
      console.log(
        `      ${STEPS} steps: ${tally.executed} executed, ${tally.refused} refused (${tally.replays} replays submitted), ${tally.invalidations} invalidations`,
      );
      assert.deepEqual(failures.slice(0, 5), []);
      assert.ok(tally.executed > 0 && tally.refused > 0);
    },
  );
});
