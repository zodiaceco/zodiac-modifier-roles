/**
 * Differential test of Core as a state machine (formal/Access): the Lean
 * transcription `Access.stepAct` against a deployed `Roles`, on random
 * sequences of calls by the owner, modules and strangers, with calls into
 * Roles made from inside executions (reentrant executions, owner setters,
 * `renounceRole`, `invalidate`).
 *
 * Every actor is a contract (`AccessPuppet`, which forwards calls) or an
 * EOA; the owner is a puppet, so that it can also act during an execution.
 * Executions target `MockRecorder` or `AccessScript`, which, when called,
 * makes the calls loaded into it (each through a puppet, catching reverts),
 * then reverts if told to. The evaluator is `MockScriptedEvaluator(true)`
 * (statuses and charges from the calldata). Relayed executions are signed
 * by EOA modules (ECDSA, sometimes the high-`s` twin) or by an ERC-1271
 * module (`TestERC1271Signer`), or are garbage, truncated, expired, for
 * the wrong module, or replays.
 *
 * Each top-level call is sent as a raw transaction at a block time the
 * test sets, and given to the model with that time and the signature
 * oracles read on chain (`ecrecover` and `isValidSignature` on the digest
 * viem computes). After each, the outcome (committed or reverted) and all
 * modelled storage are compared: owner, avatar, target, evaluator,
 * `initialized`, `modules[a]`, every membership word, clearance and
 * `scopeConfig` word, the code at every scope pointer, allowances,
 * unwrappers, default roles and `consumed` marks, over every address, role,
 * key and digest the run used.
 *
 * Needs the Lean driver (`cd formal && lake build access-model`).
 * `ACCESS_STEPS`, `ACCESS_SEED`.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import path from "node:path";
import { createInterface } from "node:readline";
import { after, describe, it } from "node:test";
import {
  concat,
  encodeAbiParameters,
  encodeFunctionData,
  getAddress,
  hashTypedData,
  keccak256,
  pad,
  parseAbi,
  size,
  slice,
  toHex,
  type Address,
  type Hex,
} from "viem";
import { mnemonicToAccount } from "viem/accounts";

import { network, type ContractOf } from "../network.ts";
import { ROLE_TX_TYPES, type RoleTx } from "../roleTx.ts";
import { createSetup } from "../setup.ts";
import { makeGen } from "./lean-driver.ts";

const STEPS = Number(process.env.ACCESS_STEPS ?? 300);
const SEED = Number(process.env.ACCESS_SEED ?? 1);
const TIMEOUT = 3_600_000;

const BIN = path.resolve(
  import.meta.dir,
  "../../formal/.lake/build/bin/access-model",
);
const hasModel = existsSync(BIN);

const MNEMONIC = "test test test test test test test test test test test junk";
const SECP_N =
  0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n;
const MAX64 = 2n ** 64n - 1n;

function startModel() {
  const child = spawn(BIN, [], { stdio: ["pipe", "pipe", "inherit"] });
  const lines = createInterface({ input: child.stdout });
  const waiting: ((l: string) => void)[] = [];
  lines.on("line", (l) => waiting.shift()?.(l));
  return {
    q: (line: string) =>
      new Promise<string>((resolve) => {
        waiting.push(resolve);
        child.stdin.write(line + "\n");
      }),
    kill: () => child.kill(),
  };
}

const n = (x: bigint | number | Hex | string) => BigInt(x).toString();
const b32 = (x: bigint) => toHex(x, { size: 32 });
const targetKey = (t: Address) => (BigInt(t) << 96n) | (2n ** 96n - 1n);
const fnKey = (t: Address | bigint, sel: bigint) =>
  (BigInt(t) << 96n) | (sel << 64n);

/** A call into Roles: its calldata and the model's tokens. */
type Call = {
  data: Hex;
  tokens: string;
  exec?: boolean;
  /** for relayed executions: how it was signed */
  sig?: string;
};

describe("Core as a state machine, against Lean", () => {
  const connectionP = hasModel ? network.create() : undefined;
  after(async () => {
    await (await connectionP)?.close();
  });

  (hasModel ? it : it.skip)(
    `matches the model (${STEPS} top-level calls)`,
    { timeout: TIMEOUT },
    async () => {
      const connection = (await connectionP)!;
      const { viem } = connection;
      const publicClient = await viem.getPublicClient();
      const testClient = await viem.getTestClient();
      const wallets = await viem.getWalletClients();
      const accounts = Array.from({ length: 10 }, (_, i) =>
        mnemonicToAccount(MNEMONIC, { addressIndex: i }),
      );
      const { int, chance, pick, randHex } = makeGen(SEED);
      const model = startModel();
      const chainId = await publicClient.getChainId();

      // --- deployment -----------------------------------------------------
      const puppets: ContractOf<"AccessPuppet">[] = [];
      for (let i = 0; i < 5; i++)
        puppets.push(await viem.deployContract("AccessPuppet"));
      const [P0] = puppets;
      const avatar = await viem.deployContract("TestAvatar");
      await wallets[0].sendTransaction({
        to: avatar.address,
        value: 10n ** 20n,
      });
      const evaluator = await viem.deployContract("MockScriptedEvaluator", [
        true,
      ]);
      const roles = await createSetup(connection).deployRolesMod(
        P0.address,
        avatar.address,
        avatar.address,
        evaluator.address,
      );
      const script = await viem.deployContract("AccessScript", [roles.address]);
      const recorder = await viem.deployContract("MockRecorder");
      const unwrapper = await viem.deployContract("MultiSendUnwrapper");
      const [, E1, E2, E3, E4] = accounts;
      const signer1271 = await viem.deployContract("TestERC1271Signer", [
        E3.address,
      ]);
      const contracts = [
        ...puppets.map((p) => p.address),
        avatar.address,
        evaluator.address,
        script.address,
        recorder.address,
        unwrapper.address,
        signer1271.address,
        roles.address,
      ];
      assert.equal(
        await model.q(
          `init ${n(P0.address)} ${n(avatar.address)} ${n(avatar.address)} ${n(evaluator.address)} ${n(unwrapper.address)} ${contracts.length} ${contracts.map(n).join(" ")}`,
        ),
        "ok",
      );

      const R = recorder.address;
      const SC = script.address;
      const RANDOM_ADDR = getAddress(randHex(20));
      const NOCODE = getAddress("0x00000000000000000000000000000000000c0de0");
      const addrs: Address[] = [
        "0x0000000000000000000000000000000000000000",
        "0x0000000000000000000000000000000000000001",
        ...puppets.map((p) => p.address),
        E1.address,
        E2.address,
        E4.address,
        signer1271.address,
        R,
        SC,
        RANDOM_ADDR,
      ];
      const ROLES = [0n, 1n, 2n, 3n];
      const SELS = [0x11111111n, 0x22222222n];
      const TARGETS = [R, SC];
      const keys = [
        ...TARGETS.map(targetKey),
        ...TARGETS.flatMap((t) => SELS.map((s) => fnKey(t, s))),
        ...SELS.map((s) => fnKey(0n, s)),
      ];
      const BUFS: Hex[] = ["0x", "0x01", randHex(37), randHex(5)];
      const unwKeys = new Set<bigint>();
      const consumedPairs = new Map<string, [Address, Hex]>();

      // --- calls ------------------------------------------------------------
      const call = (functionName: string, args: unknown[]): Hex =>
        encodeFunctionData({
          abi: roles.abi,
          functionName,
          args,
        } as never);
      const anyRole = () =>
        chance(0.1) ? BigInt(randHex(32)) : pick([1n, 1n, 2n, 3n, 0n]);
      const anyAddr = () => pick(addrs);
      const member = () =>
        pick([
          E1.address,
          E2.address,
          signer1271.address,
          ...puppets.slice(1).map((p) => p.address),
        ]);

      function setter(): Call {
        const r = chance(0.7) ? pick([1n, 2n]) : anyRole();
        const t = pick([
          R,
          SC,
          R,
          SC,
          "0x0000000000000000000000000000000000000000" as Address,
        ]);
        const sel = chance(0.2) ? BigInt(randHex(4)) : pick(SELS);
        const buf = pick(BUFS);
        const opt = int(4);
        switch (int(24)) {
          case 22:
          case 23:
          case 0:
          case 1:
          case 2: {
            const m = chance(0.9) ? member() : anyAddr();
            const st = chance(0.8) ? 0n : BigInt(int(2_000_000_000));
            const en = chance(0.8) ? 0n : BigInt(int(2_000_000_000));
            const u = pick([0n, 1n, 2n, 3n]);
            return {
              data: call("grantRole", [m, b32(r), st, en, u]),
              tokens: `gr ${n(m)} ${r} ${st} ${en} ${u}`,
            };
          }
          case 3: {
            const m = member();
            return {
              data: call("revokeRole", [m, b32(r)]),
              tokens: `rv ${n(m)} ${r}`,
            };
          }
          case 4: {
            const m = member();
            const rs = Array.from({ length: int(3) }, () => anyRole());
            const bs = rs.map(() => chance(0.6));
            if (rs.length && chance(0.1)) bs.pop();
            return {
              data: call("assignRoles", [m, rs.map(b32), bs]),
              tokens: `as ${n(m)} ${rs.length} ${rs.join(" ")} ${bs.length} ${bs.map((b) => (b ? 1 : 0)).join(" ")}`,
            };
          }
          case 5: {
            const m = member();
            return {
              data: call("setDefaultRole", [m, b32(r)]),
              tokens: `dr ${n(m)} ${r}`,
            };
          }
          case 6:
          case 7:
            return {
              data: call("allowTarget", [b32(r), t, buf, opt]),
              tokens: `at ${r} ${n(t)} ${buf} ${opt}`,
            };
          case 8:
            return {
              data: call("scopeTarget", [b32(r), t]),
              tokens: `st ${r} ${n(t)}`,
            };
          case 9:
            return {
              data: call("revokeTarget", [b32(r), t]),
              tokens: `rt ${r} ${n(t)}`,
            };
          case 10:
          case 11:
            return {
              data: call("allowFunction", [
                b32(r),
                t,
                toHex(sel, { size: 4 }),
                buf,
                opt,
              ]),
              tokens: `af ${r} ${n(t)} ${sel} ${buf} ${opt}`,
            };
          case 12:
            return {
              data: call("allowFunctionGlobally", [
                b32(r),
                toHex(sel, { size: 4 }),
                buf,
              ]),
              tokens: `ag ${r} ${sel} ${buf}`,
            };
          case 13:
            return {
              data: call("revokeFunction", [
                b32(r),
                t,
                toHex(sel, { size: 4 }),
              ]),
              tokens: `rf ${r} ${n(t)} ${sel}`,
            };
          case 14:
            return {
              data: call("revokeFunctionGlobally", [
                b32(r),
                toHex(sel, { size: 4 }),
              ]),
              tokens: `rg ${r} ${sel}`,
            };
          case 15:
          case 16: {
            const k = BigInt(1 + int(3));
            const b = BigInt(int(400));
            const mx = pick([0n, BigInt(int(500))]);
            const rf = BigInt(int(100));
            const p = pick([0n, BigInt(1 + int(100))]);
            const ts = pick([0n, 0n, BigInt(int(2_000_000_000))]);
            return {
              data: call("setAllowance", [b32(k), b, mx, rf, p, ts]),
              tokens: `sa ${k} ${b} ${mx} ${rf} ${p} ${ts}`,
            };
          }
          case 17: {
            const k = BigInt(1 + int(3));
            const mx = pick([0n, BigInt(int(500))]);
            const rf = BigInt(int(100));
            const p = pick([0n, BigInt(1 + int(100))]);
            return {
              data: call("updateAllowance", [b32(k), mx, rf, p]),
              tokens: `ua ${k} ${mx} ${rf} ${p}`,
            };
          }
          case 18: {
            const a = pick([
              unwrapper.address,
              NOCODE,
              "0x0000000000000000000000000000000000000000" as Address,
            ]);
            // mostly elsewhere: a registered unwrapper on a target makes
            // every call with that selector go through it
            const ut = chance(0.3) ? t : RANDOM_ADDR;
            unwKeys.add(fnKey(ut, sel));
            return {
              data: call("setTransactionUnwrapper", [
                ut,
                toHex(sel, { size: 4 }),
                a,
              ]),
              tokens: `su ${n(ut)} ${sel} ${n(a)}`,
            };
          }
          case 19: {
            const kind = int(6);
            if (kind === 0) {
              const m = anyAddr();
              return { data: call("enableModule", [m]), tokens: `en ${n(m)}` };
            }
            if (kind === 1) {
              const p = anyAddr();
              const m = anyAddr();
              return {
                data: call("disableModule", [p, m]),
                tokens: `dis ${n(p)} ${n(m)}`,
              };
            }
            if (kind === 2) {
              const e = pick([
                evaluator.address,
                NOCODE,
                "0x0000000000000000000000000000000000000000" as Address,
              ]);
              return { data: call("setEvaluator", [e]), tokens: `sev ${n(e)}` };
            }
            if (kind === 3) {
              const a = anyAddr();
              return { data: call("setAvatar", [a]), tokens: `ava ${n(a)}` };
            }
            if (kind === 4)
              return {
                data: call("setTarget", [avatar.address]),
                tokens: `tgt ${n(avatar.address)}`,
              };
            const o = chance(0.5) ? P0.address : puppets[1].address;
            return {
              data: call("transferOwnership", [o]),
              tokens: `own ${n(o)}`,
            };
          }
          case 20:
            return {
              data: call("setUp", [
                encodeAbiParameters(
                  [
                    { type: "address" },
                    { type: "address" },
                    { type: "address" },
                    { type: "address" },
                  ],
                  [
                    P0.address,
                    avatar.address,
                    avatar.address,
                    evaluator.address,
                  ],
                ),
              ]),
              tokens: `setup ${n(P0.address)} ${n(avatar.address)} ${n(avatar.address)} ${n(evaluator.address)}`,
            };
          case 21: {
            const r2 = anyRole();
            return {
              data: call("renounceRole", [b32(r2)]),
              tokens: `rn ${r2}`,
            };
          }
          default:
            throw new Error("unreachable");
        }
      }

      const sigs: { digest: Hex; signer: Address }[] = [];
      function invalidate(): Call {
        const h =
          sigs.length && chance(0.7) ? pick(sigs).digest : (randHex(32) as Hex);
        return { data: call("invalidate", [h]), tokens: `inv ${h}` };
      }

      const execData = (): Hex => {
        if (chance(0.05)) return pick(["0x", randHex(1 + int(3))]) as Hex;
        const d4 = chance(0.1) ? 0xf0 + int(16) : int(0xf0);
        return concat([
          toHex(pick(SELS), { size: 4 }),
          toHex(d4, { size: 1 }),
          ...(chance(0.7)
            ? [
                toHex(chance(0.8) ? int(24) : int(256), { size: 1 }),
                randHex(int(4)) as Hex,
              ]
            : []),
        ]);
      };

      /** Signature oracle tokens, read on chain for `digest`. */
      async function oracle(digest: Hex, sig: Hex): Promise<string> {
        let v = 0n,
          r = 0n,
          s = 0n,
          ecr = 0n;
        if (size(sig) === 65) {
          r = BigInt(slice(sig, 0, 32));
          s = BigInt(slice(sig, 32, 64));
          v = BigInt(slice(sig, 64, 65));
          const { data } = await publicClient.call({
            to: "0x0000000000000000000000000000000000000001",
            data: concat([digest, pad(toHex(v)), b32(r), b32(s)]),
          });
          ecr = data && size(data) === 32 ? BigInt(data) : 0n;
        }
        let signer = 0n;
        let rest: Hex = "0x";
        let ok = false;
        if (size(sig) >= 20) {
          signer = BigInt(slice(sig, 0, 20));
          rest = size(sig) > 20 ? slice(sig, 20) : "0x";
          const code = await publicClient.getCode({
            address: getAddress(slice(sig, 0, 20)),
          });
          if (code && code !== "0x") {
            try {
              const { data } = await publicClient.call({
                to: getAddress(slice(sig, 0, 20)),
                data: encodeFunctionData({
                  abi: parseAbi([
                    "function isValidSignature(bytes32,bytes) view returns (bytes4)",
                  ]),
                  functionName: "isValidSignature",
                  args: [digest, rest],
                }),
              });
              ok =
                !!data && size(data) >= 4 && slice(data, 0, 4) === "0x1626ba7e";
            } catch {
              ok = false;
            }
          }
        }
        return `${digest} ${v} ${r} ${s} ${ecr} ${signer} ${rest} ${ok ? 1 : 0}`;
      }

      const submitted: { rt: RoleTx; sig: Hex }[] = [];
      async function signed(T: bigint): Promise<Call> {
        let rt: RoleTx;
        let sig: Hex;
        let how: string;
        if (submitted.length && chance(0.25)) {
          ({ rt, sig } = pick(submitted));
          how = "replay";
          if (chance(0.3) && size(sig) === 65) {
            how = "twin";
            // the high-s twin of a submitted signature
            const s = SECP_N - BigInt(slice(sig, 32, 64));
            const v = Number(slice(sig, 64, 65)) === 27 ? 28 : 27;
            sig = concat([slice(sig, 0, 32), b32(s), toHex(v, { size: 1 })]);
          }
        } else {
          const who = int(4);
          const module =
            who === 0
              ? E1.address
              : who === 1
                ? E2.address
                : who === 2
                  ? signer1271.address
                  : E4.address;
          rt = {
            to: chance(0.3) ? R : SC,
            value: BigInt(int(2)),
            data: execData(),
            operation: chance(0.9) ? 0 : 1,
            roleKey: b32(chance(0.85) ? pick([1n, 2n]) : anyRole()),
            module: chance(0.9) ? module : member(),
            salt: b32(BigInt(int(4))),
            deadline: chance(0.85) ? pick([MAX64, T + 1000n]) : T - 1n,
          };
          const digest = hashTypedData({
            domain: { chainId, verifyingContract: roles.address },
            types: ROLE_TX_TYPES,
            primaryType: "RoleTx",
            message: rt,
          });
          const key = who === 0 ? E1 : who === 1 ? E2 : who === 2 ? E3 : E4;
          const ecdsa = await key.sign({ hash: digest });
          if (who === 2) {
            sig = concat([signer1271.address, ecdsa]);
            how = "erc1271";
          } else if (chance(0.08)) {
            sig = randHex(65) as Hex;
            how = "garbage";
          } else if (chance(0.05)) {
            sig = randHex(int(20)) as Hex;
            how = "short";
          } else {
            sig = ecdsa;
            how = who === 3 ? "nonModule" : "ecdsa";
          }
          submitted.push({ rt, sig });
        }
        const digest = hashTypedData({
          domain: { chainId, verifyingContract: roles.address },
          types: ROLE_TX_TYPES,
          primaryType: "RoleTx",
          message: rt,
        });
        for (const s of [
          E1.address,
          E2.address,
          signer1271.address,
          E4.address,
          rt.module,
        ])
          consumedPairs.set(`${s}:${digest}`, [s, digest]);
        sigs.push({ digest, signer: rt.module });
        return {
          data: call("execTransactionWithRoleSigned", [rt, sig]),
          tokens: `xs ${n(rt.to)} ${rt.value} ${rt.data} ${rt.operation} ${n(rt.roleKey)} ${n(rt.module)} ${n(rt.salt)} ${rt.deadline} ${sig} ${await oracle(digest, sig)}`,
          exec: true,
          sig: how,
        };
      }

      function direct(): Call {
        const to = chance(0.3) ? R : SC;
        const value = BigInt(int(2));
        const data = execData();
        const op = chance(0.9) ? 0 : 1;
        if (chance(0.5)) {
          const fn = chance(0.5)
            ? "execTransactionFromModule"
            : "execTransactionFromModuleReturnData";
          return {
            data: call(fn, [to, value, data, op]),
            tokens: `xm ${n(to)} ${value} ${data} ${op}`,
            exec: true,
          };
        }
        const r = chance(0.85) ? pick([1n, 2n]) : anyRole();
        return {
          data: call("execTransactionWithRole", [to, value, data, op, b32(r)]),
          tokens: `xr ${n(to)} ${value} ${data} ${op} ${r}`,
          exec: true,
        };
      }

      // --- sending ----------------------------------------------------------
      let T = BigInt((await publicClient.getBlock()).timestamp) + 10n;
      const gasPrice = (await publicClient.getGasPrice()) * 4n;
      async function send(
        from: (typeof accounts)[number],
        to: Address,
        data: Hex,
      ) {
        T += BigInt(1 + int(chance(0.1) ? 500 : 30));
        await testClient.setNextBlockTimestamp({ timestamp: T });
        const nonce = await publicClient.getTransactionCount({
          address: from.address,
          blockTag: "pending",
        });
        const raw = await from.signTransaction({
          to,
          data,
          nonce,
          gas: 15_000_000n,
          gasPrice,
          chainId,
          type: "legacy",
        });
        const hash = (await publicClient.request({
          method: "eth_sendRawTransaction",
          params: [raw],
        } as never)) as Hex;
        const rc = await publicClient.waitForTransactionReceipt({ hash });
        assert.equal(rc.blockNumber > 0n, true);
        const block = await publicClient.getBlock({
          blockNumber: rc.blockNumber,
        });
        assert.equal(block.timestamp, T);
        return rc.status === "success";
      }

      // --- comparison -------------------------------------------------------
      const mapSlot = (key: Hex, slot: bigint) =>
        BigInt(
          keccak256(
            encodeAbiParameters(
              [{ type: "bytes32" }, { type: "uint256" }],
              [key, slot],
            ),
          ),
        );
      const word = async (slot: bigint) =>
        BigInt(
          (await publicClient.getStorageAt({
            address: roles.address,
            slot: b32(slot),
          })) ?? 0,
        );
      const roleBase = (r: bigint) => mapSlot(b32(r), 5n);

      async function compare(step: number) {
        const diffs: string[] = [];
        const check = async (what: string, chain: Promise<string> | string) => {
          const [m, c] = await Promise.all([model.q(`q ${what}`), chain]);
          if (process.env.ACCESS_DEBUG) console.log(what, m, c);
          if (m !== c) diffs.push(`${what}: chain ${c}, Lean ${m}`);
        };
        // thunks, run a few at a time: anvil refuses too many connections
        const jobs: (() => Promise<void>)[] = [];
        jobs.push(() => check("owner", roles.read.owner().then(n)));
        jobs.push(() => check("avatar", roles.read.avatar().then(n)));
        jobs.push(() => check("target", roles.read.target().then(n)));
        jobs.push(() => check("evaluator", roles.read.evaluator().then(n)));
        jobs.push(() =>
          check(
            "init",
            word(0n).then((w) => n(w & 0xffn)),
          ),
        );
        for (const a of addrs)
          jobs.push(() =>
            check(`mod ${n(a)}`, word(mapSlot(pad(a), 4n)).then(n)),
          );
        const rolesUsed = [...ROLES];
        for (const r of rolesUsed) {
          const base = roleBase(r);
          for (const a of addrs)
            jobs.push(() =>
              check(`mem ${r} ${n(a)}`, word(mapSlot(pad(a), base)).then(n)),
            );
          for (const t of TARGETS)
            jobs.push(() =>
              check(
                `clr ${r} ${n(t)}`,
                word(mapSlot(pad(t), base + 1n)).then((w) => n(w & 0xffn)),
              ),
            );
          for (const k of keys)
            jobs.push(async () => {
              const sc = await word(mapSlot(b32(k), base + 2n));
              await check(`sc ${r} ${k}`, n(sc));
              if (sc !== 0n) {
                const ptr = sc & (2n ** 160n - 1n);
                const code =
                  (await publicClient.getCode({
                    address: getAddress(toHex(ptr, { size: 20 })),
                  })) ?? "0x";
                await check(`code ${ptr}`, code.toLowerCase());
              }
            });
        }
        for (const k of [1n, 2n, 3n])
          jobs.push(() =>
            check(
              `alw ${k}`,
              roles.read
                .allowances([b32(k)])
                .then((a) => (a as readonly bigint[]).map(n).join(" ")),
            ),
          );
        for (const k of unwKeys)
          jobs.push(() =>
            check(`unw ${k}`, roles.read.unwrappers([b32(k)]).then(n)),
          );
        for (const a of addrs)
          jobs.push(() =>
            check(`def ${n(a)}`, roles.read.defaultRoles([a]).then(n)),
          );
        for (const [s, h] of consumedPairs.values())
          jobs.push(() =>
            check(
              `cons ${n(s)} ${h}`,
              roles.read.consumed([s, h]).then((b) => (b ? "1" : "0")),
            ),
          );
        for (let i = 0; i < jobs.length; i += 16)
          await Promise.all(jobs.slice(i, i + 16).map((j) => j()));
        return diffs.map((d) => `step ${step}: ${d}`);
      }

      // --- the run ----------------------------------------------------------
      const failures: string[] = [];
      const tally = {
        committed: 0,
        reverted: 0,
        executions: 0,
        executed: 0,
        inner: 0,
        innerExec: 0,
        innerCommitted: 0,
        ownerSteps: 0,
        nonOwnerRefused: 0,
        relayed: {} as Record<string, [number, number]>,
      };
      const ownerOf = async () =>
        getAddress(toHex(BigInt(await model.q("q owner")), { size: 20 }));
      const puppetAt = (a: Address) => puppets.find((p) => p.address === a)!;

      // a starting configuration, by the owner, through the same comparison
      const preamble: Call[] = [];
      for (const m of [
        E1.address,
        E2.address,
        signer1271.address,
        ...puppets.slice(1).map((p) => p.address),
      ]) {
        for (const r of [1n, 2n]) {
          const u = pick([0n, 0n, 5n]);
          preamble.push({
            data: call("grantRole", [m, b32(r), 0n, 0n, u]),
            tokens: `gr ${n(m)} ${r} 0 0 ${u}`,
          });
        }
        const r = pick([1n, 2n]);
        preamble.push({
          data: call("setDefaultRole", [m, b32(r)]),
          tokens: `dr ${n(m)} ${r}`,
        });
      }
      for (const r of [1n, 2n])
        for (const t of TARGETS)
          preamble.push({
            data: call("allowTarget", [b32(r), t, "0x", 3]),
            tokens: `at ${r} ${n(t)} 0x 3`,
          });
      for (const k of [1n, 2n, 3n])
        preamble.push({
          data: call("setAllowance", [b32(k), 300n, 0n, 20n, 50n, 0n]),
          tokens: `sa ${k} 300 0 20 50 0`,
        });

      for (let step = 0; step < STEPS + preamble.length; step++) {
        const owner = await ownerOf();
        const kind = step < preamble.length ? -1 : int(10);
        let c: Call;
        let sender: Address;
        let via: Address | undefined; // the puppet that forwards it
        let inner: { puppet: Address; c: Call }[] = [];
        let failAfter = false;
        if (kind === -1) {
          c = preamble[step];
          sender = owner;
          via = owner;
        } else if (kind <= 2) {
          // a setter, by the owner or anyone
          c = chance(0.15) ? invalidate() : setter();
          const p = chance(0.7)
            ? owner
            : chance(0.7)
              ? pick(puppets).address
              : E4.address;
          if (puppets.some((x) => x.address === p)) {
            via = p;
            sender = p;
          } else {
            sender = E4.address;
          }
        } else if (kind <= 4) {
          c = await signed(T);
          sender = chance(0.5) ? E4.address : pick(puppets).address;
          if (sender !== E4.address) via = sender;
        } else {
          c = direct();
          const who = pick([
            E1.address,
            E2.address,
            ...puppets.slice(1).map((p) => p.address),
          ]);
          sender = who;
          if (puppets.some((x) => x.address === who)) via = who;
        }
        // what the avatar's call does
        let innerTokens = "";
        let ok = true;
        if (c.exec) {
          const to = c.tokens.split(" ")[1];
          const op = Number(c.tokens.split(" ")[4]);
          if (to === n(SC) && op === 0) {
            inner = Array.from({ length: 1 + int(4) }, () => {
              const p = pick(puppets).address;
              const k = int(5);
              const ic: Call =
                k === 0
                  ? setter()
                  : k === 1
                    ? invalidate()
                    : k === 2
                      ? (() => {
                          const r = anyRole();
                          return {
                            data: call("renounceRole", [b32(r)]),
                            tokens: `rn ${r}`,
                          };
                        })()
                      : (() => {
                          const r = anyRole();
                          const d = execData();
                          return {
                            data: call("execTransactionWithRole", [
                              R,
                              0n,
                              d,
                              0,
                              b32(r),
                            ]),
                            tokens: `xr ${n(R)} 0 ${d} 0 ${r}`,
                            exec: true,
                          };
                        })();
              return { puppet: p, c: ic };
            });
            failAfter = chance(0.1);
            ok = !failAfter;
            await send(
              E4,
              SC,
              encodeFunctionData({
                abi: script.abi,
                functionName: "load",
                args: [
                  inner.map((x) => ({ puppet: x.puppet, data: x.c.data })),
                  failAfter,
                ],
              }),
            );
          }
          innerTokens = ` ${inner.length}${inner
            .map(
              (x) => ` ${n(x.puppet)} ${x.c.tokens}${x.c.exec ? " 0 1" : ""}`,
            )
            .join("")} ${ok ? 1 : 0}`;
        }
        if (c.tokens.startsWith("inv ")) {
          const h = c.tokens.split(" ")[1] as Hex;
          consumedPairs.set(`${sender}:${h}`, [sender, h]);
        }
        for (const x of inner)
          if (x.c.tokens.startsWith("inv ")) {
            const h = x.c.tokens.split(" ")[1] as Hex;
            consumedPairs.set(`${x.puppet}:${h}`, [x.puppet, h]);
          }
        const from = via ? E4 : accounts.find((a) => a.address === sender)!;
        const data = via
          ? encodeFunctionData({
              abi: puppetAt(via).abi,
              functionName: "forward",
              args: [roles.address, c.data],
            })
          : c.data;
        const chainOk = await send(from, via ?? roles.address, data);
        const want = await model.q(
          `act ${T} ${chainId} ${n(roles.address)} ${n(sender)} ${c.tokens}${innerTokens}`,
        );
        if (want === "bad-input")
          throw new Error(`bad input: ${c.tokens}${innerTokens}`);
        const modelOk = want.startsWith("ok");
        if (modelOk !== chainOk)
          failures.push(
            `step ${step}: ${c.tokens.slice(0, 60)} chain ${chainOk ? "ok" : "revert"}, Lean ${want}`,
          );
        if (chainOk) tally.committed++;
        else tally.reverted++;
        if (c.sig) {
          const t = (tally.relayed[c.sig] ??= [0, 0]);
          t[chainOk ? 0 : 1]++;
        }
        if (c.exec) {
          tally.executions++;
          if (chainOk && want.includes("B")) tally.executed++;
          // the model's steps: one execution, and between its `begin` and
          // `finish` one step per inner call that committed on chain
          const labels = modelOk
            ? want
                .slice(3)
                .split(",")
                .filter((l) => l)
            : [];
          const begins = labels.filter((l) => l.startsWith("B")).length;
          if (chainOk && begins !== 1)
            failures.push(
              `step ${step}: ${begins} executions in Lean's steps ${want}`,
            );
          if (chainOk && ok && inner.length) {
            tally.inner += inner.length;
            const results = await Promise.all(
              inner.map((_, i) => script.read.results([BigInt(i)])),
            );
            inner.forEach((x, i) => {
              if (x.c.exec) {
                tally.innerExec++;
                if (results[i])
                  failures.push(`step ${step}: a nested execution committed`);
              }
              if (results[i]) tally.innerCommitted++;
            });
            const committed = results.filter((r) => r).length;
            if (labels.length - 2 !== committed)
              failures.push(
                `step ${step}: ${committed} inner calls committed on chain, Lean's steps ${want}`,
              );
          }
        } else if (
          c.tokens.split(" ")[0] !== "inv" &&
          c.tokens.split(" ")[0] !== "rn"
        ) {
          if (sender === owner) tally.ownerSteps++;
          else if (!chainOk) tally.nonOwnerRefused++;
        }
        failures.push(...(await compare(step)));
        if (failures.length > 5) break;
      }
      model.kill();
      console.log(`      ${STEPS} calls: ${JSON.stringify(tally)}`);
      assert.deepEqual(failures.slice(0, 5), []);
      assert.ok(tally.executed > 0 && tally.innerExec > 0);
    },
  );

  (hasModel ? it : it.skip)(
    "signature edge cases, against the model",
    { timeout: TIMEOUT },
    async () => {
      const connection = (await connectionP)!;
      const { viem } = connection;
      const publicClient = await viem.getPublicClient();
      const testClient = await viem.getTestClient();
      const wallets = await viem.getWalletClients();
      const accounts = Array.from({ length: 10 }, (_, i) =>
        mnemonicToAccount(MNEMONIC, { addressIndex: i }),
      );
      const [owner, E1, , , E4] = accounts;
      const chainId = await publicClient.getChainId();
      const model = startModel();

      const avatar = await viem.deployContract("TestAvatar");
      const evaluator = await viem.deployContract("MockScriptedEvaluator", [
        true,
      ]);
      const roles = await createSetup(connection).deployRolesMod(
        owner.address,
        avatar.address,
        avatar.address,
        evaluator.address,
      );
      const recorder = await viem.deployContract("MockRecorder");
      const approver = await viem.deployContract("AccessApproveAll");
      const contracts = [
        avatar.address,
        evaluator.address,
        recorder.address,
        approver.address,
        roles.address,
      ];
      assert.equal(
        await model.q(
          `init ${n(owner.address)} ${n(avatar.address)} ${n(avatar.address)} ${n(evaluator.address)} 0 ${contracts.length} ${contracts.map(n).join(" ")}`,
        ),
        "ok",
      );
      void wallets;

      let T = BigInt((await publicClient.getBlock()).timestamp) + 10n;
      const gasPrice = (await publicClient.getGasPrice()) * 4n;
      const call = (functionName: string, args: unknown[]): Hex =>
        encodeFunctionData({ abi: roles.abi, functionName, args } as never);
      /** Sends `data` to Roles from `from` and gives the model the same call. */
      async function both(
        from: (typeof accounts)[number],
        data: Hex,
        tokens: string,
      ) {
        T += 1n;
        await testClient.setNextBlockTimestamp({ timestamp: T });
        const nonce = await publicClient.getTransactionCount({
          address: from.address,
          blockTag: "pending",
        });
        const raw = await from.signTransaction({
          to: roles.address,
          data,
          nonce,
          gas: 15_000_000n,
          gasPrice,
          chainId,
          type: "legacy",
        });
        const hash = (await publicClient.request({
          method: "eth_sendRawTransaction",
          params: [raw],
        } as never)) as Hex;
        const chain =
          (await publicClient.waitForTransactionReceipt({ hash })).status ===
          "success";
        const want = await model.q(
          `act ${T} ${chainId} ${n(roles.address)} ${n(from.address)} ${tokens}`,
        );
        assert.equal(
          want.startsWith("ok"),
          chain,
          `${tokens}: chain ${chain}, Lean ${want}`,
        );
        return chain;
      }
      async function ecrecover(digest: Hex, sig: Hex) {
        const { data } = await publicClient.call({
          to: "0x0000000000000000000000000000000000000001",
          data: concat([
            digest,
            pad(slice(sig, 64, 65)),
            slice(sig, 0, 32),
            slice(sig, 32, 64),
          ]),
        });
        return data && size(data) === 32 ? BigInt(data) : 0n;
      }
      /** A relayed execution of `rt` with `sig`, by E4, on chain and in the model. */
      async function relay(rt: RoleTx, sig: Hex) {
        const digest = hashTypedData({
          domain: { chainId, verifyingContract: roles.address },
          types: ROLE_TX_TYPES,
          primaryType: "RoleTx",
          message: rt,
        });
        const v = size(sig) === 65 ? BigInt(slice(sig, 64, 65)) : 0n;
        const r = size(sig) === 65 ? BigInt(slice(sig, 0, 32)) : 0n;
        const s = size(sig) === 65 ? BigInt(slice(sig, 32, 64)) : 0n;
        const ecr = size(sig) === 65 ? await ecrecover(digest, sig) : 0n;
        const signer20 = getAddress(slice(sig, 0, 20));
        const code = await publicClient.getCode({ address: signer20 });
        const ok1271 = signer20 === approver.address && !!code;
        const tokens = `xs ${n(rt.to)} ${rt.value} ${rt.data} ${rt.operation} ${n(rt.roleKey)} ${n(rt.module)} ${n(rt.salt)} ${rt.deadline} ${sig} ${digest} ${v} ${r} ${s} ${ecr} ${n(signer20)} ${slice(sig, 20)} ${ok1271 ? 1 : 0} 0 1`;
        const ok = await both(
          E4,
          call("execTransactionWithRoleSigned", [rt, sig]),
          tokens,
        );
        assert.equal(
          await model.q(`q cons ${n(rt.module)} ${digest}`),
          (await roles.read.consumed([rt.module, digest])) ? "1" : "0",
        );
        return { ok, digest, ecr };
      }

      const R1 = b32(1n);
      for (const m of [E1.address, approver.address])
        await both(
          owner,
          call("grantRole", [m, R1, 0n, 0n, 0n]),
          `gr ${n(m)} 1 0 0 0`,
        );
      await both(
        owner,
        call("allowTarget", [R1, recorder.address, "0x", 0]),
        `at 1 ${n(recorder.address)} 0x 0`,
      );
      const rtOf = (module: Address, salt: bigint): RoleTx => ({
        to: recorder.address,
        value: 0n,
        data: "0x12345678aa",
        operation: 0,
        roleKey: R1,
        module,
        salt: b32(salt),
        deadline: MAX64,
      });

      // A: the high-s twin of a fresh ECDSA signature executes; then the
      // original is refused (the digest is consumed, whatever the signature)
      const rtA = rtOf(E1.address, 1n);
      const dA = hashTypedData({
        domain: { chainId, verifyingContract: roles.address },
        types: ROLE_TX_TYPES,
        primaryType: "RoleTx",
        message: rtA,
      });
      const sigA = await E1.sign({ hash: dA });
      const twin = concat([
        slice(sigA, 0, 32),
        b32(SECP_N - BigInt(slice(sigA, 32, 64))),
        toHex(Number(slice(sigA, 64, 65)) === 27 ? 28 : 27, { size: 1 }),
      ]);
      assert.equal((await relay(rtA, twin)).ok, true, "high-s twin executes");
      assert.equal(
        (await relay(rtA, sigA)).ok,
        false,
        "original refused after the twin",
      );

      // B: v as 0/1 (not normalized): ecrecover fails, the 1271 path takes
      // r's first 20 bytes as the signer, which has no code: refused
      const rtB = rtOf(E1.address, 2n);
      const dB = hashTypedData({
        domain: { chainId, verifyingContract: roles.address },
        types: ROLE_TX_TYPES,
        primaryType: "RoleTx",
        message: rtB,
      });
      const sigB = await E1.sign({ hash: dB });
      const sigB01 = concat([
        slice(sigB, 0, 64),
        toHex(Number(slice(sigB, 64, 65)) - 27, { size: 1 }),
      ]);
      assert.equal((await relay(rtB, sigB01)).ok, false, "v in {0, 1} refused");
      assert.equal((await relay(rtB, sigB)).ok, true);

      // C: an ERC-1271 module approves through its own isValidSignature
      // (here: anything), with any payload length except one: 45 bytes
      // (65 in all) is tried as ECDSA first, and when ecrecover returns an
      // address that address is the signer
      const rtC = rtOf(approver.address, 3n);
      assert.equal(
        (await relay(rtC, concat([approver.address, "0x00"]))).ok,
        true,
        "1271 approval",
      );
      const rtD = rtOf(approver.address, 4n);
      const dD = hashTypedData({
        domain: { chainId, verifyingContract: roles.address },
        types: ROLE_TX_TYPES,
        primaryType: "RoleTx",
        message: rtD,
      });
      let shadow: Hex | undefined;
      for (let i = 0; i < 64 && !shadow; i++) {
        const cand = concat([
          approver.address,
          pad(toHex(i + 1), { size: 12 }),
          b32(BigInt(i + 7)),
          "0x1b",
        ]);
        if ((await ecrecover(dD, cand)) !== 0n) shadow = cand;
      }
      assert.ok(
        shadow,
        "found a 65-byte 1271 signature that ecrecover accepts",
      );
      const resD = await relay(rtD, shadow!);
      assert.equal(
        resD.ok,
        false,
        "a 65-byte contract signature that ecrecover accepts is refused",
      );
      console.log(
        `      shadowed 1271 signature ${shadow} recovers ${toHex(resD.ecr, { size: 20 })}`,
      );
      model.kill();
    },
  );
});
