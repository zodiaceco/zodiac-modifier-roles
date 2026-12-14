/**
 * Differential test of the MultiSend proof (formal/MultiSend).
 *
 * Random batches, valid and mutated (operation 2+, trailing bytes, wrong
 * data lengths, a zero destination, header edits, empty batches, calldata shorter than a
 * selector, random byte flips):
 *
 * 1. `MultiSendUnwrapper.unwrap` returns what the Lean transcription
 *    returns, entries or revert.
 * 2. The calls `MultiSend.multiSend` makes, delegatecalled like a Safe does
 *    (`MockDelegator`, calls recorded by `MockRecorder`), are what the Lean
 *    transcription of its loop executes.
 * 3. When the unwrapper accepts, MultiSend executes exactly the unwrapped
 *    entries with their calldata slices (`MultiSend.unwrap_exec`).
 * 4. Through a Roles Modifier with the unwrapper registered: the
 *    transactions Core checks (recorded by `MockScriptedEvaluator`, settled
 *    as `ConsumeAllowance` events) are `MultiSend.checks`, and the avatar's
 *    delegatecall to MultiSend then executes exactly them
 *    (`MultiSend.checks_exec`), on chain.
 *
 * Needs the Lean driver (`cd formal && lake build multisend-model`).
 * `MULTISEND_CASES`, `MULTISEND_SEED`.
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  bytesToHex,
  concat,
  encodeAbiParameters,
  encodeFunctionData,
  encodePacked,
  getAddress,
  hexToBytes,
  isAddressEqual,
  keccak256,
  parseAbi,
  parseEventLogs,
  toFunctionSelector,
  toHex,
  zeroAddress,
  type Address,
  type Hex,
  type Log,
} from "viem";

import { network, type ContractOf } from "../network.ts";
import { createSetup } from "../setup.ts";
import { hasLean, lean, makeGen } from "./lean-driver.ts";

const CASES = Number(process.env.MULTISEND_CASES ?? 400);
const SEED = Number(process.env.MULTISEND_SEED ?? 1);

// generous: the fuzz runs many transactions
const TIMEOUT = 3_600_000;

const connection = hasLean ? await network.create() : undefined;
const msAbi = parseAbi(["function multiSend(bytes transactions)"]);

type Tx = { op: number; to: Address; value: bigint; data: Hex };

const fmtEntry = (
  op: number | bigint,
  to: bigint,
  value: bigint,
  data: string,
) => `${op}:${to}:${value}:${data.toLowerCase()}`;

/** The record `MockScriptedEvaluator` appends for a transaction. */
const recordKey = (op: number, to: bigint, value: bigint, data: Hex) =>
  keccak256(
    encodeAbiParameters(
      [
        { type: "address" },
        { type: "uint256" },
        { type: "bytes32" },
        { type: "uint8" },
      ],
      [getAddress(toHex(to, { size: 20 })), value, keccak256(data), op],
    ),
  );

describe("MultiSend: unwrapper, MultiSend, Core and Lean", () => {
  after(async () => {
    await connection?.close();
  });

  (hasLean ? it : it.skip)(
    `Core checks exactly what MultiSend executes (${CASES} batches)`,
    { timeout: TIMEOUT },
    async () => {
      const { viem } = connection!;
      const { int, chance, pick, randHex } = makeGen(SEED);
      const publicClient = await viem.getPublicClient();
      const [owner, member] = await viem.getWalletClients();

      const unwrapper = await viem.deployContract("MultiSendUnwrapper");
      const multiSend = await viem.deployContract("MultiSend");
      const recorders: ContractOf<"MockRecorder">[] = [];
      for (let i = 0; i < 3; i++)
        recorders.push(await viem.deployContract("MockRecorder"));
      const recorderAddrs = recorders.map((r) => r.address);
      const recorderSet = new Set(recorderAddrs.map((a) => BigInt(a)));
      const delegator = await viem.deployContract("MockDelegator");
      await owner.sendTransaction({ to: delegator.address, value: 10n ** 18n });

      // a Roles Modifier on a TestAvatar, with the recording evaluator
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
      const roleKey = toHex(1n, { size: 32 });
      await roles.write.grantRole([
        member.account.address,
        roleKey,
        0n,
        0n,
        0n,
      ]);
      await roles.write.setDefaultRole([member.account.address, roleKey]);
      for (const r of recorderAddrs) {
        await roles.write.allowTarget([roleKey, r, "0x", 3]);
      }
      await roles.write.setTransactionUnwrapper([
        multiSend.address,
        toFunctionSelector("multiSend(bytes)"),
        unwrapper.address,
      ]);

      const encodeTx = (t: Tx) =>
        encodePacked(
          ["uint8", "address", "uint256", "uint256", "bytes"],
          [t.op, t.to, t.value, BigInt(hexToBytes(t.data).length), t.data],
        );
      const randTx = (): Tx => ({
        op: int(2),
        to: pick(recorderAddrs),
        value: BigInt(int(4)),
        data: randHex(int(70)),
      });

      /** A random batch's calldata and what was done to it. */
      const randCase = (): { data: Hex; what: string } => {
        const txs = Array.from({ length: 1 + int(4) }, randTx);
        let batch = hexToBytes(concat(txs.map(encodeTx)));
        let what = "valid";
        const m = int(12);
        if (m === 0) {
          // an operation other than call / delegatecall
          const t = txs[int(txs.length)];
          t.op = chance(0.5) ? 2 : 2 + int(254); // the boundary, half the time
          batch = hexToBytes(concat(txs.map(encodeTx)));
          what = "operation";
        } else if (m === 1) {
          batch = hexToBytes(
            concat([bytesToHex(batch), randHex(1 + int(100))]),
          );
          what = "trailing bytes";
        } else if (m === 2) {
          // one entry's data length off by some bytes
          const k = int(txs.length);
          const at =
            txs
              .slice(0, k)
              .reduce((s, t) => s + 85 + hexToBytes(t.data).length, 0) + 53;
          const len =
            BigInt(hexToBytes(txs[k].data).length) +
            BigInt(int(2) ? 1 + int(40) : -(1 + int(40)));
          if (len >= 0n) batch.set(hexToBytes(toHex(len, { size: 32 })), at);
          what = "data length";
        } else if (m === 3) {
          batch = new Uint8Array();
          what = "empty";
        } else if (m === 11) {
          // rejected: MultiSend 1.5.0 sends it to the Safe itself
          txs[int(txs.length)].to = zeroAddress;
          batch = hexToBytes(concat(txs.map(encodeTx)));
          what = "zero destination";
        }
        let data = hexToBytes(
          encodeFunctionData({
            abi: msAbi,
            functionName: "multiSend",
            args: [bytesToHex(batch)],
          }),
        );
        if (m === 4) {
          data = data.slice();
          data[4 + 31] = pick([0x00, 0x40, 0x21]); // offset word
          what = "offset";
        } else if (m === 5) {
          data = data.slice();
          data[36 + 31] ^= 1 + int(255); // length word
          what = "length word";
        } else if (m === 6) {
          data = chance(0.5)
            ? data.slice(0, data.length - 1 - int(31))
            : hexToBytes(concat([bytesToHex(data), randHex(1 + int(40))]));
          what = "calldata size";
        } else if (m === 7) {
          // non-zero padding after the batch
          data = data.slice();
          if (68 + batch.length < data.length)
            data[data.length - 1] = 1 + int(255);
          what = "padding";
        } else if (m === 8) {
          data = data.slice();
          const i = int(data.length);
          data[i] ^= 1 + int(255);
          what = `byte ${i}`;
        } else if (m === 9) {
          // shorter than a selector: never unwrapped
          data = data.slice(0, int(4));
          what = "short";
        }
        return { data: bytesToHex(data), what };
      };

      const cases = Array.from({ length: CASES }, randCase);
      const ms = BigInt(multiSend.address);
      const out = lean(
        cases.flatMap((c) => [
          `uw ${c.data}`,
          `ms 0 ${c.data}`,
          `ck ${ms} ${ms} 0 1 ${c.data}`,
        ]),
      );

      const failures: string[] = [];
      let accepted = 0;
      let executed = 0;
      let skipped = 0;
      let throughRoles = 0;
      const overspends = (entries: string) =>
        entries !== "revert" &&
        entries !== "-" &&
        entries.split(";").some((s) => {
          const [op, , value] = s.split(":");
          return op === "0" && BigInt(value) > 10n ** 17n;
        });
      const recordedCalls = (logs: Log[], context: Address) =>
        parseEventLogs({ abi: recorders[0].abi, eventName: "Called", logs })
          .map((e) => {
            const op = isAddressEqual(e.args.context, context) ? 1 : 0;
            return fmtEntry(
              op,
              BigInt(e.args.self),
              op ? 0n : e.args.value,
              e.args.data,
            );
          })
          .join(";") || "-";
      // calls to addresses other than the recorders leave no log
      const recorderView = (entries: string) =>
        entries
          .split(";")
          .map((s) => s.split(":"))
          .filter(([, to]) => recorderSet.has(BigInt(to)))
          .map(([op, to, value, d]) =>
            fmtEntry(
              Number(op),
              BigInt(to),
              op === "1" ? 0n : BigInt(value),
              d,
            ),
          )
          .join(";") || "-";

      for (let k = 0; k < cases.length; k++) {
        const { data, what } = cases[k];
        const [leanUw, leanMs, leanCk] = out.slice(3 * k, 3 * k + 3);

        // 1. the unwrapper
        let sol: string;
        try {
          const us = await unwrapper.read.unwrap([zeroAddress, 0n, data, 1]);
          sol = us
            .map(
              (u) =>
                `${u.operation}:${BigInt(u.to)}:${u.value}:${u.dataLocation}:${u.dataSize}`,
            )
            .join(";");
        } catch {
          sol = "revert";
        }
        if (sol !== leanUw)
          failures.push(
            `unwrap (${what}): contract ${sol}, Lean ${leanUw}: ${data}`,
          );

        // 2. what MultiSend executes
        if (leanMs === "decode" || leanMs === "junk") {
          skipped++;
        } else {
          let got: string;
          try {
            const hash = await delegator.write.run([multiSend.address, data]);
            const rc = await publicClient.waitForTransactionReceipt({ hash });
            got = recordedCalls(rc.logs, delegator.address);
          } catch {
            got = "revert";
          }
          const want =
            leanMs === "revert" || leanMs === "-"
              ? leanMs
              : recorderView(leanMs);
          // a call sending more than the delegator holds fails, and MultiSend
          // reverts (the model leaves failing calls out: they only remove
          // executions)
          if (got === "revert" && overspends(leanMs)) skipped++;
          else if (got !== want)
            failures.push(
              `multiSend (${what}): EVM ${got}, Lean ${want}: ${data}`,
            );
          else executed++;
        }

        // 3. accepted batches: MultiSend executes the unwrapped entries
        if (leanUw !== "revert") {
          accepted++;
          const bytes = hexToBytes(data);
          const viaUnwrap = leanUw
            .split(";")
            .map((s) => s.split(":").map(BigInt))
            .map(([op, to, value, loc, size]) =>
              fmtEntry(
                op,
                to,
                value,
                bytesToHex(bytes.slice(Number(loc), Number(loc + size))),
              ),
            )
            .join(";");
          if (leanMs !== viaUnwrap)
            failures.push(
              `accepted (${what}) but MultiSend executes ${leanMs}, unwrapper ${viaUnwrap}`,
            );
          if (leanCk !== viaUnwrap)
            failures.push(
              `accepted (${what}) but Core checks ${leanCk}, unwrapper ${viaUnwrap}`,
            );
        }

        // 4. through Roles: Core checks the batch, the avatar runs it
        let chain: { checked: string[]; calls: string } | "revert";
        try {
          const hash = await roles.write.execTransactionFromModule(
            [multiSend.address, 0n, data, 1],
            { account: member.account },
          );
          const rc = await publicClient.waitForTransactionReceipt({ hash });
          chain = {
            checked: parseEventLogs({
              abi: roles.abi,
              eventName: "ConsumeAllowance",
              logs: rc.logs.filter((l) =>
                isAddressEqual(l.address, roles.address),
              ),
            }).map((l) => l.args.allowanceKey),
            calls: recordedCalls(rc.logs, avatar.address),
          };
        } catch {
          chain = "revert";
        }
        // `_transaction` rejects what `checks` hands it with calldata of one
        // to three bytes (`FunctionSignatureTooShort`) or a target the role
        // does not allow (only the recorders are)
        const refused =
          leanCk !== "revert" &&
          leanCk !== "single" &&
          leanCk !== "-" &&
          leanCk.split(";").some((s) => {
            const [, to, , d] = s.split(":");
            const n = (d.length - 2) / 2;
            return (n > 0 && n < 4) || !recorderSet.has(BigInt(to));
          });
        if (leanCk === "revert" || leanCk === "single" || refused) {
          // `single`: the call itself, to MultiSend, which the role does not allow
          if (chain !== "revert")
            failures.push(
              `Roles (${what}): Lean ${leanCk}, chain went through: ${data}`,
            );
        } else if (chain === "revert") {
          failures.push(
            `Roles (${what}): Lean checks ${leanCk}, chain reverted: ${data}`,
          );
        } else if (overspends(leanCk)) {
          // the avatar's call fails: nothing settles, nothing runs
          if (chain.checked.length || chain.calls !== "-")
            failures.push(
              `Roles (${what}): failed batch settled or ran: ${data}`,
            );
          skipped++;
        } else {
          throughRoles++;
          const want = leanCk
            .split(";")
            .map((s) => s.split(":"))
            .map(([op, to, value, d]) =>
              recordKey(Number(op), BigInt(to), BigInt(value), d as Hex),
            );
          if (chain.checked.join(";") !== want.join(";"))
            failures.push(
              `Roles (${what}): Core checked other transactions than Lean: ${data}`,
            );
          if (chain.calls !== recorderView(leanCk))
            failures.push(
              `Roles (${what}): avatar ran ${chain.calls}, Core checked ${recorderView(leanCk)}: ${data}`,
            );
        }
      }
      console.log(
        `      ${CASES} batches: ${accepted} accepted by the unwrapper, ${executed} MultiSend executions compared, ${throughRoles} batches through Roles, ${skipped} skipped (not a multiSend call, memory-dependent, or a call that cannot pay)`,
      );
      assert.deepEqual(failures.slice(0, 5), []);
      assert.ok(accepted > 0);
      assert.ok(throughRoles > 0);
    },
  );
});
