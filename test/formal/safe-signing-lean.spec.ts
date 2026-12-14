/**
 * Differential tests of the signing proofs (formal/SafeSigning, and the
 * fallback transcription of formal/EIP712/Lib.lean) against
 * `SignTypedMessageLib`, delegatecalled by `MockSafeSigning` (a stand-in
 * Safe: the Safe storage layout, a domain separator, and the empty-signature
 * path of the 1.3.0 / 1.4.1 `CompatibilityFallbackHandler`).
 *
 * 1. `uintToString`: the contract (`MockUintToString`), the Lean
 *    transcription (proven equal to the decimal, `uintToString_eq`) and
 *    JavaScript's decimal agree on powers of ten, their neighbours,
 *    `2^256 - 1` and random values.
 * 2. For random messages: the keys `personalSign` and `signMessage` store
 *    (the `SignMsg` event) are the Lean keys; the Lean EIP-191 hash is
 *    viem's `hashMessage`, and the handler accepts it after `personalSign`
 *    and rejects a random hash; `signMessage(h)` makes `h` valid;
 *    `signMessage` of an EIP-191 hash stores `personalSign`'s key
 *    (`signMessage_personal`); the handler's message hash is the Lean
 *    `safeMessageHash`.
 * 3. For random typed messages: `signTypedMessage` under a random selector
 *    (the fallback) and under its own selector stores the key the Lean model
 *    computes from the calldata (`signTypedLibKey`: `fallbackArgs`, the
 *    encoder, the key), which is the key of viem's EIP-712 digest
 *    (`signTyped_digest`), and the handler then accepts the digest. On
 *    calldata with a changed head word, length word or byte, or cut short,
 *    the fallback reverts exactly when the Lean model does, and otherwise
 *    stores the Lean key.
 *
 * Needs the Lean driver (`cd formal && lake build eip712-model`); skipped
 * without it. `SAFE_SIGNING_CASES` sets the number of messages (default 60),
 * `U2S_CASES` the number of `uintToString` values (default 500).
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";

import {
  encodeFunctionData,
  hashMessage,
  hashTypedData,
  parseAbi,
  parseEventLogs,
  type Hex,
} from "viem";

import { network } from "../network.ts";
import {
  LEAN_OK,
  SIGN_TYPED_MESSAGE,
  domainFields,
  encodeSignTypedMessage,
  encodeStruct,
  lean,
  makeGen,
  mutateCalldata,
  toAbiTypes,
  type Types,
} from "./eip712-lean.ts";

const CASES = Number(process.env.SAFE_SIGNING_CASES ?? 60);
const U2S_CASES = Number(process.env.U2S_CASES ?? 500);
const TIMEOUT = 30 * 60_000;
const MAGIC = "0x1626ba7e";
const SAFE_MSG_TYPEHASH =
  "0x60b3cbf8b4a223d68d641b3b6ddf9a298e7f33710cf3d3a9d1146b5a6150fbca";

// no chain when the suite is skipped
const connection = LEAN_OK ? await network.create() : undefined;
const viem = connection?.viem!;
const publicClient = LEAN_OK ? await viem.getPublicClient() : undefined!;
const [wallet] = LEAN_OK ? await viem.getWalletClients() : [undefined!];
const suite = LEAN_OK ? describe : describe.skip;

const libAbi = parseAbi([
  "function signMessage(bytes message)",
  "function personalSign(bytes message)",
  "event SignMsg(bytes32 indexed msgHash)",
]);

suite(
  "SignTypedMessageLib and the Safe's handler against Lean (needs the Lean driver)",
  () => {
    after(async () => {
      await connection?.close();
    });

    it(
      `uintToString: contract, Lean and decimal agree on ${U2S_CASES} values`,
      { timeout: TIMEOUT },
      async () => {
        const { int, randHex } = makeGen(7);
        const mock = await viem.deployContract("MockUintToString");
        const max = (1n << 256n) - 1n;
        const values = [0n, 1n, 9n, 10n, 99n, 100n, 101n, max, max - 1n];
        for (let k = 1; k < 78; k++)
          values.push(10n ** BigInt(k) - 1n, 10n ** BigInt(k));
        while (values.length < U2S_CASES)
          values.push(BigInt(randHex(1 + int(32))) >> BigInt(int(8)));
        const out = lean(values.map((v) => `u2s ${v}`));
        const failures: string[] = [];
        for (let i = 0; i < values.length; i++) {
          const sol = await mock.read.asString([values[i]]);
          const want = values[i].toString();
          if (sol !== want || out[i] !== want)
            failures.push(`${want}: contract ${sol}, Lean ${out[i]}`);
        }
        assert.deepEqual(failures.slice(0, 5), []);
      },
    );

    it(
      `stores the keys the Lean model computes, and the handler accepts exactly the signed hashes (${CASES} messages, ${CASES} typed messages)`,
      { timeout: TIMEOUT },
      async () => {
        const gen = makeGen(11);
        const { int, pick, randHex, randomTypes, randomDomain, randomValue } =
          gen;
        const lib = await viem.deployContract("SignTypedMessageLib");
        const ds = randHex(32);
        const safe = await viem.deployContract("MockSafeSigning", [ds]);

        /** The Safe delegatecalls the library; the key of `SignMsg`, or
         *  `revert`. */
        async function exec(data: Hex): Promise<string> {
          let hash: Hex;
          try {
            hash = await safe.write.exec([lib.address, data], {
              account: wallet.account,
            });
          } catch (e: any) {
            if (
              !/revert|InvalidCalldata|InvalidEIP712Encoding|Panic|OOG|gas/i.test(
                String(e?.message),
              )
            )
              throw e;
            return "revert";
          }
          const receipt = await publicClient.waitForTransactionReceipt({
            hash,
          });
          const logs = parseEventLogs({
            abi: libAbi,
            logs: receipt.logs,
            eventName: "SignMsg",
          });
          if (logs.length !== 1) throw new Error("no SignMsg event");
          return logs[0].args.msgHash;
        }
        const isValid = async (h: Hex) => {
          try {
            const res = await publicClient.readContract({
              address: safe.address,
              abi: parseAbi([
                "function isValidSignature(bytes32 hash, bytes signature) view returns (bytes4)",
              ]),
              functionName: "isValidSignature",
              args: [h, "0x"],
            });
            return res === MAGIC;
          } catch {
            return false;
          }
        };

        // the handler's constant is keccak256("SafeMessage(bytes message)")
        assert.equal(lean(["th"])[0], SAFE_MSG_TYPEHASH);
        // the library refuses to be called directly
        await assert.rejects(
          wallet.writeContract({
            address: lib.address,
            abi: libAbi,
            functionName: "signMessage",
            args: ["0x"],
          }),
        );

        const failures: string[] = [];

        // personalSign and signMessage
        const lengths = [0, 1, 9, 10, 11, 99, 100, 101, 1000];
        const messages = Array.from({ length: CASES }, (_, i) =>
          randHex(i < lengths.length ? lengths[i] : int(200)),
        );
        const raws = messages.map(() => randHex(32));
        const out = lean(
          messages.flatMap((m, i) => [
            `ph ${m}`,
            `sk personal ${ds} ${m}`,
            `sk msg ${ds} ${raws[i]}`,
            `smh ${SAFE_MSG_TYPEHASH} ${ds} ${m}`,
          ]),
        );
        for (let i = 0; i < messages.length; i++) {
          const m = messages[i];
          const [ph, keyPersonal, keyRaw, smh] = out.slice(4 * i, 4 * i + 4);
          if (ph !== hashMessage({ raw: m }))
            failures.push(
              `EIP-191 hash of ${m}: Lean ${ph}, viem ${hashMessage({ raw: m })}`,
            );
          const viaHandler = await safe.read.getMessageHashForSafe([m]);
          if (viaHandler !== smh)
            failures.push(
              `getMessageHashForSafe(${m}): handler ${viaHandler}, Lean ${smh}`,
            );

          const stored = await exec(
            encodeFunctionData({
              abi: libAbi,
              functionName: "personalSign",
              args: [m],
            }),
          );
          if (stored !== keyPersonal)
            failures.push(
              `personalSign(${m}): stored ${stored}, Lean ${keyPersonal}`,
            );
          if (!(await isValid(ph as Hex)))
            failures.push(
              `isValidSignature(${ph}) rejected after personalSign`,
            );
          if (await isValid(randHex(32)))
            failures.push(`isValidSignature accepted a random hash`);

          const storedRaw = await exec(
            encodeFunctionData({
              abi: libAbi,
              functionName: "signMessage",
              args: [raws[i]],
            }),
          );
          if (storedRaw !== keyRaw)
            failures.push(
              `signMessage(${raws[i]}): stored ${storedRaw}, Lean ${keyRaw}`,
            );
          if (!(await isValid(raws[i])))
            failures.push(
              `isValidSignature(${raws[i]}) rejected after signMessage`,
            );

          if (i < 4) {
            const again = await exec(
              encodeFunctionData({
                abi: libAbi,
                functionName: "signMessage",
                args: [ph as Hex],
              }),
            );
            if (again !== keyPersonal)
              failures.push(
                `signMessage(hashMessage(${m})) stored ${again}, personalSign ${keyPersonal}`,
              );
          }
        }

        // signTypedMessage, through the fallback and its own selector
        // Solidity's `bytes` decoder (`EndToEnd.solDecodeBytes`): on
        // `signMessage` calldata, canonical and changed, the library reverts
        // exactly when the model does, and otherwise stores the key of the
        // message the model decodes
        let bytesCalls = 0;
        let bytesSigned = 0;
        {
          const calls: Hex[] = [];
          for (let i = 0; i < CASES; i++) {
            const data = encodeFunctionData({
              abi: libAbi,
              functionName: "signMessage",
              args: [messages[i]],
            });
            calls.push(
              data,
              i % 3 === 0 ? mutateHead(data) : mutateCalldata(data, gen),
            );
          }
          const decoded = lean(calls.map((c) => `sdb ${c}`));
          const keys = lean(
            decoded.map((m) => (m === "revert" ? "th" : `sk msg ${ds} ${m}`)),
          );
          for (let i = 0; i < calls.length; i++) {
            const stored = await exec(calls[i]);
            bytesCalls++;
            const want = decoded[i] === "revert" ? "revert" : keys[i];
            if (stored !== "revert") bytesSigned++;
            if (stored !== want)
              failures.push(
                `signMessage calldata ${calls[i]}: library ${stored}, Lean ${want}`,
              );
          }
        }

        let typedChanged = 0;
        let typedChangedSigned = 0;
        const lines: string[] = [];
        const want: string[] = [];
        const labels: string[] = [];
        for (let k = 0; k < CASES; k++) {
          const { types, primary } = randomTypes();
          const domain = randomDomain();
          const message = randomValue(types, primary);
          const all: Types = { EIP712Domain: domainFields(domain), ...types };
          const digest = hashTypedData({
            domain,
            types,
            primaryType: primary,
            message,
          } as any);
          const d = encodeStruct(all, "EIP712Domain", domain);
          const m = encodeStruct(all, primary, message);
          const ns = toAbiTypes(all, primary);
          const label = `${primary} ${JSON.stringify(types)}`;

          for (const selector of [randHex(4), SIGN_TYPED_MESSAGE]) {
            const data = encodeSignTypedMessage(selector, d, m, ns);
            const stored = await exec(data);
            lines.push(`sk call ${ds} ${data}`, `sk typed ${ds} ${digest}`);
            want.push(stored, stored);
            labels.push(`${label} via ${selector}`, `${label} digest`);
          }
          if (!(await isValid(digest)))
            failures.push(
              `isValidSignature(${digest}) rejected after signTypedMessage: ${label}`,
            );

          // changed calldata: through the fallback, the Lean model reverts when
          // the library does
          const data = encodeSignTypedMessage(randHex(4), d, m, ns);
          for (let j = 0; j < 3; j++) {
            const bad = j === 0 ? mutateHead(data) : mutateCalldata(data, gen);
            const stored = await exec(bad);
            typedChanged++;
            if (stored !== "revert") typedChangedSigned++;
            lines.push(`sk call ${ds} ${bad}`);
            want.push(stored);
            labels.push(`${label} changed calldata ${bad}`);
          }
        }
        const typedOut = lean(lines);
        typedOut.forEach((o, i) => {
          if (o !== want[i])
            failures.push(`Lean ${o}, library ${want[i]}: ${labels[i]}`);
        });
        console.log(
          `      ${CASES} messages, ${bytesCalls} signMessage calls (${bytesSigned} signed), ${CASES} typed messages, ${typedChanged} changed calls (${typedChangedSigned} signed)`,
        );
        assert.deepEqual(failures.slice(0, 5), []);
        assert.ok(typedChangedSigned > 0 && typedChangedSigned < typedChanged);

        /** A head word (an argument's offset) or the length word it points to,
         *  changed. */
        function mutateHead(hex: Hex): Hex {
          let b = hex.slice(2);
          const word = (at: number) =>
            BigInt("0x" + b.slice(2 * at, 2 * at + 64));
          const head = 4 + 32 * int(3);
          const at = gen.chance(0.5) ? head : Number(word(head)) + 4;
          if (2 * at + 64 > b.length) return hex;
          const old = word(at);
          const w = pick([
            0n,
            old + 1n,
            old + 32n,
            old > 32n ? old - 32n : 0n,
            old * 2n + 7n,
            BigInt(b.length / 2),
            (1n << 256n) - 1n,
          ]);
          b =
            b.slice(0, 2 * at) +
            (w % (1n << 256n)).toString(16).padStart(64, "0") +
            b.slice(2 * at + 64);
          return `0x${b}`;
        }
      },
    );
  },
);
