/**
 * Differential tests for EIP-712 signing: `EIP712Encoder` (through
 * `MockEIP712Encoder`), evaluator-next (`EvaluatorNext` through `MockCore`,
 * `Evaluator.pack`), and their Lean counterparts (formal/EIP712) through the
 * Lean driver.
 *
 * Random typed data: up to four structs (nested, referenced through `T[]`
 * and `T[k]`), every atomic type, `bytes` and `string`, random domains.
 *
 * 1. Three independent digests agree: viem's `hashTypedData` (the oracle),
 *    the Lean EIP-712 spec (`es`), and the contract encoder fed with the
 *    struct encodings and type tree of eip712-lean.ts. Their `typeHash` is
 *    the Lean `typeHash`; the type tree is the one `hashTypedMessage_spec`
 *    assumes (`lay`). The Lean encoder (`eh`) returns what the contract
 *    returns, hash or revert, on those inputs, on mutated bytes and type
 *    nodes, and on directed inputs.
 * 2. evaluator-next permissions shaped like `allowSignTypedMessage` (shape
 *    of the call with captures on every member; rules pinning `types` and a
 *    random subset of members with `Equal`, `Slice`, `Some`, `Every`):
 *    `Evaluator.pack` accepts them; their shapes satisfy the hypotheses of
 *    `EIP712.sign_agree` (`fit`: `shapesOK`, `signShapeB`); the evaluator
 *    accepts the call and rejects it when a type node or a pinned member
 *    changes. Shapes outside the theorem fail `fit`.
 *
 * Needs the Lean driver: `cd formal && lake build eip712-model`; skipped
 * without it. `EIP712_CASES` sets the number of typed messages (default
 * 300), `EIP712_MUTATIONS` the mutations per message (default 8),
 * `EIP712_SEED` the seed.
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";

import {
  encodeAbiParameters,
  hashTypedData,
  toFunctionSelector,
  toHex,
  type Hex,
} from "viem";

import { network } from "../network.ts";
import { Status, flattenCondition, setup } from "../evaluator-next/helpers.ts";
import {
  and,
  eq,
  every,
  or,
  slice,
  some,
  type Rule,
} from "../evaluator-next/rule.ts";
import {
  array,
  buffer,
  calldata,
  capture,
  tuple,
  word,
  type AbiShape,
} from "../evaluator-next/shape.ts";
import {
  LEAN_OK,
  TNF_ENCODING,
  domainFields,
  encodeSignTypedMessage,
  encodeStruct,
  isAtom,
  lean,
  leanDefs,
  leanTypes,
  leanValue,
  makeGen,
  parseArr,
  toAbiTypes,
  typeHash,
  type Node,
  type Types,
} from "./eip712-lean.ts";

const CASES = Number(process.env.EIP712_CASES ?? 300);
const MUTATIONS = Number(process.env.EIP712_MUTATIONS ?? 8);
const SEED = Number(process.env.EIP712_SEED ?? 1);
const TIMEOUT = 30 * 60_000;

// no chain when the suite is skipped
const connection = LEAN_OK ? await network.create() : undefined;
const viem = connection?.viem!;
const publicClient = LEAN_OK ? await viem.getPublicClient() : undefined!;
const suite = LEAN_OK ? describe : describe.skip;

/** `eth_call`: the returned data, or `revert`. */
async function call(to: Hex, data: Hex): Promise<string> {
  try {
    const res = await publicClient.call({ to, data });
    return res.data ?? "0x";
  } catch (e: any) {
    // only a revert (or running out of gas) counts; anything else is a test bug
    if (!/revert|gas|OOG/i.test(String(e?.message))) throw e;
    return "revert";
  }
}

const HASH_TYPED_MESSAGE = toFunctionSelector(
  "hashTypedMessage(bytes,bytes,(uint256,uint8,bytes32)[])",
);

/** `MockEIP712Encoder.hashTypedMessage`, with any encoding word. */
const encodeHashTypedMessage = (d: Hex, m: Hex, ns: Node[]) =>
  (HASH_TYPED_MESSAGE + encodeSignTypedMessage("0x", d, m, ns).slice(2)) as Hex;

suite("EIP-712: contract and Lean (needs the Lean driver)", () => {
  after(async () => {
    await connection?.close();
  });

  it(
    "digests agree with viem and the Lean spec; the Lean encoder matches the contract",
    { timeout: TIMEOUT },
    async () => {
      const gen = makeGen(SEED);
      const { int, pick, randHex, randomTypes, randomDomain, randomValue } =
        gen;

      function mutateBytes(hex: Hex): Hex {
        let b = hex.slice(2);
        const words = Math.floor(b.length / 64);
        const setWord = (i: number, w: bigint) => {
          const v = ((w % (1n << 256n)) + (1n << 256n)) % (1n << 256n);
          b =
            b.slice(0, i * 64) +
            v.toString(16).padStart(64, "0") +
            b.slice(i * 64 + 64);
        };
        const kind = int(6);
        if (kind <= 2 && words > 0) {
          const i = int(words);
          const old = BigInt("0x" + b.slice(i * 64, i * 64 + 64));
          setWord(
            i,
            pick([
              0n,
              old + 32n,
              old - 32n < 0n ? 0n : old - 32n,
              old + 1n,
              old > 0n ? old - 1n : 0n,
              BigInt(int(words + 2) * 32),
              BigInt(b.length / 2),
              (1n << 256n) - 1n,
              BigInt(randHex(32)),
            ]),
          );
        } else if (kind === 3) {
          b = b.slice(0, 2 * int(b.length / 2 + 1));
        } else if (kind === 4) {
          b += pick([
            "00".repeat(32),
            randHex(32).slice(2),
            randHex(int(40)).slice(2),
          ]);
        } else if (b.length > 0) {
          const p = int(b.length / 2);
          b = b.slice(0, 2 * p) + randHex(1).slice(2) + b.slice(2 * p + 2);
        }
        return `0x${b}`;
      }

      function mutateTypes(ns: Node[]): Node[] {
        const out = ns.map((n) => ({ ...n }));
        if (out.length === 0) return out;
        const n = out[int(out.length)];
        const kind = int(4);
        if (kind === 0)
          n.encoding = int(6); // 4, 5: not an `Encoding`
        else if (kind === 1) n.parent = int(out.length + 1);
        else if (kind === 2) n.typeHash = `0x${"00".repeat(32)}`;
        else n.typeHash = randHex(32);
        return out;
      }

      const encoder = await viem.deployContract("MockEIP712Encoder");

      let mutated = 0;
      let mutatedOk = 0;
      const lines: string[] = [];
      const checks: ((out: string) => string | undefined)[] = [];

      for (let k = 0; k < CASES; k++) {
        const { types, primary } = randomTypes();
        const domain = randomDomain();
        const message = randomValue(types, primary);
        const all: Types = { EIP712Domain: domainFields(domain), ...types };
        const label = `${primary} ${JSON.stringify(types)}`;

        const oracle = hashTypedData({
          domain,
          types,
          primaryType: primary,
          message,
        } as any);
        const d = encodeStruct(all, "EIP712Domain", domain);
        const m = encodeStruct(all, primary, message);
        const ns = toAbiTypes(all, primary);

        lines.push(
          `es ${leanDefs(all)} ${primary} ${leanValue(all, "EIP712Domain", domain)} ${leanValue(all, primary, message)}`,
        );
        checks.push((out) => {
          const [spec, domHash, primHash] = out.split(" ");
          if (spec !== oracle)
            return `Lean spec ${spec} != viem ${oracle}: ${label}`;
          if (domHash !== typeHash(all, "EIP712Domain"))
            return `domain typeHash ${typeHash(all, "EIP712Domain")} != Lean ${domHash}`;
          if (primHash !== typeHash(all, primary))
            return `typeHash ${typeHash(all, primary)} != Lean ${primHash}: ${label}`;
        });
        lines.push(`lay ${leanDefs(all)} ${primary} ${leanTypes(ns)}`);
        checks.push((out) =>
          out === "ok" ? undefined : `not the type tree: ${out}: ${label}`,
        );

        const contract = await call(
          encoder.address,
          encodeHashTypedMessage(d, m, ns),
        );
        if (contract !== oracle)
          throw new Error(`contract ${contract} != viem ${oracle}: ${label}`);

        const inputs: [Hex, Hex, Node[]][] = [[d, m, ns]];
        for (let j = 0; j < MUTATIONS; j++) {
          const r = int(4);
          inputs.push([
            r === 0 ? mutateBytes(d) : d,
            r === 1 || r === 3 ? mutateBytes(m) : m,
            r === 2 ? mutateTypes(ns) : ns,
          ]);
        }
        for (const [j, [dd, mm, nn]] of inputs.entries()) {
          const want =
            j === 0
              ? contract
              : await call(encoder.address, encodeHashTypedMessage(dd, mm, nn));
          if (j > 0) {
            mutated++;
            if (want !== "revert") mutatedOk++;
          }
          const line = `eh ${dd} ${mm} ${leanTypes(nn)}`;
          lines.push(line);
          checks.push((out) =>
            out === want
              ? undefined
              : `encoder: Lean ${out} != contract ${want}: ${line}`,
          );
        }
      }

      // Directed inputs for the checks that random mutations rarely reach
      // with an input that otherwise parses: a tail offset into its own head slot (`M { N n }`, `N { uint256 a; bytes b }`, `n` at
      // offset 16, where `N` still parses), and a missing node 1. And an
      // invalid encoding (4) on a node the hash never visits (the element of
      // an empty array): `_toTree` reads it, and the enum check reverts.
      {
        const all: Types = {
          EIP712Domain: [{ name: "chainId", type: "uint256" }],
          M: [{ name: "n", type: "N" }],
          N: [
            { name: "a", type: "uint256" },
            { name: "b", type: "bytes" },
          ],
        };
        const ns = toAbiTypes(all, "M");
        const d = encodeStruct(all, "EIP712Domain", { chainId: 1n });
        const word = (n: number) => n.toString(16).padStart(64, "0");
        const inputs: [Hex, Hex, Node[]][] = [
          [d, `0x${word(16)}${"00".repeat(16)}${word(64)}${word(0)}`, ns],
          [d, encodeStruct(all, "M", { n: { a: 1n, b: "0x" } }), ns],
          [
            d,
            encodeStruct(all, "M", { n: { a: 1n, b: "0x" } }),
            ns.slice(0, 1),
          ],
        ];
        const h = (n: number): Hex => `0x${word(n)}`;
        for (const e of [0, 4])
          inputs.push([
            d,
            encodeAbiParameters([{ type: "uint256[]" }], [[]]),
            [
              { parent: 0, encoding: TNF_ENCODING.Tuple, typeHash: h(1) },
              { parent: 1, encoding: TNF_ENCODING.Tuple, typeHash: h(2) },
              { parent: 0, encoding: TNF_ENCODING.Word, typeHash: h(0) },
              { parent: 1, encoding: TNF_ENCODING.Array, typeHash: h(0) },
              { parent: 3, encoding: e, typeHash: h(0) },
            ],
          ]);
        for (const [dd, mm, nn] of inputs) {
          const want = await call(
            encoder.address,
            encodeHashTypedMessage(dd, mm, nn),
          );
          const line = `eh ${dd} ${mm} ${leanTypes(nn)}`;
          lines.push(line);
          checks.push((out) =>
            out === want
              ? undefined
              : `encoder: Lean ${out} != contract ${want}: ${line}`,
          );
        }
      }

      const out = lean(lines);
      const failures = checks
        .map((c, i) => c(out[i]))
        .filter((x) => x !== undefined);
      console.log(
        `      ${CASES} typed messages, ${mutated} mutated inputs (${mutatedOk} accepted by the contract)`,
      );
      assert.deepEqual(failures.slice(0, 5), []);
      assert.ok(mutatedOk > 0 && mutatedOk < mutated);
    },
  );

  it(
    "allowSignTypedMessage-style permissions (evaluator-next) fit the theorem and admit exactly the scoped calls",
    { timeout: TIMEOUT },
    async () => {
      const gen = makeGen(SEED + 1000);
      const {
        int,
        chance,
        pick,
        randHex,
        randomTypes,
        randomDomain,
        randomValue,
      } = gen;
      const { storeScopeConfig, evaluate } = await setup(connection!);

      const abiWord = (t: string, v: any) =>
        encodeAbiParameters([{ type: t }], [v]);

      type Scoped = { shape: AbiShape; rules: Rule[]; pinned: boolean };
      const tup = (ks: AbiShape[]) => tuple(ks[0], ...ks.slice(1));

      /** The shape of a member of type `t` (captures on every leaf), and
       *  rules scoping its value `v`: a random subset of atoms and `bytes`
       *  pinned with `Equal` or a window of them with `Slice`, arrays
       *  scoped with `Some` (an element matches) or `Every` (each element
       *  is one of the values). */
      const scope = (t: string, v: any, all: Types): Scoped => {
        const arr = parseArr(t);
        if (arr && arr.len >= 0) {
          const kids = v.map((x: any) => scope(arr.elem, x, all));
          return {
            shape: tup(kids.map((k: Scoped) => k.shape)),
            rules: kids.flatMap((k: Scoped) => k.rules),
            pinned: false,
          };
        }
        if (arr) {
          const xs = capture();
          if (v.length > 0) {
            const at = scope(arr.elem, v[int(v.length)], all);
            if (at.rules.length > 0 && chance(0.6)) {
              return {
                shape: array({ as: xs }, at.shape),
                rules: [some(xs, and(...at.rules))],
                pinned: false,
              };
            }
          }
          if (v.length > 0 && isAtom(all, arr.elem) && chance(0.5)) {
            const c = capture();
            return {
              shape: array({ as: xs }, word({ as: c })),
              rules: [
                every(
                  xs,
                  or(...v.map((x: any) => eq(c, abiWord(arr.elem, x)))),
                ),
              ],
              pinned: false,
            };
          }
          const elem = scope(arr.elem, randomValue(all, arr.elem), all);
          return {
            shape: array({ as: xs }, elem.shape),
            rules: [],
            pinned: false,
          };
        }
        if (all[t]) {
          const kids = all[t].map((f) => scope(f.type, v[f.name], all));
          return {
            shape: tup(kids.map((k: Scoped) => k.shape)),
            rules: kids.flatMap((k: Scoped) => k.rules),
            pinned: false,
          };
        }
        const c = capture();
        const dyn = t === "bytes" || t === "string";
        const bytes: Hex = dyn
          ? t === "string"
            ? toHex(v)
            : v
          : abiWord(t, v);
        const n = (bytes.length - 2) / 2;
        const shape = dyn ? buffer({ as: c }) : word({ as: c });
        if (chance(0.4)) return { shape, rules: [eq(c, bytes)], pinned: true };
        if (n > 0 && chance(0.25)) {
          // a window of the word or of the bytes
          const sh = int(n);
          const size = 1 + int(Math.min(32, n - sh));
          const window =
            `0x${bytes.slice(2 + 2 * sh, 2 + 2 * (sh + size))}` as Hex;
          return {
            shape,
            rules: [slice(c, sh, sh + size, eq(c, window))],
            pinned: false,
          };
        }
        return { shape, rules: [], pinned: false };
      };

      /** The flat shape array as the driver reads it. */
      const shapeLine = (shape: AbiShape, rule: Rule) => {
        const { shapes } = flattenCondition({ shape, rule });
        return `${shapes.length} ${shapes.map((x) => `${x.encoding} ${x.parent} ${x.leadingBytes}`).join(" ")}`;
      };

      let checksN = 0;
      let oversized = 0;
      let negatives = 0;
      let misfitChecks = 0;
      let slices = 0;
      let arrays = 0;
      const lines: string[] = [];
      const checks: ((out: string) => string | undefined)[] = [];

      for (let k = 0; k < CASES; k++) {
        const { types, primary } = randomTypes();
        const domain = randomDomain();
        const message = randomValue(types, primary);
        const all: Types = { EIP712Domain: domainFields(domain), ...types };
        const ns = toAbiTypes(all, primary);
        const selector = randHex(4);
        const encode = (msg: any, nodes = ns) =>
          encodeSignTypedMessage(
            selector,
            encodeStruct(all, "EIP712Domain", domain),
            encodeStruct(all, primary, msg),
            nodes,
          );
        const data = encode(message);
        const label = `${primary} ${JSON.stringify(types)}`;

        const dom = scope("EIP712Domain", domain, all);
        const fields = types[primary].map((f) =>
          scope(f.type, message[f.name], all),
        );
        const msg: Scoped = {
          shape: tup(fields.map((x) => x.shape)),
          rules: fields.flatMap((x) => x.rules),
          pinned: false,
        };
        const typesCap = capture();
        const typesLiteral = `0x${encodeAbiParameters(
          [
            {
              type: "tuple[]",
              components: [
                { type: "uint256" },
                { type: "uint8" },
                { type: "bytes32" },
              ],
            },
          ],
          [ns.map((n) => [BigInt(n.parent), n.encoding, n.typeHash] as const)],
        ).slice(2 + 64)}` as Hex;
        const typesShape = array(
          { as: typesCap },
          tuple(word(), word(), word()),
        );
        const shape = calldata(
          tuple(
            buffer({ leadingBytes: 0 }, dom.shape),
            buffer({ leadingBytes: 0 }, msg.shape),
            typesShape,
          ),
        );
        const rule = and(
          eq(typesCap, typesLiteral),
          ...dom.rules,
          ...msg.rules,
        );
        const countRule = (r: Rule): void => {
          if (r.operator === 8) slices++;
          if (r.operator === 6 || r.operator === 7) arrays++;
          (r.children ?? []).forEach(countRule);
        };
        countRule(rule);

        lines.push(`fit ${leanDefs(all)} ${primary} ${shapeLine(shape, rule)}`);
        checks.push((o) => (o === "ok" ? undefined : `fit: ${o}: ${label}`));
        checksN++;

        let scopeConfig: Hex;
        try {
          scopeConfig = await storeScopeConfig({ shape, rule });
        } catch (e) {
          // a permission too large for one call's memory (deeply nested
          // fixed-size arrays): not a verdict on it
          if (/MemoryOOG|out of gas/i.test(String(e))) {
            oversized++;
            continue;
          }
          throw new Error(
            `Evaluator.pack rejects the permission: ${String(e).slice(0, 1500)}: ${label}`,
          );
        }
        const status = await evaluate(scopeConfig as any, data);
        if (status !== Status.Ok)
          throw new Error(`evaluator rejects the call (${status}): ${label}`);

        // a changed type node or a changed member: rejected if pinned
        {
          const nodes = ns.map((n) => ({ ...n }));
          const i = int(nodes.length);
          nodes[i].typeHash = `0x${"11".repeat(32)}`;
          const s = await evaluate(scopeConfig as any, encode(message, nodes));
          negatives++;
          if (s === Status.Ok)
            throw new Error(`evaluator accepts a changed type node: ${label}`);
        }
        // every top-level member pinned with `Equal`: a changed value is rejected
        const pinned = types[primary]
          .map((f, i) => ({ f, i }))
          .filter(({ i }) => fields[i].pinned);
        for (const { f } of pinned) {
          let other = randomValue(all, f.type);
          for (
            let t = 0;
            t < 5 &&
            leanValue(all, f.type, other) ===
              leanValue(all, f.type, message[f.name]);
            t++
          )
            other = randomValue(all, f.type);
          if (
            leanValue(all, f.type, other) ===
            leanValue(all, f.type, message[f.name])
          )
            continue;
          const s = await evaluate(
            scopeConfig as any,
            encode({ ...message, [f.name]: other }),
          );
          negatives++;
          if (s === Status.Ok)
            throw new Error(
              `evaluator accepts a changed pinned ${f.name}: ${label}`,
            );
        }

        // shapes outside the theorem: `Integrity` accepts them, `fit` must not
        const misfit = (what: string, bad: AbiShape) => {
          lines.push(
            `fit ${leanDefs(all)} ${primary} ${shapeLine(bad, eq(typesCap, typesLiteral))}`,
          );
          checks.push((o) =>
            o === "no fit" || o === "integrity"
              ? undefined
              : `${what}: ${o}, expected no fit: ${label}`,
          );
          misfitChecks++;
        };
        misfit(
          "message with leading bytes",
          calldata(
            tuple(
              buffer({ leadingBytes: 0 }, dom.shape),
              buffer({ leadingBytes: 4 }, msg.shape),
              typesShape,
            ),
          ),
        );
        // (a fit when both structs have the same shape)
        const sig = (x: AbiShape): string =>
          `${x.encoding}:${x.leadingBytes ?? 0}(${(x.children ?? []).map(sig).join(",")})`;
        const sameShape = sig(dom.shape) === sig(msg.shape);
        if (!sameShape)
          misfit(
            "domain and message swapped",
            calldata(
              tuple(
                buffer({ leadingBytes: 0 }, msg.shape),
                buffer({ leadingBytes: 0 }, dom.shape),
                typesShape,
              ),
            ),
          );
        misfit(
          "types as an array of words",
          calldata(
            tuple(
              buffer({ leadingBytes: 0 }, dom.shape),
              buffer({ leadingBytes: 0 }, msg.shape),
              array({ as: typesCap }, word()),
            ),
          ),
        );
        const firstAtom = types[primary].findIndex((f) => isAtom(all, f.type));
        if (firstAtom >= 0) {
          const kids = msg.shape.children!.slice();
          kids[firstAtom] = buffer();
          misfit(
            "atom member as a Buffer",
            calldata(
              tuple(
                buffer({ leadingBytes: 0 }, dom.shape),
                buffer({ leadingBytes: 0 }, tup(kids)),
                typesShape,
              ),
            ),
          );
        }
      }

      const out = lean(lines);
      const failures = checks
        .map((c, i) => c(out[i]))
        .filter((x) => x !== undefined);
      console.log(
        `      ${checksN} permissions (${slices} Slices, ${arrays} Some/Every), ${negatives} changed calls rejected, ${misfitChecks} shapes outside the theorem, ${oversized} too large to pack`,
      );
      assert.deepEqual(failures.slice(0, 5), []);
      assert.ok(slices > 0 && arrays > 0 && misfitChecks > 0);
    },
  );
});
