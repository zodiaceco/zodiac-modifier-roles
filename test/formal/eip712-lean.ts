/**
 * Random EIP-712 typed data, the encodings `SignTypedMessageLib` takes, and
 * the Lean driver (`formal/`, exe `eip712-model`), for the differential
 * tests eip712-lean.spec.ts and safe-signing-lean.spec.ts.
 *
 * The helpers below are checked by the tests themselves: their digest must be viem's
 * `hashTypedData`.
 */
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import path from "node:path";

import {
  encodeAbiParameters,
  getTypesForEIP712Domain,
  keccak256,
  toFunctionSelector,
  toHex,
  type AbiParameter,
  type Hex,
} from "viem";

export const LEAN_BIN = path.resolve(
  import.meta.dirname,
  "../../formal/.lake/build/bin/eip712-model",
);

/** Whether the Lean driver is built (`cd formal && lake build eip712-model`). */
export const LEAN_OK = existsSync(LEAN_BIN);

/** Runs the Lean driver on one query per line. */
export function lean(lines: string[]): string[] {
  if (lines.length === 0) return [];
  const res = spawnSync(LEAN_BIN, [], {
    input: lines.join("\n") + "\n",
    encoding: "utf8",
    maxBuffer: 1 << 30,
  });
  if (res.status !== 0) throw new Error(res.stderr || "Lean driver failed");
  return res.stdout.trim().split("\n");
}

export type Field = { name: string; type: string };
export type Types = Record<string, Field[]>;

function mulberry32(seed: number) {
  return () => {
    seed |= 0;
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** `T[]` / `T[k]`: the element type and the length (`-1` for `T[]`). */
export const parseArr = (t: string) => {
  const m = t.match(/^(.*)\[(\d*)\]$/);
  return m ? { elem: m[1], len: m[2] === "" ? -1 : Number(m[2]) } : null;
};

export const isAtom = (types: Types, t: string) =>
  !parseArr(t) && !types[t] && t !== "bytes" && t !== "string";

export function makeGen(seed: number) {
  const rand = mulberry32(seed);
  const int = (n: number) => Math.floor(rand() * n);
  const chance = (p: number) => rand() < p;
  const pick = <T>(xs: readonly T[]): T => xs[int(xs.length)];
  const randHex = (n: number): Hex =>
    `0x${Array.from({ length: n }, () =>
      int(256).toString(16).padStart(2, "0"),
    ).join("")}`;
  const randBig = (bits: number) =>
    BigInt(randHex(Math.ceil(bits / 8))) % (1n << BigInt(bits));

  const ATOMS = [
    ...[8, 16, 32, 48, 64, 128, 160, 256].map((b) => `uint${b}`),
    ...[8, 16, 64, 128, 256].map((b) => `int${b}`),
    "address",
    "bool",
    ...[1, 4, 20, 31, 32].map((n) => `bytes${n}`),
  ];
  const NAMES = [
    "Mail",
    "Person",
    "Asset",
    "asset",
    "Order",
    "Order2",
    "Z",
    "a_b",
    "Permit",
  ];

  /** Up to four structs, nested and referenced through `T[]` and `T[k]`. */
  function randomTypes(): { types: Types; primary: string } {
    const count = 1 + int(4);
    const names: string[] = [];
    while (names.length < count) {
      const n = pick(NAMES);
      if (!names.includes(n)) names.push(n);
    }
    const leaf = () => (chance(0.75) ? pick(ATOMS) : pick(["bytes", "string"]));
    const types: Types = {};
    names.forEach((name, k) => {
      const fields: Field[] = [];
      const n = 1 + int(4);
      for (let i = 0; i < n; i++) {
        let t =
          k + 1 < count && chance(0.25)
            ? names[k + 1 + int(count - k - 1)]
            : leaf();
        // arrays of anything, nested at most twice
        for (let d = 0; d < 2 && chance(0.3); d++)
          t += chance(0.5) ? "[]" : `[${1 + int(3)}]`;
        fields.push({ name: `f${i}`, type: t });
      }
      types[name] = fields;
    });
    // every struct after the first is referenced by an earlier one, so the
    // first is the primary type
    for (let k = 1; k < count; k++) {
      if (
        !Object.values(types).some((fs) =>
          fs.some((f) => f.type.split("[")[0] === names[k]),
        )
      ) {
        const j = int(k);
        types[names[j]].push({
          name: `r${k}`,
          type: names[k] + (chance(0.3) ? "[]" : ""),
        });
      }
    }
    return { types, primary: names[0] };
  }

  function randomDomain() {
    const domain: Record<string, any> = {};
    if (chance(0.7)) domain.name = pick(["Ether Mail", "", "Ünï"]);
    if (chance(0.6)) domain.version = pick(["1", "2.0"]);
    if (chance(0.7)) domain.chainId = pick([1, 100, 31337, 1n, 137n]);
    if (chance(0.7)) domain.verifyingContract = randHex(20);
    if (chance(0.3)) domain.salt = randHex(32);
    if (Object.keys(domain).length === 0) domain.chainId = 1;
    return domain;
  }

  function randomValue(types: Types, t: string): any {
    const arr = parseArr(t);
    if (arr) {
      const n = arr.len >= 0 ? arr.len : int(4);
      return Array.from({ length: n }, () => randomValue(types, arr.elem));
    }
    if (types[t]) {
      return Object.fromEntries(
        types[t].map((f) => [f.name, randomValue(types, f.type)]),
      );
    }
    if (t === "string")
      return pick(["", "hello", "Ünïcødé ✓", "x".repeat(int(70))]);
    if (t === "bytes") return randHex(int(70));
    if (t === "address") return randHex(20);
    if (t === "bool") return chance(0.5);
    if (t.startsWith("uint")) return randBig(Number(t.slice(4)));
    if (t.startsWith("int")) {
      const bits = Number(t.slice(3));
      return randBig(bits) - (1n << BigInt(bits - 1));
    }
    return randHex(Number(t.slice(5))); // bytesN
  }

  return {
    rand,
    int,
    chance,
    pick,
    randHex,
    randomTypes,
    randomDomain,
    randomValue,
  };
}

/* ------------------------------------------------------- driver formats */

/** `EIP712Domain` fields for a domain value (in the canonical order). */
export const domainFields = (domain: Record<string, any>): Field[] =>
  getTypesForEIP712Domain({ domain }) as Field[];

/** `Name=type:name,type:name;…`. */
export const leanDefs = (types: Types) =>
  Object.entries(types)
    .map(([n, fs]) => `${n}=${fs.map((f) => `${f.type}:${f.name}`).join(",")}`)
    .join(";");

/** The value in the driver's format: `a<word>`, `d<bytes>`, `l(…)`. */
export function leanValue(types: Types, t: string, v: any): string {
  const arr = parseArr(t);
  if (arr)
    return `l(${v.map((x: any) => leanValue(types, arr.elem, x)).join(",")})`;
  if (types[t])
    return `l(${types[t].map((f) => leanValue(types, f.type, v[f.name])).join(",")})`;
  if (t === "string") return "d" + toHex(v).slice(2);
  if (t === "bytes") return "d" + v.slice(2);
  return "a" + encodeAbiParameters([{ type: t }], [v]).slice(2);
}

export type Node = { parent: number; encoding: number; typeHash: Hex };

/** `TypeNodeFlat.encoding`: the `Encoding` enum `EIP712Encoder` imports. */
export const TNF_ENCODING = {
  Word: 0,
  Buffer: 1,
  Tuple: 2,
  Array: 3,
} as const;
const Encoding = TNF_ENCODING;

/** `TypeNodeFlat[]` in the driver's format. */
export const leanTypes = (ns: Node[]) =>
  ns.length === 0
    ? "-"
    : ns
        .map((n) => `${n.parent}:${n.encoding}:${n.typeHash.slice(2)}`)
        .join("|");

/* ---------------------------------------------- what the library takes */

/** EIP-712 `encodeType`: the struct, then its dependencies sorted by name. */
export function encodeType(types: Types, primary: string): string {
  const deps = new Set<string>();
  const visit = (t: string) => {
    const base = t.replace(/(\[\d*\])+$/, "");
    if (!types[base] || deps.has(base)) return;
    deps.add(base);
    types[base].forEach((f) => visit(f.type));
  };
  visit(primary);
  deps.delete(primary);
  return [primary, ...[...deps].sort()]
    .map((n) => `${n}(${types[n].map((f) => `${f.type} ${f.name}`).join(",")})`)
    .join("");
}

export const typeHash = (types: Types, name: string): Hex =>
  keccak256(toHex(encodeType(types, name)));

const ZERO32: Hex = `0x${"00".repeat(32)}`;

/**
 * The flat type tree `SignTypedMessageLib` takes (the SDK's `toAbiTypes`):
 * `EIP712Domain` (node 0) and the primary type (node 1) as roots, each its
 * own parent, then every member breadth-first: a struct is a `Tuple` with
 * its `typeHash`, `T[k]` a `Tuple` of `k` elements, `T[]` an `Array`,
 * atomic types `Word`, `bytes` / `string` `Buffer`.
 */
export function toAbiTypes(types: Types, primary: string): Node[] {
  const result: Node[] = [];
  const queue: { type: string; parent: number }[] = [];
  for (const root of ["EIP712Domain", primary]) {
    const index = result.length;
    result.push({
      parent: index,
      encoding: Encoding.Tuple,
      typeHash: typeHash(types, root),
    });
    types[root].forEach((f) => queue.push({ type: f.type, parent: index }));
  }
  while (queue.length > 0) {
    const { type, parent } = queue.shift()!;
    const index = result.length;
    const arr = parseArr(type);
    if (types[type]) {
      result.push({
        parent,
        encoding: Encoding.Tuple,
        typeHash: typeHash(types, type),
      });
      types[type].forEach((f) => queue.push({ type: f.type, parent: index }));
    } else if (arr && arr.len >= 0) {
      result.push({ parent, encoding: Encoding.Tuple, typeHash: ZERO32 });
      for (let i = 0; i < arr.len; i++)
        queue.push({ type: arr.elem, parent: index });
    } else if (arr) {
      result.push({ parent, encoding: Encoding.Array, typeHash: ZERO32 });
      queue.push({ type: arr.elem, parent: index });
    } else {
      result.push({
        parent,
        encoding:
          type === "bytes" || type === "string"
            ? Encoding.Buffer
            : Encoding.Word,
        typeHash: ZERO32,
      });
    }
  }
  return result;
}

/** The ABI parameter of an EIP-712 member type (`T[k]` encodes as a tuple). */
export function abiParam(types: Types, t: string): AbiParameter {
  const base = t.replace(/(\[\d*\])+$/, "");
  const suffix = t.slice(base.length);
  if (types[base])
    return {
      type: `tuple${suffix}`,
      components: types[base].map((f) => ({
        name: f.name,
        ...abiParam(types, f.type),
      })),
    } as AbiParameter;
  return { type: t };
}

function abiValue(types: Types, t: string, v: any): any {
  const arr = parseArr(t);
  if (arr) return v.map((x: any) => abiValue(types, arr.elem, x));
  if (types[t]) return types[t].map((f) => abiValue(types, f.type, v[f.name]));
  if (t === "string") return v;
  return v;
}

/** The ABI encoding of a struct's members (the SDK's `encodeTypedMessage`). */
export const encodeStruct = (types: Types, name: string, value: any): Hex =>
  encodeAbiParameters(
    types[name].map((f) => abiParam(types, f.type)),
    types[name].map((f) => abiValue(types, f.type, value[f.name])),
  );

/**
 * `signTypedMessage(bytes domain, bytes message, TypeNodeFlat[] types)`
 * calldata under `selector` (the fallback takes any selector). The
 * encoding word is written as a `uint256`, so that tests can put any value
 * there.
 */
export const encodeSignTypedMessage = (
  selector: Hex,
  domain: Hex,
  message: Hex,
  nodes: Node[],
): Hex =>
  (selector +
    encodeAbiParameters(
      [
        { type: "bytes" },
        { type: "bytes" },
        {
          type: "tuple[]",
          components: [
            { type: "uint256" },
            { type: "uint256" },
            { type: "bytes32" },
          ],
        },
      ],
      [
        domain,
        message,
        nodes.map(
          (n) => [BigInt(n.parent), BigInt(n.encoding), n.typeHash] as const,
        ),
      ],
    ).slice(2)) as Hex;

/** `signTypedMessage`'s own selector. */
export const SIGN_TYPED_MESSAGE: Hex = toFunctionSelector(
  "signTypedMessage(bytes,bytes,(uint256,uint8,bytes32)[])",
);

/** Calldata with one word or byte changed, or cut short. */
export function mutateCalldata(hex: Hex, gen: ReturnType<typeof makeGen>): Hex {
  const { int, pick, randHex } = gen;
  let b = hex.slice(2);
  const words = Math.floor((b.length - 8) / 64);
  const kind = int(3);
  if (kind === 0 && words > 0) {
    const i = int(words);
    const at = 8 + i * 64;
    const old = BigInt("0x" + b.slice(at, at + 64));
    const w = pick([
      0n,
      old + 32n,
      old > 32n ? old - 32n : 0n,
      old + 1n,
      BigInt(int(words + 2) * 32),
      (1n << 256n) - 1n,
    ]);
    b =
      b.slice(0, at) +
      (w % (1n << 256n)).toString(16).padStart(64, "0") +
      b.slice(at + 64);
  } else if (kind === 1) {
    b = b.slice(0, 2 * (4 + int(b.length / 2 - 3)));
  } else {
    const p = 4 + int(b.length / 2 - 4);
    b = b.slice(0, 2 * p) + randHex(1).slice(2) + b.slice(2 * p + 2);
  }
  return `0x${b}`;
}
