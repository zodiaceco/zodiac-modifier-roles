/**
 * Random shapes, their canonical encodings (Solidity ABI spec), and
 * corruptions of them. Shared by the differential tests of the scanner and
 * the evaluator.
 */
import { numberToHex, size, type Hex } from "viem";

import { Encoding } from "../../src/index.ts";

/** Hex concatenation (viem's `concat([])` returns bytes, not hex). */
export const concat = (parts: Hex[]): Hex =>
  `0x${parts.map((p) => p.slice(2)).join("")}`;

/*//////////////////////////////////////////////////////////////
                                SHAPES
//////////////////////////////////////////////////////////////*/

export { Encoding };

/** A shape tree, as `Integrity` accepts it. */
export type Sh =
  | { kind: "word" }
  | { kind: "tuple"; fields: Sh[] }
  | { kind: "array"; element: Sh }
  /** Opaque: any bytes. */
  | { kind: "opaque" }
  /** Normal: `lead` bytes, then a Tuple or Word covering the rest. */
  | { kind: "normal"; lead: number; params: Sh }
  /** Variant: each branch (opaque or normal) is tried on the same bytes. */
  | { kind: "variant"; branches: Sh[] };

export function isDynamic(s: Sh): boolean {
  if (s.kind === "word") return false;
  if (s.kind === "tuple") return s.fields.some(isDynamic);
  return true;
}

/** Breadth-first, as `Evaluator.pack` takes it. */
export function flatten(root: Sh) {
  const children = (s: Sh): Sh[] =>
    s.kind === "tuple"
      ? s.fields
      : s.kind === "array"
        ? [s.element]
        : s.kind === "normal"
          ? [s.params]
          : s.kind === "variant"
            ? s.branches
            : [];
  const out: { node: Sh; parent: number }[] = [{ node: root, parent: 0 }];
  for (let i = 0; i < out.length; i++) {
    for (const c of children(out[i].node)) out.push({ node: c, parent: i });
  }
  return out.map(({ node, parent }) => ({
    parent,
    encoding:
      node.kind === "word"
        ? Encoding.Word
        : node.kind === "tuple"
          ? Encoding.Tuple
          : node.kind === "array"
            ? Encoding.Array
            : Encoding.Buffer,
    leadingBytes: node.kind === "normal" ? node.lead : 0,
  }));
}

/*//////////////////////////////////////////////////////////////
                               RANDOM
//////////////////////////////////////////////////////////////*/

/** Small deterministic PRNG (mulberry32). */
export function rng(seed: number) {
  let a = seed >>> 0;
  const next = () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const int = (n: number) => Math.floor(next() * n);
  const pick = <T>(xs: T[]): T => xs[int(xs.length)];
  const bytes = (n: number): Hex =>
    `0x${Array.from({ length: n }, () => int(256).toString(16).padStart(2, "0")).join("")}`;
  return { next, int, pick, bytes };
}
export type Rng = ReturnType<typeof rng>;

/** A random shape of nesting depth at most `depth`. */
export function randomShape(r: Rng, depth: number): Sh {
  const choices =
    depth <= 0
      ? ["word", "opaque"]
      : ["word", "word", "tuple", "array", "opaque", "normal", "variant"];
  switch (r.pick(choices)) {
    case "word":
      return { kind: "word" };
    case "opaque":
      return { kind: "opaque" };
    case "tuple":
      return {
        kind: "tuple",
        fields: Array.from({ length: 1 + r.int(3) }, () =>
          randomShape(r, depth - 1),
        ),
      };
    case "array":
      return { kind: "array", element: randomShape(r, depth - 1) };
    case "normal":
      return randomNormal(r, depth - 1);
    default:
      return {
        kind: "variant",
        branches: Array.from({ length: 2 + r.int(2) }, () =>
          r.next() < 0.25 ? { kind: "opaque" } : randomNormal(r, depth - 1),
        ),
      };
  }
}

function randomNormal(r: Rng, depth: number): Sh {
  return {
    kind: "normal",
    lead: r.pick([0, 4, 4, 1, 32]),
    params:
      r.next() < 0.2
        ? { kind: "word" }
        : {
            kind: "tuple",
            fields: Array.from({ length: 1 + r.int(3) }, () =>
              randomShape(r, depth),
            ),
          },
  };
}

/** The root: calldata with a 4-byte selector, or any `Buffer`. */
export function randomRoot(r: Rng, depth: number): Sh {
  if (r.next() < 0.15) {
    return r.next() < 0.3
      ? { kind: "opaque" }
      : {
          kind: "variant",
          branches: Array.from({ length: 2 + r.int(2) }, () =>
            randomNormal(r, depth - 1),
          ),
        };
  }
  return {
    kind: "normal",
    lead: 4,
    params: {
      kind: "tuple",
      fields: Array.from({ length: 1 + r.int(3) }, () =>
        randomShape(r, depth - 1),
      ),
    },
  };
}

/*//////////////////////////////////////////////////////////////
                              ENCODING
//////////////////////////////////////////////////////////////*/

const word = (n: number | bigint): Hex => numberToHex(BigInt(n), { size: 32 });

/** `enc(k) pad_right(X)`. */
function encBytes(content: Hex): Hex {
  const n = size(content);
  const pad = (32 - (n % 32)) % 32;
  return concat([word(n), content, `0x${"00".repeat(pad)}`]);
}

/** `head(X(1)) ... head(X(k)) tail(X(1)) ... tail(X(k))`. */
function encTuple(parts: { dynamic: boolean; enc: Hex }[]): Hex {
  const headLen = parts.reduce((n, p) => n + (p.dynamic ? 32 : size(p.enc)), 0);
  const heads: Hex[] = [];
  const tails: Hex[] = [];
  let offset = headLen;
  for (const p of parts) {
    if (p.dynamic) {
      heads.push(word(offset));
      tails.push(p.enc);
      offset += size(p.enc);
    } else {
      heads.push(p.enc);
    }
  }
  return concat([...heads, ...tails]);
}

/**
 * A random value of shape `s`, canonically encoded. For a `Buffer` this is
 * `enc` of the bytes value (length word and padding included).
 */
export function randomEncoding(r: Rng, s: Sh): Hex {
  if (s.kind === "word") return r.bytes(32);
  if (s.kind === "tuple") {
    return encTuple(
      s.fields.map((f) => ({
        dynamic: isDynamic(f),
        enc: randomEncoding(r, f),
      })),
    );
  }
  if (s.kind === "array") {
    const n = r.pick([0, 1, 2, 3]);
    const elems = Array.from({ length: n }, () => ({
      dynamic: isDynamic(s.element),
      enc: randomEncoding(r, s.element),
    }));
    return concat([word(n), encTuple(elems)]);
  }
  return encBytes(randomContent(r, s));
}

/** The content of a random value of `Buffer` shape `s` (no length word). */
export function randomContent(r: Rng, s: Sh): Hex {
  if (s.kind === "opaque") return r.bytes(r.pick([0, 1, 4, 31, 32, 33, 68]));
  if (s.kind === "normal")
    return concat([r.bytes(s.lead), randomEncoding(r, s.params)]);
  if (s.kind === "variant") {
    // Usually the content of one branch, so that some branches fit
    return r.next() < 0.8
      ? randomContent(r, r.pick(s.branches))
      : r.bytes(r.int(100));
  }
  throw new Error("not a Buffer");
}

/*//////////////////////////////////////////////////////////////
                             CORRUPTION
//////////////////////////////////////////////////////////////*/

/** Bytes `[start, end)` of `data`, clamped (unlike viem's `slice`). */
function slice(data: Hex, start: number, end?: number): Hex {
  const body = data.slice(2);
  return `0x${body.slice(2 * start, end === undefined ? undefined : 2 * end)}`;
}

/** A random small change to `data`, mostly where encodings are checked. */
export function corrupt(r: Rng, data: Hex): Hex {
  const n = size(data);
  const at = (i: number) => (n === 0 ? 0 : Math.min(i, n));
  switch (r.int(7)) {
    case 0: {
      // flip one byte
      if (n === 0) return "0x00";
      const i = r.int(n);
      return concat([slice(data, 0, i), r.bytes(1), slice(data, i + 1)]);
    }
    case 1: {
      // replace an aligned word (offsets, lengths, counts) by a small number
      const words = Math.floor(n / 32);
      if (words === 0) return concat([data, "0x00"]);
      const i = 4 + 32 * r.int(words);
      if (i + 32 > n) return slice(data, 0, n - 1);
      const value = r.pick([0, 1, 31, 32, 33, 64, 96, n, n - i, 2 ** 40]);
      return concat([slice(data, 0, i), word(value), slice(data, i + 32)]);
    }
    case 2: // trailing bytes
      return concat([data, r.bytes(r.pick([1, 31, 32, 64]))]);
    case 3: // truncate
      return n === 0 ? data : slice(data, 0, r.int(n));
    case 4: {
      // insert a gap
      const i = at(r.int(n + 1));
      return concat([
        slice(data, 0, i),
        `0x${"00".repeat(32)}`,
        slice(data, i),
      ]);
    }
    case 5: {
      // set a padding-looking byte
      if (n === 0) return "0x01";
      const i = n - 1 - r.int(Math.min(n, 31));
      return concat([slice(data, 0, i), "0x01", slice(data, i + 1)]);
    }
    default: // two changes
      return corrupt(r, corrupt(r, data));
  }
}
