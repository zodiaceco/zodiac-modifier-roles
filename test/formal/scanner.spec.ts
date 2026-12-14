/**
 * Differential test: `AbiScanner` (through `MockAbiScanner`) against its
 * Lean transcription (`formal/DecoderFaithfulness/Captures.lean`), on random
 * shapes and captures with canonical calldata and corruptions of it. Compares the verdict
 * and every location slot, also after a failed scan.
 *
 * Also checks the completeness half of the strictness theorem on the
 * contract: canonical calldata is always accepted.
 *
 * Skips unless the Lean driver is built (`cd formal && lake build roles-model`).
 */
import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { hexToBigInt, type Hex } from "viem";

import { network } from "../network.ts";
import {
  corrupt,
  Encoding,
  flatten,
  randomContent,
  randomRoot,
  rng,
  type Sh,
} from "./abi.ts";
import { leanModel } from "./lean.ts";

const SEEDS = Number(process.env.FORMAL_SEEDS ?? 4);
const PER_SEED = Number(process.env.FORMAL_CASES ?? 150);

const connection = await network.create();
const scanner = await connection.viem.deployContract("MockAbiScanner");

const MASK_40 = (1n << 40n) - 1n;

/** A slot word, in the driver's notation, with offsets relative to `data`. */
function showSlot(word: Hex, dataOffset: bigint): string {
  const w = hexToBigInt(word);
  if (w === 0n) return "-";
  const len = w & MASK_40;
  const off = ((w >> 40n) & MASK_40) - dataOffset;
  const end = (w >> 80n) & MASK_40;
  const start = (w >> 120n) & MASK_40;
  return `${(w >> 160n) & 1n ? "s" : "r"}:${off}:${len}:${start}:${end}`;
}

function query(
  cmd: string,
  root: Sh,
  captures: number[],
  data: Hex,
  extra: number[] = [],
) {
  const flat = flatten(root);
  const triples = flat.map(
    (n) => `${n.encoding} ${n.parent} ${n.leadingBytes}`,
  );
  return [
    cmd,
    flat.length,
    ...triples,
    captures.join(",") || "-",
    data,
    ...extra,
  ].join(" ");
}

async function onChain(
  root: Sh,
  captures: number[],
  data: Hex,
  element?: [number, number],
) {
  const shapes = flatten(root);
  const [ok, slots, dataOffset] = element
    ? await scanner.read.scanElement([
        shapes,
        captures,
        data,
        BigInt(element[0]),
        BigInt(element[1]),
      ])
    : await scanner.read.scan([shapes, captures, data]);
  return [ok ? "1" : "0", ...slots.map((s) => showSlot(s, dataOffset))].join(
    " ",
  );
}

/** Captured arrays the scan recorded (index, element count). */
function scannedArrays(root: Sh, answer: string) {
  const shapes = flatten(root);
  return answer
    .split(" ")
    .slice(1)
    .flatMap((slot, index) => {
      const m = slot.match(/^r:\d+:\d+:\d+:(\d+)$/);
      return m && shapes[index].encoding === Encoding.Array && Number(m[1]) > 0
        ? [{ index, count: Number(m[1]) }]
        : [];
    });
}

describe("AbiScanner — Lean transcription", { skip: !leanModel }, () => {
  after(async () => {
    await connection.close();
  });

  for (let seed = 1; seed <= SEEDS; seed++) {
    it(`agrees on random shapes and calldata (seed ${seed})`, async () => {
      const r = rng(seed);
      let accepted = 0;
      let elements = 0;
      for (let i = 0; i < PER_SEED; i++) {
        const root = randomRoot(r, 3);
        const canonical = randomContent(r, root);
        // Which shapes the rules read: none, all, or a random share
        const share = r.pick([0, 0.15, 0.5, 1]);
        const captures = flatten(root).flatMap((_, j) =>
          r.next() < share ? [j] : [],
        );
        for (const data of [
          canonical,
          corrupt(r, canonical),
          corrupt(r, canonical),
        ]) {
          const expected = await leanModel!.query(
            query("sc", root, captures, data),
          );
          const actual = await onChain(root, captures, data);
          assert.equal(
            actual,
            expected,
            `shape ${JSON.stringify(root)} captures ${captures} data ${data}`,
          );
          if (actual.startsWith("1")) accepted++;

          // Every element of every scanned array, as Some/Every visit them
          for (const { index, count } of scannedArrays(root, actual)) {
            const idx = r.int(count);
            const e = await leanModel!.query(
              query("se", root, captures, data, [index, idx]),
            );
            assert.equal(await onChain(root, captures, data, [index, idx]), e);
            elements++;
          }
        }
        // Completeness: the canonical encoding is accepted
        assert.equal(
          (await onChain(root, captures, canonical))[0],
          "1",
          `rejected canonical ${canonical}`,
        );
      }
      assert.ok(accepted > PER_SEED, `too few accepted cases: ${accepted}`);
      assert.ok(elements > 0);
      console.log(
        `seed ${seed}: ${PER_SEED * 3} scans, ${accepted} accepted, ${elements} element scans`,
      );
    });
  }
});
