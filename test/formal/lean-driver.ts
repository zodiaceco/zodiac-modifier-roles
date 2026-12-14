/**
 * The Lean driver of `formal/MultiSend` and `formal/EndToEnd`
 * (`formal/DiffMultiSend.lean`), and a seeded random generator, for the
 * differential tests in this directory.
 *
 * Build the driver with `cd formal && lake build multisend-model`; without
 * it, the tests are skipped.
 */
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import path from "node:path";

export const LEAN_BIN = path.resolve(
  import.meta.dir,
  "../../formal/.lake/build/bin/multisend-model",
);
export const hasLean = existsSync(LEAN_BIN);

/** Runs the driver on `lines`, one answer per line. */
export function lean(lines: string[]): string[] {
  const r = spawnSync(LEAN_BIN, {
    input: lines.join("\n") + "\n",
    maxBuffer: 1 << 30,
  });
  if (r.status !== 0) {
    throw new Error(`Lean driver failed: ${r.stderr?.toString()}`);
  }
  const out = r.stdout.toString().trimEnd().split("\n");
  if (out.length !== lines.length) {
    throw new Error(
      `Lean driver: ${lines.length} queries, ${out.length} answers`,
    );
  }
  if (out.includes("bad-input")) {
    throw new Error(
      `Lean driver rejected query ${lines[out.indexOf("bad-input")]}`,
    );
  }
  return out;
}

function mulberry32(seed: number) {
  return () => {
    seed |= 0;
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

export function makeGen(seed: number) {
  const rand = mulberry32(seed);
  const int = (n: number) => Math.floor(rand() * n);
  const chance = (p: number) => rand() < p;
  const pick = <T>(xs: readonly T[]): T => xs[int(xs.length)];
  const randHex = (n: number): `0x${string}` =>
    `0x${Array.from({ length: n }, () =>
      int(256).toString(16).padStart(2, "0"),
    ).join("")}`;
  return { int, chance, pick, randHex };
}
