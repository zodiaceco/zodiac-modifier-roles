/**
 * Shared by the allowance differential tests: the Lean driver
 * (`formal/DiffAllowance.lean`, exe `allowance-model`), a seeded generator,
 * and how the contracts' failures are named in the driver's answers.
 */
import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import path from "node:path";

import { decodeErrorResult, type Abi, type Hex } from "viem";

import { extractRevertData } from "../assertions.ts";

export const LEAN_BIN = path.resolve(
  import.meta.dirname,
  "../../formal/.lake/build/bin/allowance-model",
);

/** Build it with `cd formal && lake build allowance-model`. */
export const LEAN_BUILT = existsSync(LEAN_BIN);

/** Runs the driver on `lines`, one answer per line. */
export function lean(lines: string[]): string[] {
  const res = spawnSync(LEAN_BIN, [], {
    input: lines.join("\n") + "\n",
    encoding: "utf8",
    maxBuffer: 1 << 30,
  });
  if (res.status !== 0) throw new Error(res.stderr);
  return res.stdout.trim().split("\n");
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
  const randBig = (bits: number) => {
    let x = 0n;
    for (let i = 0; i < Math.ceil(bits / 16); i++)
      x = (x << 16n) | BigInt(int(1 << 16));
    return x % (1n << BigInt(bits));
  };
  return { int, chance, pick, randBig };
}

export const U128 = (1n << 128n) - 1n;
export const U256 = (1n << 256n) - 1n;
export const E18 = 10n ** 18n;

const PANIC_ARITHMETIC =
  "0x4e487b710000000000000000000000000000000000000000000000000000000000000011";

/**
 * The driver's name for a failed call: `panic` for an arithmetic panic,
 * `status:<n>` for `ConditionViolation(n)`, `exceeded` for Core's
 * `AllowanceExceeded`; anything else as `revert:<data>`.
 */
export function failureOf(error: unknown, abi: Abi): string {
  const data = extractRevertData(error);
  if (data === undefined) throw error;
  if (data === PANIC_ARITHMETIC) return "panic";
  try {
    const { errorName, args } = decodeErrorResult({ abi, data: data as Hex });
    if (errorName === "ConditionViolation") return `status:${args![0]}`;
    if (errorName === "AllowanceExceeded") return "exceeded";
  } catch {}
  return `revert:${data}`;
}
