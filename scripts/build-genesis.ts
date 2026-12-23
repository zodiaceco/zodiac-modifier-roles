/**
 * Writes `test/genesis.json`, the chain the tests start anvil from: the
 * contracts listed in `test/genesis.ts`, with their code read from a live
 * network and checked against the listed hashes.
 *
 * Usage: bun run build:genesis <network | rpc url>
 */
import { writeFileSync } from "node:fs";
import { join } from "node:path";

import { createPublicClient, http, keccak256, pad, type Hex } from "viem";

import { PREDEPLOYS } from "../test/genesis.ts";
import { rpcUrlFromArgs } from "./network.ts";

const client = createPublicClient({ transport: http(rpcUrlFromArgs()) });

const alloc: Record<string, object> = {};
for (const { address, codeHash, storage = {} } of PREDEPLOYS) {
  const code = (await client.getCode({ address })) ?? "0x";
  if (keccak256(code) !== codeHash) {
    throw new Error(`The code at ${address} does not match its listed hash`);
  }
  alloc[address] = {
    nonce: "0x1",
    balance: "0x0",
    code,
    storage: Object.fromEntries(
      Object.entries(storage).map((slot) => slot.map((x) => pad(x as Hex))),
    ),
  };
}

const genesis = {
  config: { chainId: 31337 },
  // Without one, the chain starts in 1970. 2026-01-01
  timestamp: "0x6955b900",
  alloc,
};
writeFileSync(
  join(import.meta.dirname, "..", "test", "genesis.json"),
  JSON.stringify(genesis, null, 2) + "\n",
);
console.log(`Wrote ${PREDEPLOYS.length} contracts to test/genesis.json`);
