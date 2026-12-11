/**
 * A private anvil chain per test file, exposed with the shape the specs use:
 * `viem` (deploy and read contracts, wallet and public clients, assertions)
 * and `networkHelpers` (fixtures and time travel).
 */
import { spawn, type ChildProcess } from "node:child_process";
import { createServer } from "node:net";

import {
  createPublicClient,
  createTestClient,
  createWalletClient,
  custom,
  getAddress,
  getContract,
  http,
  numberToHex,
  type Abi,
  type Address,
  type ContractConstructorArgs,
  type GetContractReturnType,
  type Hash,
  type Hex,
} from "viem";
import { foundry } from "viem/chains";
import type { EIP1193Provider } from "@zodiaceco/core-contracts";

import * as contracts from "../build/contracts.ts";
import { linkBytecode } from "../scripts/link.ts";
import { createAssertions } from "./assertions.ts";

type Contracts = typeof contracts;
export type ContractName = keyof Contracts;
type AbiOf<N extends ContractName> = Contracts[N]["abi"];

const chain = foundry;

// viem polls for receipts; its default 4s interval would make every
// `waitForTransactionReceipt` take 4s.
const pollingInterval = 10;

// Every transaction is sent with a fixed, generous gas limit. anvil's estimate only covers the outer call: an inner call that
// runs out of gas fails without reverting it (an avatar reporting
// `success: false`), so an estimated limit would make such calls fail
// silently.
const WALLET_GAS = 15_000_000n;

export type PublicClient = Awaited<ReturnType<typeof create>>["publicClient"];
export type WalletClient = Awaited<
  ReturnType<typeof create>
>["walletClients"][number];
export type ContractOf<N extends ContractName> = GetContractReturnType<
  AbiOf<N>,
  { public: PublicClient; wallet: WalletClient }
>;
export type Connection = Awaited<ReturnType<typeof createConnection>>;

type Options = {
  client?: { wallet?: WalletClient };
  libraries?: Record<string, Address>;
};

export const network = { create: createConnection };

async function create() {
  const url = await spawnAnvil();
  const rpc = http(url)({ chain, retryCount: 0 });
  const transport = createTransport(rpc);

  const publicClient = createPublicClient({
    chain,
    transport,
    pollingInterval,
  });
  const testClient = createTestClient({
    chain,
    transport,
    mode: "anvil",
    pollingInterval,
  });
  const accounts = await createWalletClient({
    chain,
    transport,
  }).getAddresses();
  const walletClients = accounts.map((account) =>
    createWalletClient({ account, chain, transport, pollingInterval }),
  );
  return { url, publicClient, testClient, walletClients };
}

async function createConnection() {
  const { url, publicClient, testClient, walletClients } = await create();

  function getContractAt<N extends ContractName>(
    name: N,
    address: Address,
    { client: { wallet = walletClients[0] } = {} }: Options = {},
  ): ContractOf<N> {
    return getContract({
      abi: contracts[name].abi as Abi,
      address,
      client: { public: publicClient, wallet },
    }) as unknown as ContractOf<N>;
  }

  /** Sends the deployment of `name`, linking `options.libraries`. */
  async function sendDeploymentTransaction<N extends ContractName>(
    name: N,
    args?: ContractConstructorArgs<AbiOf<N>>,
    options: Options = {},
  ) {
    const wallet = options.client?.wallet ?? walletClients[0];
    const { abi, bytecode, linkReferences } = contracts[name];
    const hash = await wallet.deployContract({
      abi: abi as Abi,
      bytecode: linkBytecode(bytecode, linkReferences, options.libraries),
      args: (args ?? []) as unknown[],
    });
    const { contractAddress, status } =
      await publicClient.waitForTransactionReceipt({ hash });
    if (status !== "success" || !contractAddress) {
      throw new Error(`Deploying ${name} failed`);
    }
    return {
      contract: getContractAt(name, getAddress(contractAddress), options),
      deploymentTransaction: await publicClient.getTransaction({ hash }),
    };
  }

  /** Deploys `name` and waits for it to be mined. */
  async function deployContract<N extends ContractName>(
    name: N,
    args?: ContractConstructorArgs<AbiOf<N>>,
    options: Options = {},
  ): Promise<ContractOf<N>> {
    return (await sendDeploymentTransaction(name, args, options)).contract;
  }

  const fixtures: { fixture: Function; id: Hex; result: unknown }[] = [];

  /**
   * Runs `fixture` once and snapshots the chain. Every later call reverts to
   * that snapshot and returns the same result, so each test starts from the
   * same state without paying for the setup again.
   *
   * Reverting discards snapshots taken after it, so fixtures loaded later than
   * this one run again the next time they are used.
   */
  async function loadFixture<T>(fixture: () => Promise<T>): Promise<T> {
    if (fixture.name === "") {
      throw new Error(
        "loadFixture needs a named function: an inline one is a new fixture on every call",
      );
    }
    const index = fixtures.findIndex((entry) => entry.fixture === fixture);
    if (index === -1) {
      const result = await fixture();
      fixtures.push({ fixture, id: await testClient.snapshot(), result });
      return result;
    }
    const entry = fixtures[index];
    await testClient.revert({ id: entry.id });
    entry.id = await testClient.snapshot();
    fixtures.splice(index + 1);
    return entry.result as T;
  }

  const time = {
    /** Timestamp of the latest block. */
    async latest() {
      return Number((await publicClient.getBlock()).timestamp);
    },
    /** Mines a block `seconds` after the latest one. */
    async increase(seconds: number | bigint) {
      const timestamp = (await time.latest()) + Number(seconds);
      await time.increaseTo(timestamp);
      return timestamp;
    },
    /** Mines a block at `timestamp`. */
    async increaseTo(timestamp: number | bigint) {
      await time.setNextBlockTimestamp(timestamp);
      await testClient.mine({ blocks: 1 });
    },
    /** Sets the timestamp of the next block, without mining it. */
    async setNextBlockTimestamp(timestamp: number | bigint) {
      await testClient.setNextBlockTimestamp({ timestamp: BigInt(timestamp) });
    },
  };

  /**
   * EIP-1193 provider for the chain. Transactions without a `from` are sent
   * from the first account: anvil's dev accounts are unlocked, so the node
   * signs, as a wallet would.
   */
  const provider: EIP1193Provider = {
    request: ({ method, params }) => {
      if (method === "eth_sendTransaction") {
        const [transaction] = params as [Record<string, unknown>];
        params = [{ from: walletClients[0].account.address, ...transaction }];
      }
      return publicClient.request({ method, params } as any);
    },
  };

  const viem = {
    deployContract,
    sendDeploymentTransaction,
    getContractAt,
    getPublicClient: async () => publicClient,
    getTestClient: async () => testClient,
    getWalletClients: async () => walletClients,
    assertions: createAssertions(publicClient),
  };

  return {
    viem,
    networkHelpers: { loadFixture, time },
    provider,
    close: async () => stopAnvil(url),
  };
}

/**
 * Transactions behave as on an in-process node: a transaction that reverts
 * is rejected when sent, and one that is sent is mined by the time its
 * hash is returned.
 *  - anvil mines reverting transactions, dropping the revert data. Gas
 *    estimation fails on them instead, with the revert data on the error,
 *    which is what the assertions decode. One that still gets mined and
 *    reverts is rejected with the revert data from its trace.
 *  - anvil answers before the block exists, so a read or snapshot right after
 *    a write could still see the state before it.
 */
function createTransport(rpc: ReturnType<ReturnType<typeof http>>) {
  const nextTimestamp = createClock(rpc);
  return custom(
    {
      async request({ method, params }) {
        if (method === "evm_setNextBlockTimestamp") {
          nextTimestamp.set(BigInt(params[0]));
        } else if (method === "evm_revert") {
          const result = await rpc.request({ method, params });
          await nextTimestamp.rewind();
          return result;
        } else if (MINING.has(method)) {
          await nextTimestamp.prepare();
        }
        if (method !== "eth_sendTransaction") {
          const result = await rpc.request({ method, params });
          if (MINING.has(method)) nextTimestamp.mined();
          return result;
        }
        const transaction = { ...params[0], gas: numberToHex(WALLET_GAS) };
        await rpc.request({ method: "eth_estimateGas", params: [transaction] });
        const hash: Hash = await rpc.request({ method, params: [transaction] });
        nextTimestamp.mined();
        let receipt: { status: Hex } | null;
        while (
          !(receipt = await rpc.request({
            method: "eth_getTransactionReceipt",
            params: [hash],
          }))
        ) {
          await new Promise((resolve) => setTimeout(resolve, 1));
        }
        // Estimation runs against a pending block, which can differ from the
        // one the transaction is mined in (its timestamp, say). If it passed
        // there but reverted when mined, reject it all the same.
        if (receipt.status === "0x0") {
          const { output }: { output?: Hex } = await rpc.request({
            method: "debug_traceTransaction",
            params: [hash, { tracer: "callTracer" }],
          } as any);
          throw Object.assign(new Error("execution reverted"), {
            code: 3,
            data: output ?? "0x",
          });
        }
        return hash;
      },
    },
    { retryCount: 0 },
  );
}

const MINING = new Set([
  "eth_sendTransaction",
  "eth_sendRawTransaction",
  "evm_mine",
  "anvil_mine",
]);

/**
 * Block timestamps as on an in-process node: every block is at least a second
 * after the previous one. anvil gives blocks mined within the same second the
 * same timestamp, so a deadline of "the latest block" would not have passed
 * in the next one.
 *
 * Before anything that mines, the next block's timestamp is set to the later
 * of the clock and one past the latest block, unless one was set explicitly.
 * The clock runs on wall time, offset by explicitly set timestamps, and
 * rewinds with snapshot reverts.
 */
function createClock(rpc: ReturnType<ReturnType<typeof http>>) {
  const now = () => BigInt(Math.floor(Date.now() / 1000));
  let offset = 0n;
  let explicit = false;
  const latestTimestamp = async () => {
    const { timestamp }: { timestamp: Hex } = await rpc.request({
      method: "eth_getBlockByNumber",
      params: ["latest", false],
    });
    return BigInt(timestamp);
  };
  return {
    set(timestamp: bigint) {
      offset = timestamp - now();
      explicit = true;
    },
    /**
     * After a revert, continues the clock from the latest block. anvil keeps
     * its own clock where it was, refusing timestamps below it.
     */
    async rewind() {
      explicit = false;
      const latest = await latestTimestamp();
      offset = latest - now();
      await rpc.request({
        method: "anvil_setTime",
        params: [numberToHex(latest)],
      });
    },
    async prepare() {
      if (explicit) return;
      const next = now() + offset;
      const min = (await latestTimestamp()) + 1n;
      await rpc.request({
        method: "evm_setNextBlockTimestamp",
        params: [numberToHex(next > min ? next : min)],
      });
    },
    mined() {
      explicit = false;
    },
  };
}

const processes = new Map<string, ChildProcess>();

// A test file that crashes never reaches its `after` hook. Don't leave its
// anvil running.
process.on("exit", () => {
  for (const anvil of processes.values()) anvil.kill();
});

function stopAnvil(url: string) {
  processes.get(url)?.kill();
  processes.delete(url);
}

async function spawnAnvil(): Promise<string> {
  const port = await freePort();
  const url = `http://127.0.0.1:${port}`;
  let output = "";
  const anvil = spawn(
    "anvil",
    [
      "--port",
      String(port),
      "--hardfork",
      "cancun",
      "--accounts",
      "20",
      "--code-size-limit",
      String(2 ** 32),
      // anvil predeploys Nick's factory, which deployFactories has to deploy.
      "--disable-default-create2-deployer",
    ],
    { stdio: ["ignore", "ignore", "pipe"] },
  );
  anvil.stderr!.on("data", (chunk) => (output += chunk));

  let exited: Error | undefined;
  anvil.on("error", (error) => {
    exited = new Error(
      `Could not start anvil (install it with foundryup): ${error.message}`,
    );
  });
  anvil.on("exit", (code, signal) => {
    processes.delete(url);
    exited ??= new Error(
      `anvil exited (${signal ? `signal ${signal}` : `code ${code}`})\n${output}`,
    );
  });
  processes.set(url, anvil);

  const deadline = Date.now() + 10_000;
  for (;;) {
    if (exited) throw exited;
    if (Date.now() > deadline) {
      stopAnvil(url);
      throw new Error(`Timed out waiting for anvil to start\n${output}`);
    }
    try {
      const response = await fetch(url, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId" }),
      });
      if (response.ok) break;
    } catch {}
    await new Promise((resolve) => setTimeout(resolve, 20));
  }

  // Don't keep the test process alive: the exit handler stops anvil.
  anvil.unref();
  (anvil.stderr as unknown as { unref(): void }).unref();
  return url;
}

function freePort(): Promise<number> {
  return new Promise((resolve, reject) => {
    const server = createServer();
    server.unref();
    server.on("error", reject);
    server.listen(0, "127.0.0.1", () => {
      const { port } = server.address() as { port: number };
      server.close(() => resolve(port));
    });
  });
}
