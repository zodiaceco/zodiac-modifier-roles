/**
 * The networks `deploy-mastercopy` and `verify-mastercopy` run against, and an
 * EIP-1193 provider that signs with the configured account. The release goes
 * out on these chains first; zodiac deploys it to the others.
 *
 * Usage: `<script> <network | rpc url>`. The account is `PK`, or else the
 * first account of `MNEMONIC`, read from the environment or `.env`.
 */
import { createWalletClient, http, type Hex } from "viem";
import { mnemonicToAccount, privateKeyToAccount } from "viem/accounts";
import type { EIP1193Provider } from "@gnosis-guild/zodiac-core";

const { INFURA_KEY, PK, MNEMONIC } = process.env;

const infura = (subdomain: string) =>
  INFURA_KEY ? `https://${subdomain}.infura.io/v3/${INFURA_KEY}` : "";

export const networks: Record<string, string> = {
  arbitrum: "https://arb1.arbitrum.io/rpc",
  base: "https://mainnet.base.org",
  gnosis: "https://rpc.gnosischain.com",
  mainnet: infura("mainnet"),
  optimism: "https://mainnet.optimism.io",
  sepolia: infura("sepolia"),
};

/** The RPC url of the network named on the command line. */
export function rpcUrlFromArgs(): string {
  const [arg] = process.argv.slice(2);
  if (arg && /^https?:\/\//.test(arg)) return arg;
  if (arg && arg in networks) {
    if (!networks[arg]) {
      throw new Error(`INFURA_KEY is not set, which ${arg} needs`);
    }
    return networks[arg];
  }
  throw new Error(
    `Usage: <script> <network | rpc url>, with network one of: ${Object.keys(networks).join(", ")}`,
  );
}

function createWallet(url: string) {
  const account = PK
    ? privateKeyToAccount((PK.startsWith("0x") ? PK : `0x${PK}`) as Hex)
    : mnemonicToAccount(
        MNEMONIC ||
          "candy maple cake sugar pudding cream honey rich smooth crumble sweet treat",
      );
  return createWalletClient({ account, transport: http(url) });
}

/** A provider for `url` that signs transactions with the configured account. */
export function createProvider(url: string): EIP1193Provider {
  const transport = http(url)({ retryCount: 3 });
  let wallet: ReturnType<typeof createWallet> | undefined;

  return {
    request: async ({ method, params }) => {
      if (method !== "eth_sendTransaction") {
        return transport.request({ method, params } as any);
      }
      wallet ??= createWallet(url);
      const [{ to, data, value, gas, gasLimit }] = params as [
        Record<string, Hex | undefined>,
      ];
      const limit = gas ?? gasLimit;
      return wallet.sendTransaction({
        chain: null,
        to,
        data,
        value: value === undefined ? undefined : BigInt(value),
        gas: limit === undefined ? undefined : BigInt(limit),
      });
    },
  };
}
