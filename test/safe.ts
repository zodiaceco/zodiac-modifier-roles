import {
  concatHex,
  encodeFunctionData,
  pad,
  parseAbi,
  parseEventLogs,
  zeroAddress,
  type Address,
  type Hex,
} from "viem";

import { MULTI_SEND, SAFES } from "./genesis.ts";
import type { Connection } from "./network.ts";

export type SafeVersion = keyof typeof SAFES;

export const safeAbi = parseAbi([
  "function setup(address[] owners, uint256 threshold, address to, bytes data, address fallbackHandler, address paymentToken, uint256 payment, address paymentReceiver)",
  "function execTransaction(address to, uint256 value, bytes data, uint8 operation, uint256 safeTxGas, uint256 baseGas, uint256 gasPrice, address gasToken, address refundReceiver, bytes signatures) payable returns (bool success)",
  "function execTransactionFromModule(address to, uint256 value, bytes data, uint8 operation) returns (bool success)",
  "function enableModule(address module)",
  "function domainSeparator() view returns (bytes32)",
  "function signedMessages(bytes32 msgHash) view returns (uint256)",
  // through the fallback handler
  "function isValidSignature(bytes32 digest, bytes signature) view returns (bytes4)",
  "function simulate(address target, bytes data) returns (bytes)",
]);

const proxyFactoryAbi = parseAbi([
  "function createProxyWithNonce(address singleton, bytes initializer, uint256 saltNonce) returns (address proxy)",
]);
// 1.3.0 does not index `proxy`
const proxyCreationAbis = [
  parseAbi(["event ProxyCreation(address proxy, address singleton)"]),
  parseAbi(["event ProxyCreation(address indexed proxy, address singleton)"]),
];

export const multiSend = {
  address: MULTI_SEND.address,
  abi: parseAbi(["function multiSend(bytes transactions) payable"]),
};

let saltNonce = 0n;

/** Deploys a Safe through its proxy factory, owned by the first account. */
export async function deploySafe(
  { viem }: Connection,
  version: SafeVersion = "1.4.1",
) {
  const { singleton, proxyFactory, fallbackHandler } = SAFES[version];
  const [owner] = await viem.getWalletClients();
  const publicClient = await viem.getPublicClient();

  const hash = await owner.writeContract({
    address: proxyFactory.address,
    abi: proxyFactoryAbi,
    functionName: "createProxyWithNonce",
    args: [
      singleton.address,
      encodeFunctionData({
        abi: safeAbi,
        functionName: "setup",
        args: [
          [owner.account.address],
          1n,
          zeroAddress,
          "0x",
          fallbackHandler.address,
          zeroAddress,
          0n,
          zeroAddress,
        ],
      }),
      saltNonce++,
    ],
  });
  const { logs } = await publicClient.getTransactionReceipt({ hash });
  const [{ args }] = proxyCreationAbis.flatMap((abi) =>
    parseEventLogs({ abi, logs }),
  );
  const address = args.proxy;

  // The owner is the sender, which counts as its approval (`v` is 1)
  const signature = concatHex([pad(owner.account.address), pad("0x"), "0x01"]);

  /** Failed calls revert with GS013 on 1.3.0/1.4.1. 1.5.0 bubbles the inner revert. */
  const exec = (
    to: Address,
    data: Hex,
    { value = 0n, operation = 0 }: { value?: bigint; operation?: number } = {},
  ) =>
    owner.writeContract({
      address,
      abi: safeAbi,
      functionName: "execTransaction",
      args: [
        to,
        value,
        data,
        operation,
        0n,
        0n,
        0n,
        zeroAddress,
        zeroAddress,
        signature,
      ],
    });

  const enableModule = (module: Address) =>
    exec(
      address,
      encodeFunctionData({
        abi: safeAbi,
        functionName: "enableModule",
        args: [module],
      }),
    );

  return { address, abi: safeAbi, exec, enableModule };
}
