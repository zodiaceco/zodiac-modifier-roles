import { encodeFunctionData, type Address, type Hex } from "viem";
import { Roles } from "../../artifacts/contracts.ts";

export const ENTRYPOINTS = [
  "execTransactionFromModule",
  "execTransactionFromModuleReturnData",
  "execTransactionWithRole",
] as const;
export type Entrypoint = (typeof ENTRYPOINTS)[number];

/** The IAvatar entrypoints use the caller's default role. */
export function encodeEntrypoint(
  entrypoint: Entrypoint,
  call: {
    to: Address;
    value?: bigint;
    data: Hex;
    operation?: number;
    roleKey: Hex;
  },
): Hex {
  const { to, value = 0n, data, operation = 0, roleKey } = call;
  return encodeFunctionData({
    abi: Roles.abi,
    functionName: entrypoint,
    args:
      entrypoint === "execTransactionWithRole"
        ? [to, value, data, operation, roleKey]
        : [to, value, data, operation],
  });
}
