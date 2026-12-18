import { encodePacked } from "viem";
import type { Address, Hex } from "viem";
import type { ContractOf } from "./network.ts";

export type RolesContract = ContractOf<"Roles">;

export interface MetaTransaction {
  to: Address;
  value: bigint | number;
  data: Hex;
  operation: number;
}

export enum ExecutionOptions {
  None = 0,
  Send,
  DelegateCall,
  Both,
}

export const encodeMultisendPayload = (txs: MetaTransaction[]): Hex => {
  return ("0x" +
    txs
      .map((tx) =>
        encodePacked(
          ["uint8", "address", "uint256", "uint256", "bytes"],
          [
            tx.operation,
            tx.to,
            BigInt(tx.value),
            BigInt((tx.data.length - 2) / 2),
            tx.data,
          ],
        ).slice(2),
      )
      .join("")) as Hex;
};
