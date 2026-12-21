import { toFunctionSelector } from "viem";
import type { Address, Hex } from "viem";
import {
  deployFactories,
  deployProxy,
} from "@zodiaceco/core-contracts/tooling";

import { Evaluator } from "../artifacts/contracts.ts";
import type { RolesContract } from "./utils.ts";
import type { Connection } from "./network.ts";
import { flattenCondition, type Condition } from "./evaluator/helpers.ts";

export function createSetup({ viem, provider }: Connection) {
  async function deployEvaluator() {
    return viem.deployContract("Evaluator");
  }

  /**
   * Validates and packs a condition with `Evaluator.pack`, for the `allow*`
   * setters. `pack` is pure, so it is read from the bytecode: nothing is
   * deployed or mined.
   */
  async function packCondition(condition: Condition): Promise<Hex> {
    const publicClient = await viem.getPublicClient();
    return publicClient.readContract({
      abi: Evaluator.abi,
      code: Evaluator.bytecode,
      functionName: "pack",
      args: [flattenCondition(condition)],
    });
  }

  async function deployRolesMod(
    owner: Address,
    avatar: Address,
    target: Address,
    evaluatorAddress?: Address,
  ): Promise<RolesContract> {
    await deployFactories({ provider });

    const evaluator = evaluatorAddress ?? (await deployEvaluator()).address;
    const mastercopy = await viem.deployContract("Roles");
    const { address } = await deployProxy({
      mastercopy: mastercopy.address,
      setupArgs: {
        types: ["address", "address", "address", "address"],
        values: [owner, avatar, target, evaluator],
      },
      saltNonce: 0n,
      provider,
    });
    return viem.getContractAt("Roles", address);
  }

  /** MultiSend and its unwrapper, registered on `roles` (as its owner). */
  async function deployMultiSend(roles: RolesContract) {
    const multisend = await viem.deployContract("MultiSend");
    const unwrapper = await viem.deployContract("MultiSendUnwrapper");
    await roles.write.setTransactionUnwrapper([
      multisend.address,
      toFunctionSelector("multiSend(bytes)"),
      unwrapper.address,
    ]);
    return { multisend, unwrapper };
  }

  return { deployEvaluator, deployRolesMod, deployMultiSend, packCondition };
}
