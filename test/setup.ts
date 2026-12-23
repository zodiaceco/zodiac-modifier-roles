import { toFunctionSelector, zeroHash } from "viem";
import type { Address, Hex } from "viem";
import {
  deployMastercopy,
  deployProxy,
} from "@zodiaceco/core-contracts/tooling";

import { Evaluator, Roles } from "../artifacts/contracts.ts";
import type { RolesContract } from "./utils.ts";
import type { Connection } from "./network.ts";
import { deploySafe, multiSend, type SafeVersion } from "./safe.ts";
import { flattenCondition, type Condition } from "./evaluator/helpers.ts";

export function createSetup(connection: Connection) {
  const { viem, provider } = connection;
  let saltNonce = 0n;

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

  /** The Roles mastercopy, deployed as in a release. */
  async function deployRolesMastercopy() {
    const { address } = await deployMastercopy({
      bytecode: Roles.bytecode,
      constructorArgs: { types: [], values: [] },
      salt: zeroHash,
      provider,
    });
    return viem.getContractAt("Roles", address);
  }

  /** A Roles proxy. To execute, it must be enabled as a module on `target`. */
  async function deployRolesMod(
    owner: Address,
    avatar: Address,
    target: Address,
    evaluatorAddress?: Address,
  ): Promise<RolesContract> {
    const evaluator = evaluatorAddress ?? (await deployEvaluator()).address;
    const mastercopy = await deployRolesMastercopy();
    const { address } = await deployProxy({
      mastercopy: mastercopy.address,
      setupArgs: {
        types: ["address", "address", "address", "address"],
        values: [owner, avatar, target, evaluator],
      },
      saltNonce: saltNonce++,
      provider,
    });
    return viem.getContractAt("Roles", address);
  }

  /** Registers MultiSend and its unwrapper on `roles` (as its owner). */
  async function registerMultiSend(roles: RolesContract) {
    const unwrapper = await viem.deployContract("MultiSendUnwrapper");
    await roles.write.setTransactionUnwrapper([
      multiSend.address,
      toFunctionSelector("multiSend(bytes)"),
      unwrapper.address,
    ]);
    return { multisend: multiSend, unwrapper };
  }

  return {
    deployEvaluator,
    deployRolesMastercopy,
    deployRolesMod,
    deploySafe: (version?: SafeVersion) => deploySafe(connection, version),
    registerMultiSend,
    packCondition,
  };
}
