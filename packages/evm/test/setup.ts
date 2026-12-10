import { randomBytes } from "node:crypto";
import { encodeFunctionData, parseAbi, toFunctionSelector, toHex } from "viem";
import type { Abi, AbiFunction, Address, Hex } from "viem";
import { deployFactories } from "@zodiaceco/core-contracts/tooling";

import {
  ExecutionOptions,
  packConditions,
  type ConditionFlat,
  type EvaluatorContract,
  type RolesContract,
} from "./utils.ts";
import type { Connection } from "./network.ts";

export type { EvaluatorContract };

type InvokeOptions = { value?: bigint | number; operation?: number };

/**
 * Factory options for the contracts that link the Integrity library
 * (Evaluator, and the mocks that call it), with a freshly deployed one.
 */
export async function linkIntegrity(viem: Connection["viem"]) {
  const integrity = await viem.deployContract("Integrity");
  return { libraries: { Integrity: integrity.address } };
}

/**
 * Packs conditions as `Evaluator.pack` does, but without Integrity, for the
 * `allow*` setters: covers how trees that Integrity rejects are read.
 */
export async function packConditionsUnchecked(
  viem: Connection["viem"],
  conditions: ConditionFlat[],
): Promise<Hex> {
  const mock = await viem.deployContract(
    "MockPackerUnpacker",
    [],
    await linkIntegrity(viem),
  );
  return mock.read.packUnchecked([conditions]);
}

export function createSetup({ viem, provider }: Connection) {
  async function deployEvaluator(): Promise<EvaluatorContract> {
    return viem.deployContract("Evaluator", [], await linkIntegrity(viem));
  }

  async function deployRolesMod(
    owner: Address,
    avatar: Address,
    target: Address,
    evaluatorAddress?: Address,
  ): Promise<RolesContract> {
    await deployFactories({ provider });

    const evaluator = evaluatorAddress ?? (await deployEvaluator()).address;
    return viem.deployContract("Roles", [owner, avatar, target, evaluator]);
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

  async function setupTestContract() {
    const [owner, member] = await viem.getWalletClients();

    const avatar = await viem.deployContract("TestAvatar");
    const testContract = await viem.deployContract("TestContract");
    const evaluator = await deployEvaluator();
    const roles = await deployRolesMod(
      owner.account.address,
      avatar.address,
      avatar.address,
      evaluator.address,
    );

    const testContractAddress = testContract.address;
    const roleKey = toHex(randomBytes(32));

    await roles.write.grantRole([member.account.address, roleKey, 0n, 0n, 0n]);
    await roles.write.setDefaultRole([member.account.address, roleKey]);
    await roles.write.scopeTarget([roleKey, testContractAddress]);

    const allowTarget = async (
      conditions: ConditionFlat[],
      options = ExecutionOptions.None,
    ) =>
      roles.write.allowTarget([
        roleKey,
        testContractAddress,
        await packConditions(conditions),
        options,
      ]);

    return {
      roles,
      evaluator,
      owner,
      member,
      testContract,
      testContractAddress,
      roleKey,
      allowTarget,
    };
  }

  function setupFn(signature: string) {
    const abi = parseAbi([signature]) as Abi;
    const fn = abi[0] as AbiFunction;
    const selector = toFunctionSelector(fn);
    const arity = fn.inputs.length;

    return async function fixture() {
      const base = await setupTestContract();
      const { roles, member, testContractAddress, roleKey } = base;

      const allowFunction = async (
        conditions: ConditionFlat[],
        options = ExecutionOptions.None,
      ) =>
        roles.write.allowFunction([
          roleKey,
          testContractAddress,
          selector,
          await packConditions(conditions),
          options,
        ]);

      const invoke = (...args: unknown[]) => {
        const options =
          args.length > arity ? (args[arity] as InvokeOptions) : undefined;
        return roles.write.execTransactionFromModule(
          [
            testContractAddress,
            BigInt(options?.value ?? 0),
            encodeFunctionData({
              abi: [fn],
              functionName: fn.name,
              args: args.slice(0, arity),
            }),
            options?.operation ?? 0,
          ],
          { account: member.account },
        );
      };

      return { ...base, fn, selector, allowFunction, invoke };
    };
  }

  return {
    deployEvaluator,
    deployRolesMod,
    deployMultiSend,
    setupTestContract,
    setupFn,
  };
}
