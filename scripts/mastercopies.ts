/**
 * The contracts of a Roles release, as `scripts/compile.ts` built them into
 * `build/build-info.json`: what `deploy-mastercopy` deploys and
 * `verify-mastercopy` verifies.
 */
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";

import { zeroHash, type Address, type Hex } from "viem";
import { predictSingletonAddress } from "@zodiaceco/core-contracts";

const AddressOne = "0x0000000000000000000000000000000000000001";

type ConstructorArgs = { types: string[]; values: string[] };

export type MastercopyDeployment = {
  address: Address;
  bytecode: Hex;
  constructorArgs: ConstructorArgs;
  /** Fully qualified name, `sourceName:contractName`. */
  contract: string;
  contractName: string;
  salt: Hex;
};

type BuildInfo = {
  solcLongVersion: string;
  input: {
    language: string;
    sources: Record<string, { content: string }>;
    settings: Record<string, unknown>;
  };
  contracts: Record<string, { bytecode: Hex; sources: string[] }>;
};

const buildInfoPath = join(
  import.meta.dirname,
  "..",
  "build",
  "build-info.json",
);

export function readBuildInfo(): BuildInfo {
  if (!existsSync(buildInfoPath)) {
    throw new Error("No build/build-info.json: run `bun run build` first");
  }
  return JSON.parse(readFileSync(buildInfoPath, "utf8"));
}

/** The release, in deployment order. */
export function buildMastercopyDeployments(
  buildInfo = readBuildInfo(),
): MastercopyDeployment[] {
  const deployment = (
    contract: string,
    constructorArgs: ConstructorArgs = { types: [], values: [] },
  ): MastercopyDeployment => {
    const compiled = buildInfo.contracts[contract];
    if (!compiled) throw new Error(`${contract} is not in the build`);
    const { bytecode } = compiled;
    const salt = zeroHash;
    return {
      address: predictSingletonAddress({ bytecode, constructorArgs, salt }),
      bytecode,
      constructorArgs,
      contract,
      contractName: contract.split(":")[1],
      salt,
    };
  };

  return [
    deployment("contracts/evaluator-next/Evaluator.sol:Evaluator"),
    deployment(
      "contracts/periphery/unwrappers/MultiSendUnwrapper.sol:MultiSendUnwrapper",
    ),
    deployment(
      "contracts/periphery/signing/SignTypedMessageLib.sol:SignTypedMessageLib",
    ),
    deployment("contracts/Roles.sol:Roles", {
      types: ["address", "address", "address", "address"],
      values: [AddressOne, AddressOne, AddressOne, AddressOne],
    }),
  ];
}

/**
 * The contract as the explorer needs it: the compiler input it was built
 * with, cut down to the sources it imports.
 */
export function buildVerificationArtifact(
  deployment: MastercopyDeployment,
  buildInfo = readBuildInfo(),
) {
  const [sourceName] = deployment.contract.split(":");
  const { sources } = buildInfo.contracts[deployment.contract];

  const { input } = buildInfo;
  return {
    contractName: deployment.contractName,
    sourceName,
    compilerVersion: `v${buildInfo.solcLongVersion}`,
    compilerInput: {
      ...input,
      sources: Object.fromEntries(
        sources.map((source) => [source, input.sources[source]]),
      ),
    },
    address: deployment.address,
    constructorArgs: deployment.constructorArgs,
  };
}
