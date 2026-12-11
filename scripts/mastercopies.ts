/**
 * The contracts of a Roles release, as `scripts/compile.ts` built them into
 * `build/build-info.json`: what `deploy-mastercopy` deploys and
 * `verify-mastercopy` verifies.
 */
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";

import { zeroHash, type Address, type Hex } from "viem";
import { predictSingletonAddress } from "@zodiaceco/core-contracts";

import { linkBytecode, type LinkReferences } from "./link.ts";

const AddressOne = "0x0000000000000000000000000000000000000001";

type ConstructorArgs = { types: string[]; values: string[] };

export type MastercopyDeployment = {
  address: Address;
  bytecode: Hex;
  constructorArgs: ConstructorArgs;
  /** Fully qualified name, `sourceName:contractName`. */
  contract: string;
  contractName: string;
  libraries?: Record<string, string>;
  salt: Hex;
};

type BuildInfo = {
  solcLongVersion: string;
  input: {
    language: string;
    sources: Record<string, { content: string }>;
    settings: Record<string, unknown>;
  };
  contracts: Record<
    string,
    { bytecode: Hex; linkReferences: LinkReferences; sources: string[] }
  >;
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

/** The release, in deployment order: a library before the contract that links it. */
export function buildMastercopyDeployments(
  buildInfo = readBuildInfo(),
): MastercopyDeployment[] {
  const deployment = (
    contract: string,
    constructorArgs: ConstructorArgs = { types: [], values: [] },
    libraries?: Record<string, string>,
  ): MastercopyDeployment => {
    const compiled = buildInfo.contracts[contract];
    if (!compiled) throw new Error(`${contract} is not in the build`);
    const bytecode = linkBytecode(
      compiled.bytecode,
      compiled.linkReferences,
      libraries,
    );
    const salt = zeroHash;
    return {
      address: predictSingletonAddress({ bytecode, constructorArgs, salt }),
      bytecode,
      constructorArgs,
      contract,
      contractName: contract.split(":")[1],
      libraries,
      salt,
    };
  };

  const integrity = deployment("contracts/evaluator/Integrity.sol:Integrity");
  // Evaluator links Integrity: its bytecode, and so its address, depend on
  // where Integrity is deployed.
  const evaluator = deployment(
    "contracts/evaluator/Evaluator.sol:Evaluator",
    undefined,
    { Integrity: integrity.address },
  );

  return [
    integrity,
    evaluator,
    deployment(
      "contracts/periphery/AvatarIsOwnerOfERC721.sol:AvatarIsOwnerOfERC721",
    ),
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
 * with, cut down to the sources it imports, with the addresses of its linked
 * libraries.
 */
export function buildVerificationArtifact(
  deployment: MastercopyDeployment,
  buildInfo = readBuildInfo(),
) {
  const [sourceName] = deployment.contract.split(":");
  const { sources, linkReferences } = buildInfo.contracts[deployment.contract];

  const libraries: Record<string, Record<string, string>> = {};
  for (const [librarySource, names] of Object.entries(linkReferences)) {
    libraries[librarySource] = {};
    for (const name of Object.keys(names)) {
      const address = deployment.libraries?.[name];
      if (!address) {
        throw new Error(
          `${deployment.contractName} links ${name}, which has no address`,
        );
      }
      libraries[librarySource][name] = address;
    }
  }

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
      settings: { ...input.settings, libraries },
    },
    address: deployment.address,
    constructorArgs: deployment.constructorArgs,
  };
}
