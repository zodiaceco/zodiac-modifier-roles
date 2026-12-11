/**
 * Deploys the current Roles release (the primary mastercopy plus its
 * prerequisite singleton libraries and periphery contracts), without
 * persisting metadata. Deployments that already exist are skipped.
 *
 * Usage: bun run deploy:mastercopy <network | rpc url>
 */
import {
  deployFactories,
  deployMastercopy,
} from "@zodiaceco/core-contracts/tooling";

import { buildMastercopyDeployments } from "./mastercopies.ts";
import { createProvider, rpcUrlFromArgs } from "./network.ts";

const provider = createProvider(rpcUrlFromArgs());

await deployFactories({ provider });

for (const deployment of buildMastercopyDeployments()) {
  const { address, noop } = await deployMastercopy({
    bytecode: deployment.bytecode,
    constructorArgs: deployment.constructorArgs,
    salt: deployment.salt,
    provider,
    onStart: () => console.log(`Deploying ${deployment.contractName}...`),
  });
  console.log(
    noop
      ? `${deployment.contractName} already deployed at ${address}`
      : `${deployment.contractName} deployed at ${address}`,
  );
}
