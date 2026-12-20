import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { network } from "../network.ts";
import {
  encodeAbiParameters,
  getAddress,
  parseAbiParameters,
  zeroAddress,
  zeroHash,
} from "viem";
import {
  deployFactories,
  deployProxy,
} from "@zodiaceco/core-contracts/tooling";

import { createSetup } from "../setup.ts";

const connection = await network.create();
const { viem, networkHelpers, provider } = connection;
const { loadFixture } = networkHelpers;
const { deployEvaluator } = createSetup(connection);

/**
 * Factory tests
 *
 * Scope: Module Deployment & Initialization.
 *
 * This file verifies the deployment process via the ModuleProxyFactory:
 * - Master Copy Safety: Ensuring the master copy rejects direct initialization.
 * - Proxy Deployment: Verifying that new module proxies are correctly deployed and initialized with the specified parameters.
 */

describe("Module works with factory", () => {
  after(async () => {
    await connection.close();
  });

  async function setup() {
    const evaluator = await deployEvaluator();
    const evaluatorAddress = evaluator.address;

    const masterCopy = await viem.deployContract("Roles");
    return { masterCopy, evaluatorAddress, eip1193Provider: provider };
  }

  it("rejects direct initialization of the master copy", async () => {
    const { masterCopy, evaluatorAddress } = await loadFixture(setup);
    const [owner, avatar, target] = await viem.getWalletClients();
    const params = encodeAbiParameters(
      parseAbiParameters("address, address, address, address"),
      [
        owner.account.address,
        avatar.account.address,
        target.account.address,
        evaluatorAddress,
      ],
    );
    await viem.assertions.revertWithCustomError(
      masterCopy.write.setUp([params]),
      masterCopy,
      "AlreadyInitialized",
    );
    assert.equal(await masterCopy.read.owner(), zeroAddress);
  });

  it("should deploy new roles module proxy", async () => {
    const { masterCopy, evaluatorAddress, eip1193Provider } =
      await loadFixture(setup);
    const [avatar, owner, target] = await viem.getWalletClients();
    await deployFactories({ provider: eip1193Provider });
    const { address: deployProxyAddress } = await deployProxy({
      mastercopy: masterCopy.address,
      setupArgs: {
        types: ["address", "address", "address", "address"],
        values: [
          owner.account.address,
          avatar.account.address,
          target.account.address,
          evaluatorAddress,
        ],
      },
      saltNonce: zeroHash,
      provider: eip1193Provider,
    });

    const proxy = await viem.getContractAt(
      "Roles",
      getAddress(deployProxyAddress),
    );

    assert.equal(await proxy.read.owner(), getAddress(owner.account.address));
    assert.equal(await proxy.read.target(), getAddress(target.account.address));
    assert.equal(
      getAddress(await proxy.read.avatar()),
      getAddress(avatar.account.address),
    );
    assert.equal(
      getAddress(await proxy.read.evaluator()),
      getAddress(evaluatorAddress),
    );

    const [event] = await proxy.getEvents.RolesModSetup({}, { fromBlock: 0n });
    const client = await viem.getPublicClient();
    const { to: factory } = await client.getTransaction({
      hash: event.transactionHash,
    });
    await viem.assertions.emitWithArgs(
      event.transactionHash,
      proxy,
      "RolesModSetup",
      [
        factory,
        owner.account.address,
        avatar.account.address,
        target.account.address,
        evaluatorAddress,
        await proxy.read.VERSION(),
      ],
    );
    await viem.assertions.notEmit(event.transactionHash, proxy, "SetEvaluator");
    await viem.assertions.revertWithCustomError(
      proxy.write.setUp(["0x"]),
      proxy,
      "AlreadyInitialized",
    );
  });
});
