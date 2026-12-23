import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { after, describe, it } from "node:test";
import { network } from "../network.ts";
import {
  decodeFunctionResult,
  encodeFunctionData,
  maxUint64,
  toFunctionSelector,
  toHex,
} from "viem";
import type { Hex } from "viem";

import { ExecutionOptions } from "../utils.ts";
import { createSetup } from "../setup.ts";
import {
  ENTRYPOINTS,
  encodeEntrypoint,
  type Entrypoint,
} from "./entrypoints.ts";

const connection = await network.create();
const { viem, networkHelpers } = connection;
const { loadFixture } = networkHelpers;
const { deployRolesMod, deploySafe } = createSetup(connection);

// Every entrypoint shares the same lock. Test each pair with an enabled
// module whose nested call would otherwise be authorized.
describe("Reentrancy", () => {
  after(async () => {
    await connection.close();
  });

  async function setup() {
    const [owner] = await viem.getWalletClients();

    const avatar = await deploySafe();
    const roles = await deployRolesMod(
      owner.account.address,
      avatar.address,
      avatar.address,
    );
    await avatar.enableModule(roles.address);
    const checker = await viem.deployContract("ReentrancyChecker", [
      roles.address,
    ]);
    const roleKey = toHex(randomBytes(32));

    await roles.write.grantRole([roleKey, checker.address, 0n, 0n, 0n]);
    await roles.write.setDefaultRole([roleKey, checker.address]);
    await roles.write.allowTarget([
      roleKey,
      checker.address,
      "0x",
      ExecutionOptions.None,
    ]);

    const encode = (entrypoint: Entrypoint, data: Hex) =>
      encodeEntrypoint(entrypoint, { to: checker.address, data, roleKey });

    /** A call that only passes once the guard is released. */
    const probe = () =>
      encode(
        "execTransactionWithRole",
        encodeFunctionData({ abi: checker.abi, functionName: "probe" }),
      );

    return { roles, checker, roleKey, encode, probe };
  }

  // The guard is transient storage, which clears at the end of every
  // transaction: whether an entrypoint releases it shows only within the same
  // transaction, so `callTwice` probes right after the outer call.

  for (const outer of ENTRYPOINTS)
    for (const inner of ENTRYPOINTS)
      it(`blocks ${inner} from inside ${outer}, then releases`, async () => {
        const { checker, encode, probe } = await loadFixture(setup);

        await checker.write.setReentry([
          encode(
            inner,
            encodeFunctionData({ abi: checker.abi, functionName: "doNothing" }),
          ),
        ]);
        await checker.write.callTwice([
          encode(
            outer,
            encodeFunctionData({ abi: checker.abi, functionName: "attack" }),
          ),
          probe(),
        ]);

        assert.equal(await checker.read.reentered(), false);
        assert.equal(
          await checker.read.reentryResult(),
          toFunctionSelector("ReentrantCall()"),
        );
        assert.equal(await checker.read.doNothingCalled(), false);

        assert.equal(await checker.read.secondSucceeded(), true);
        assert.equal(await checker.read.probeCalled(), true);
      });

  // The target catches the refused reentry and returns normally: the outer
  // execution settles as usual, and the blocked call left nothing behind.
  for (const outer of ENTRYPOINTS)
    it(`${outer} settles normally when the target catches the refused reentry`, async () => {
      const { roles, checker, roleKey, encode } = await loadFixture(setup);
      const module = checker.address;
      await roles.write.grantRole([roleKey, module, 0n, 0n, 3n]);
      await checker.write.setReentry([
        encode(
          "execTransactionWithRole",
          encodeFunctionData({ abi: checker.abi, functionName: "doNothing" }),
        ),
      ]);

      await viem.assertions.emitWithArgs(
        checker.write.callTwice([
          encode(
            outer,
            encodeFunctionData({ abi: checker.abi, functionName: "attack" }),
          ),
          "0x",
        ]),
        roles,
        "UpdateRole",
        [roleKey, module, 0n, maxUint64, 2n],
      );
      assert.equal(
        await checker.read.reentryResult(),
        toFunctionSelector("ReentrantCall()"),
      );
      assert.equal(await checker.read.doNothingCalled(), false);
      const [, , , usesLeft] = await roles.read.membership([roleKey, module]);
      assert.equal(usesLeft, 2n);
    });

  // The IAvatar entrypoints return false, without reverting, when the call
  // fails: nothing rolls the guard back, so the entrypoint must release it.
  for (const outer of [
    "execTransactionFromModule",
    "execTransactionFromModuleReturnData",
  ] as const)
    it(`${outer} releases the guard when the call fails`, async () => {
      const { roles, checker, encode, probe } = await loadFixture(setup);

      await checker.write.callTwice([
        encode(
          outer,
          encodeFunctionData({ abi: checker.abi, functionName: "fail" }),
        ),
        probe(),
      ]);

      // it returned success = false
      const decoded = decodeFunctionResult({
        abi: roles.abi,
        functionName: outer,
        data: await checker.read.firstResult(),
      });
      const success = Array.isArray(decoded) ? decoded[0] : decoded;
      assert.equal(success, false);
      assert.equal(await checker.read.secondSucceeded(), true);
      assert.equal(await checker.read.probeCalled(), true);
    });
});
