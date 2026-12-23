import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { network } from "../network.ts";
import {
  decodeFunctionResult,
  encodeErrorResult,
  encodeFunctionData,
  keccak256,
  parseAbi,
  toBytes,
  toFunctionSelector,
  maxUint64,
  zeroHash,
} from "viem";
import type { Hex } from "viem";

import { ExecutionOptions } from "../utils.ts";
import { createSetup } from "../setup.ts";
import { calldata, capture, tuple, word } from "../evaluator/shape.ts";
import { withinAllowance } from "../evaluator/rule.ts";
import {
  ENTRYPOINTS,
  encodeEntrypoint,
  type Entrypoint,
} from "./entrypoints.ts";

const connection = await network.create();
const { viem, networkHelpers } = connection;
const { loadFixture } = networkHelpers;
const { deployRolesMod, packCondition, deploySafe } = createSetup(connection);

const abi = parseAbi([
  "function fnThatMaybeReverts(uint256, bool) returns (uint256)",
  "function revertWith(bytes)",
  "function anything()",
]);

/**
 * Execution Mechanics tests
 *
 * Scope: Transaction Execution Lifecycle.
 *
 * This file verifies the behavior of the module's execution entry points:
 * - Return Values: Ensuring success/failure flags and return data are propagated correctly.
 * - Error handling: IAvatar calls return false on failure, while
 *   execTransactionWithRole wraps the revert data in ModuleTransactionFailed.
 * - Settlement: successful calls consume allowances and membership uses.
 */

describe("Execution Mechanics", () => {
  after(async () => {
    await connection.close();
  });

  async function setup() {
    const [owner, invoker] = await viem.getWalletClients();

    const avatar = await deploySafe();
    const avatarAddress = avatar.address;

    const roles = await deployRolesMod(
      owner.account.address,
      avatarAddress,
      avatarAddress,
    );
    await avatar.enableModule(roles.address);

    const testContract = await viem.deployContract("TestContract");
    const testContractAddress = testContract.address;

    const ROLE_KEY = keccak256(toBytes("TEST_ROLE"));
    const ALLOWANCE_KEY = keccak256(toBytes("TEST_ALLOWANCE"));

    // Grant role (which enables the invoker as a module)
    await roles.write.grantRole([
      ROLE_KEY,
      invoker.account.address,
      0n,
      0n,
      0n,
    ]);

    // Set as default role (for FromModule calls)
    await roles.write.setDefaultRole([ROLE_KEY, invoker.account.address]);

    // Set initial allowance: 1000
    await roles.write.setAllowance([ALLOWANCE_KEY, 1000n, 0n, 0n, 0n, 0n]);

    // Allow the test function: fnThatMaybeReverts(uint256, bool)
    // We attach a WithinAllowance condition to track consumption.
    const amount = capture();
    const packed = await packCondition({
      shape: calldata(tuple(word({ as: amount }), word())),
      rule: withinAllowance(ALLOWANCE_KEY, amount),
    });
    await roles.write.allowFunction([
      ROLE_KEY,
      testContractAddress,
      toFunctionSelector("fnThatMaybeReverts(uint256, bool)"),
      packed,
      ExecutionOptions.None,
    ]);
    await roles.write.allowFunction([
      ROLE_KEY,
      testContractAddress,
      toFunctionSelector("revertWith(bytes)"),
      "0x",
      ExecutionOptions.None,
    ]);
    // a function that may send value and be delegatecalled
    await roles.write.allowFunction([
      ROLE_KEY,
      testContractAddress,
      toFunctionSelector("anything()"),
      "0x",
      ExecutionOptions.Both,
    ]);
    await owner.sendTransaction({ to: avatarAddress, value: 1000n });

    return {
      roles,
      invoker,
      avatarAddress,
      testContract,
      testContractAddress,
      ROLE_KEY,
      ALLOWANCE_KEY,
    };
  }

  describe("execTransactionFromModule", () => {
    it("uses the boolean-only selector on the target", async () => {
      const { roles, invoker, testContractAddress } = await loadFixture(setup);
      const target = await viem.deployContract("BooleanOnlyAvatar");
      await roles.write.setTarget([target.address]);

      const { result } = await roles.simulate.execTransactionFromModule(
        [testContractAddress, 0n, toFunctionSelector("anything()"), 0],
        { account: invoker.account },
      );
      assert.equal(result, true);
    });

    it("returns success=true and persists consumption on successful execution", async () => {
      const { roles, invoker, testContractAddress, ALLOWANCE_KEY } =
        await loadFixture(setup);

      // Consumes 100
      const calldata = encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, false],
      });

      const { result: success } =
        await roles.simulate.execTransactionFromModule(
          [testContractAddress, 0n, calldata, 0],
          { account: invoker.account.address },
        );

      assert.equal(success, true);

      await roles.write.execTransactionFromModule(
        [testContractAddress, 0n, calldata, 0],
        { account: invoker.account },
      );

      // Verify persistence: 1000 - 100 = 900
      const [balance] = await roles.read.allowance([ALLOWANCE_KEY]);
      assert.equal(balance, 900n);
    });

    it("returns success=false and does not persist consumption on failed inner execution", async () => {
      const { roles, invoker, testContractAddress, ALLOWANCE_KEY } =
        await loadFixture(setup);

      // Consumes 100 but reverts
      const calldata = encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, true],
      });

      const { result: success } =
        await roles.simulate.execTransactionFromModule(
          [testContractAddress, 0n, calldata, 0],
          { account: invoker.account.address },
        );

      assert.equal(success, false);

      await roles.write.execTransactionFromModule(
        [testContractAddress, 0n, calldata, 0],
        { account: invoker.account },
      );

      // Verify rollback: 1000 (unchanged)
      const [balance] = await roles.read.allowance([ALLOWANCE_KEY]);
      assert.equal(balance, 1000n);
    });
  });

  describe("execTransactionFromModuleReturnData", () => {
    it("returns success=true, returnData, and persists consumption on successful execution", async () => {
      const { roles, invoker, testContractAddress, ALLOWANCE_KEY } =
        await loadFixture(setup);

      const calldata = encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, false],
      });

      const {
        result: [success, returnData],
      } = await roles.simulate.execTransactionFromModuleReturnData(
        [testContractAddress, 0n, calldata, 0],
        { account: invoker.account.address },
      );

      assert.equal(success, true);
      assert.equal(
        decodeFunctionResult({
          abi,
          functionName: "fnThatMaybeReverts",
          data: returnData,
        }),
        100n,
      );

      await roles.write.execTransactionFromModuleReturnData(
        [testContractAddress, 0n, calldata, 0],
        { account: invoker.account },
      );

      const [balance] = await roles.read.allowance([ALLOWANCE_KEY]);
      assert.equal(balance, 900n);
    });

    it("returns success=false, revert data, and does not persist consumption on failed inner execution", async () => {
      const { roles, invoker, testContractAddress, ALLOWANCE_KEY } =
        await loadFixture(setup);

      const calldata = encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, true],
      });

      const {
        result: [success, returnData],
      } = await roles.simulate.execTransactionFromModuleReturnData(
        [testContractAddress, 0n, calldata, 0],
        { account: invoker.account.address },
      );

      assert.equal(success, false);
      assert.equal(returnData, toFunctionSelector("AnError()"));

      await roles.write.execTransactionFromModuleReturnData(
        [testContractAddress, 0n, calldata, 0],
        { account: invoker.account },
      );

      const [balance] = await roles.read.allowance([ALLOWANCE_KEY]);
      assert.equal(balance, 1000n);
    });
  });

  describe("execTransactionWithRole", () => {
    it("succeeds, returns returnData, and persists consumption when using correct role", async () => {
      const { roles, invoker, testContractAddress, ROLE_KEY, ALLOWANCE_KEY } =
        await loadFixture(setup);
      const calldata = encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, false],
      });

      const { result: returnData } =
        await roles.simulate.execTransactionWithRole(
          [testContractAddress, 0n, calldata, 0, ROLE_KEY],
          { account: invoker.account.address },
        );

      assert.equal(
        decodeFunctionResult({
          abi,
          functionName: "fnThatMaybeReverts",
          data: returnData,
        }),
        100n,
      );

      await roles.write.execTransactionWithRole(
        [testContractAddress, 0n, calldata, 0, ROLE_KEY],
        { account: invoker.account },
      );

      const [balance] = await roles.read.allowance([ALLOWANCE_KEY]);
      assert.equal(balance, 900n);
    });

    it("reverts when using unassigned role", async () => {
      const { roles, invoker, testContractAddress } = await loadFixture(setup);
      const calldata = encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, false],
      });
      const BAD_ROLE = keccak256(toBytes("BAD_ROLE"));

      await viem.assertions.revertWithCustomError(
        roles.write.execTransactionWithRole(
          [testContractAddress, 0n, calldata, 0, BAD_ROLE],
          { account: invoker.account },
        ),
        roles,
        "NoMembership",
      );
    });

    it("reverts with ModuleTransactionFailed carrying the inner error and does not persist consumption on failed inner execution", async () => {
      const {
        roles,
        invoker,
        testContract,
        testContractAddress,
        ROLE_KEY,
        ALLOWANCE_KEY,
      } = await loadFixture(setup);
      const calldata = encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, true],
      });

      await viem.assertions.revertWithCustomErrorWithArgs(
        roles.write.execTransactionWithRole(
          [testContractAddress, 0n, calldata, 0, ROLE_KEY],
          { account: invoker.account },
        ),
        roles,
        "ModuleTransactionFailed",
        [encodeErrorResult({ abi: testContract.abi, errorName: "AnError" })],
      );

      const [balance] = await roles.read.allowance([ALLOWANCE_KEY]);
      assert.equal(balance, 1000n);
    });

    it("reverts with empty ModuleTransactionFailed when inner execution reverts without data", async () => {
      const { roles, invoker, testContractAddress, ROLE_KEY } =
        await loadFixture(setup);
      const calldata = encodeFunctionData({
        abi,
        functionName: "revertWith",
        args: ["0x"],
      });

      await viem.assertions.revertWithCustomErrorWithArgs(
        roles.write.execTransactionWithRole(
          [testContractAddress, 0n, calldata, 0, ROLE_KEY],
          { account: invoker.account },
        ),
        roles,
        "ModuleTransactionFailed",
        ["0x"],
      );
    });

    for (const [what, revertData] of [
      [
        "a custom error with arguments",
        encodeErrorResult({
          abi: parseAbi(["error AnErrorWithArgs(uint256, string)"]),
          errorName: "AnErrorWithArgs",
          args: [42n, "a reason longer than one word, to span two"],
        }),
      ],
      [
        "a revert string",
        encodeErrorResult({
          abi: parseAbi(["error Error(string)"]),
          errorName: "Error",
          args: ["a revert string longer than one 32-byte word"],
        }),
      ],
    ] as const)
      it(`carries ${what} in ModuleTransactionFailed verbatim`, async () => {
        const { roles, invoker, testContractAddress, ROLE_KEY } =
          await loadFixture(setup);
        const calldata = encodeFunctionData({
          abi,
          functionName: "revertWith",
          args: [revertData],
        });

        await viem.assertions.revertWithCustomErrorWithArgs(
          roles.write.execTransactionWithRole(
            [testContractAddress, 0n, calldata, 0, ROLE_KEY],
            { account: invoker.account },
          ),
          roles,
          "ModuleTransactionFailed",
          [revertData],
        );
      });
  });

  describe("across entrypoints", () => {
    function send(
      {
        roles,
        invoker,
        testContractAddress,
        ROLE_KEY,
      }: Awaited<ReturnType<typeof setup>>,
      entrypoint: Entrypoint,
      data: Hex,
      value = 0n,
      operation = 0,
    ) {
      return invoker.sendTransaction({
        to: roles.address,
        data: encodeEntrypoint(entrypoint, {
          to: testContractAddress,
          value,
          data,
          operation,
          roleKey: ROLE_KEY,
        }),
      });
    }

    for (const entrypoint of ENTRYPOINTS) {
      it(`${entrypoint} consumes only the selected role when both roles allow the call`, async () => {
        const fixture = await loadFixture(setup);
        const { roles, invoker, ROLE_KEY, ALLOWANCE_KEY } = fixture;
        const OTHER_ROLE = keccak256(toBytes("OTHER_ROLE"));
        await roles.write.allowTarget([
          OTHER_ROLE,
          fixture.testContractAddress,
          "0x",
          ExecutionOptions.None,
        ]);
        const module = invoker.account.address;
        for (const role of [ROLE_KEY, OTHER_ROLE]) {
          await roles.write.grantRole([role, module, 0n, 0n, 2n]);
        }
        await roles.write.setDefaultRole([OTHER_ROLE, module]);

        const data = encodeFunctionData({
          abi,
          functionName: "fnThatMaybeReverts",
          args: [100n, false],
        });
        await send(fixture, entrypoint, data);

        // IAvatar uses OTHER_ROLE. Only ROLE_KEY charges the allowance.
        const usesDefault = entrypoint.startsWith("execTransactionFromModule");
        const usesLeft = async (role: Hex) =>
          (await roles.read.membership([role, module]))[3];
        assert.equal(await usesLeft(OTHER_ROLE), usesDefault ? 1n : 2n);
        assert.equal(await usesLeft(ROLE_KEY), usesDefault ? 2n : 1n);
        assert.equal(
          (await roles.read.allowance([ALLOWANCE_KEY]))[0],
          usesDefault ? 1000n : 900n,
        );
      });

      it(`${entrypoint} charges the calling Safe's membership`, async () => {
        const { roles, ROLE_KEY, testContractAddress, ALLOWANCE_KEY } =
          await loadFixture(setup);
        const module = await deploySafe();
        await roles.write.grantRole([ROLE_KEY, module.address, 0n, 0n, 2n]);
        await roles.write.setDefaultRole([ROLE_KEY, module.address]);

        await module.exec(
          roles.address,
          encodeEntrypoint(entrypoint, {
            to: testContractAddress,
            data: encodeFunctionData({
              abi,
              functionName: "fnThatMaybeReverts",
              args: [100n, false],
            }),
            roleKey: ROLE_KEY,
          }),
        );

        assert.equal(
          (await roles.read.membership([ROLE_KEY, module.address]))[3],
          1n,
        );
        assert.equal((await roles.read.allowance([ALLOWANCE_KEY]))[0], 900n);
      });

      it(`${entrypoint} sends the value it is given`, async () => {
        const fixture = await loadFixture(setup);
        const { testContract, testContractAddress } = fixture;

        await viem.assertions.emitWithArgs(
          send(
            fixture,
            entrypoint,
            encodeFunctionData({ abi, functionName: "anything" }),
            7n,
          ),
          testContract,
          "Invoked",
          [toFunctionSelector("anything()")],
        );
        const publicClient = await viem.getPublicClient();
        assert.equal(
          await publicClient.getBalance({ address: testContractAddress }),
          7n,
        );
      });

      it(`${entrypoint} delegatecalls when asked`, async () => {
        const fixture = await loadFixture(setup);
        const { testContract, avatarAddress } = fixture;

        // the target's code runs in the avatar: the event comes from it
        const hash = await send(
          fixture,
          entrypoint,
          encodeFunctionData({ abi, functionName: "anything" }),
          0n,
          1,
        );
        const avatarTestContract = await viem.getContractAt(
          "TestContract",
          avatarAddress,
        );
        await viem.assertions.emit(hash, avatarTestContract, "Invoked");
        await viem.assertions.notEmit(hash, testContract, "Invoked");
      });

      it(`${entrypoint} keeps a membership's last use when the call fails`, async () => {
        const fixture = await loadFixture(setup);
        const { roles, invoker, ROLE_KEY } = fixture;
        await roles.write.grantRole([
          ROLE_KEY,
          invoker.account.address,
          0n,
          0n,
          1n,
        ]);
        const failing = encodeFunctionData({
          abi,
          functionName: "fnThatMaybeReverts",
          args: [100n, true],
        });

        if (entrypoint.startsWith("execTransactionFromModule")) {
          // returns false: nothing to roll back, nothing settled
          const hash = await send(fixture, entrypoint, failing);
          await viem.assertions.notEmit(hash, roles, "RevokeRole");
          await viem.assertions.notEmit(hash, roles, "UpdateRole");
        } else {
          await viem.assertions.revertWithCustomError(
            send(fixture, entrypoint, failing),
            roles,
            "ModuleTransactionFailed",
          );
        }

        assert.deepEqual(
          await roles.read.membership([ROLE_KEY, invoker.account.address]),
          [true, 0n, maxUint64, 1n],
        );
      });
    }
  });

  describe("default role", () => {
    it("reverts NoDefaultRole on both IAvatar entrypoints when none is set", async () => {
      const { roles, invoker, testContractAddress } = await loadFixture(setup);
      const calldata = encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, false],
      });
      await roles.write.setDefaultRole([zeroHash, invoker.account.address]);

      await viem.assertions.revertWithCustomError(
        roles.write.execTransactionFromModule(
          [testContractAddress, 0n, calldata, 0],
          { account: invoker.account },
        ),
        roles,
        "NoDefaultRole",
      );
      await viem.assertions.revertWithCustomError(
        roles.write.execTransactionFromModuleReturnData(
          [testContractAddress, 0n, calldata, 0],
          { account: invoker.account },
        ),
        roles,
        "NoDefaultRole",
      );
    });
  });
});
