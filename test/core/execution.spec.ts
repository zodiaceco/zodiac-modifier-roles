import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { after, describe, it } from "node:test";
import { network } from "../network.ts";
import {
  concatHex,
  decodeFunctionResult,
  encodeErrorResult,
  encodeFunctionData,
  hashTypedData,
  keccak256,
  parseAbi,
  toBytes,
  toFunctionSelector,
  maxUint64,
  toHex,
  zeroHash,
} from "viem";
import type { Hex } from "viem";

import { ExecutionOptions } from "../utils.ts";
import { createSetup } from "../setup.ts";
import { calldata, capture, tuple, word } from "../evaluator/shape.ts";
import { withinAllowance } from "../evaluator/rule.ts";
import {
  ENTRYPOINTS,
  NO_DEADLINE,
  ROLE_TX_TYPES,
  encodeEntrypoint,
} from "../roleTx.ts";
import type { Entrypoint, RoleTx } from "../roleTx.ts";

const connection = await network.create();
const { viem, networkHelpers } = connection;
const { loadFixture, time } = networkHelpers;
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
 * - Error Handling: Verifying that failed inner transactions result in the expected outcome
 *   (success=false on IAvatar entrypoints; bubbling inner revert data on Roles-native entrypoints).
 * - State Persistence: Confirming that side-effects (e.g., allowance consumption, consumed digests)
 *   are committed on success and discarded on failure.
 *
 * Covers `execTransactionFromModule`, `execTransactionFromModuleReturnData`,
 * `execTransactionWithRole`, and `execTransactionWithRoleSigned`.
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
      owner,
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

  // The signed entrypoint's fixture, which the tests across entrypoints
  // share: a relayer sends what the invoker signs.
  async function signedSetup() {
    const fixture = await setup();
    const [, , relayer, stranger] = await viem.getWalletClients();
    // another role of the invoker that would authorize the same call
    const OTHER_ROLE = keccak256(toBytes("OTHER_ROLE"));
    await fixture.roles.write.grantRole([
      OTHER_ROLE,
      fixture.invoker.account.address,
      0n,
      0n,
      0n,
    ]);
    await fixture.roles.write.allowTarget([
      OTHER_ROLE,
      fixture.testContractAddress,
      "0x",
      ExecutionOptions.None,
    ]);

    // A call spending 100 of the invoker's allowance.
    const { roles, invoker, testContractAddress, ROLE_KEY } = fixture;
    const roleTx: RoleTx = {
      to: testContractAddress,
      value: 0n,
      data: encodeFunctionData({
        abi,
        functionName: "fnThatMaybeReverts",
        args: [100n, false],
      }),
      operation: 0,
      roleKey: ROLE_KEY,
      module: invoker.account.address,
      salt: toHex(randomBytes(32)),
      deadline: NO_DEADLINE,
    };
    const typedData = {
      domain: {
        chainId: await invoker.getChainId(),
        verifyingContract: roles.address,
      },
      types: ROLE_TX_TYPES,
      primaryType: "RoleTx",
      message: roleTx,
    } as const;

    return { ...fixture, relayer, stranger, OTHER_ROLE, roleTx, typedData };
  }
  type Fixture = Awaited<ReturnType<typeof signedSetup>>;

  describe("execTransactionWithRoleSigned", () => {
    it("executes, returns returnData, and persists consumption when signed by an enabled module", async () => {
      const { roles, invoker, relayer, ALLOWANCE_KEY, roleTx, typedData } =
        await loadFixture(signedSetup);
      const hash = hashTypedData(typedData);
      const signature = await invoker.signTypedData(typedData);

      const { result: returnData } =
        await roles.simulate.execTransactionWithRoleSigned(
          [roleTx, signature],
          { account: relayer.account.address },
        );
      assert.equal(
        decodeFunctionResult({
          abi,
          functionName: "fnThatMaybeReverts",
          data: returnData,
        }),
        100n,
      );

      await viem.assertions.emitWithArgs(
        roles.write.execTransactionWithRoleSigned([roleTx, signature], {
          account: relayer.account,
        }),
        roles,
        "HashConsumed",
        [invoker.account.address, hash],
      );
      assert.equal((await roles.read.allowance([ALLOWANCE_KEY]))[0], 900n);
    });

    it("reverts NotAuthorized when signer is not an enabled module", async () => {
      const fixture = await loadFixture(signedSetup);
      const { roles, relayer } = fixture;
      const roleTx = { ...fixture.roleTx, module: relayer.account.address };
      const signature = await relayer.signTypedData({
        ...fixture.typedData,
        message: roleTx,
      });

      await viem.assertions.revertWithCustomError(
        roles.write.execTransactionWithRoleSigned([roleTx, signature], {
          account: relayer.account,
        }),
        roles,
        "NotAuthorized",
      );
    });

    it("reverts HashAlreadyConsumed when the same signature is replayed", async () => {
      const { roles, invoker, relayer, roleTx, typedData } =
        await loadFixture(signedSetup);
      const hash = hashTypedData(typedData);
      const signature = await invoker.signTypedData(typedData);

      await roles.write.execTransactionWithRoleSigned([roleTx, signature], {
        account: relayer.account,
      });
      await viem.assertions.revertWithCustomErrorWithArgs(
        roles.write.execTransactionWithRoleSigned([roleTx, signature], {
          account: relayer.account,
        }),
        roles,
        "HashAlreadyConsumed",
        [hash],
      );
    });

    describe("binds the signature to every field and the instance", () => {
      for (const { name: field } of ROLE_TX_TYPES.RoleTx) {
        it(`rejects a changed ${field}, then executes what was signed`, async () => {
          const {
            roles,
            invoker,
            relayer,
            roleTx,
            typedData,
            avatarAddress,
            OTHER_ROLE,
            stranger,
          } = await loadFixture(signedSetup);
          const hash = hashTypedData(typedData);
          const signature = await invoker.signTypedData(typedData);
          const changes: RoleTx = {
            to: avatarAddress,
            value: 1n,
            data: encodeFunctionData({
              abi,
              functionName: "fnThatMaybeReverts",
              args: [1n, false],
            }),
            operation: 1,
            roleKey: OTHER_ROLE,
            module: stranger.account.address,
            salt: toHex(randomBytes(32)),
            deadline: NO_DEADLINE - 1n,
          };
          const changed = { ...roleTx, [field]: changes[field] };

          await viem.assertions.revertWithCustomError(
            roles.write.execTransactionWithRoleSigned([changed, signature], {
              account: relayer.account,
            }),
            roles,
            "NotAuthorized",
          );

          await roles.write.execTransactionWithRoleSigned([roleTx, signature], {
            account: relayer.account,
          });
          assert.equal(
            await roles.read.consumed([invoker.account.address, hash]),
            true,
          );
        });
      }

      it("rejects a signature for another Roles instance (verifyingContract)", async () => {
        const fixture = await loadFixture(signedSetup);
        const {
          owner,
          invoker,
          relayer,
          avatarAddress,
          testContractAddress,
          ROLE_KEY,
        } = fixture;
        // the same invoker, membership and permission on a second instance
        const other = await deployRolesMod(
          owner.account.address,
          avatarAddress,
          avatarAddress,
        );
        await other.write.grantRole([
          ROLE_KEY,
          invoker.account.address,
          0n,
          0n,
          0n,
        ]);
        await other.write.allowTarget([
          ROLE_KEY,
          testContractAddress,
          "0x",
          ExecutionOptions.None,
        ]);
        const { roleTx, typedData } = fixture;
        const signature = await invoker.signTypedData(typedData);

        await viem.assertions.revertWithCustomError(
          other.write.execTransactionWithRoleSigned([roleTx, signature], {
            account: relayer.account,
          }),
          other,
          "NotAuthorized",
        );
      });

      it("prevents cross-identity replay across an EOA and naive ERC-1271 wallets sharing one key", async () => {
        const fixture = await loadFixture(signedSetup);
        const { roles, invoker, relayer, ROLE_KEY, ALLOWANCE_KEY } = fixture;

        const walletA = await viem.deployContract("TestERC1271Signer", [
          invoker.account.address,
        ]);
        const walletB = await viem.deployContract("TestERC1271Signer", [
          invoker.account.address,
        ]);
        await roles.write.grantRole([ROLE_KEY, walletA.address, 0n, 0n, 0n]);
        await roles.write.grantRole([ROLE_KEY, walletB.address, 0n, 0n, 0n]);

        const { roleTx, typedData } = fixture;
        const sender = { account: relayer.account };
        const eoaSignature = await invoker.signTypedData(typedData);
        const walletTx = { ...roleTx, module: walletA.address };
        const walletData = { ...typedData, message: walletTx };
        const walletSignature = await invoker.signTypedData(walletData);
        const walletHash = hashTypedData(walletData);

        // Only the named module may use each signature, even with the same owner.
        for (const [tx, signature] of [
          [walletTx, eoaSignature],
          [roleTx, walletSignature],
          [{ ...roleTx, module: walletB.address }, walletSignature],
          [walletTx, concatHex([walletA.address, walletSignature])],
        ] as const) {
          await viem.assertions.revertWithCustomErrorWithArgs(
            roles.write.execTransactionWithRoleSigned([tx, signature], sender),
            roles,
            "NotAuthorized",
            [tx.module],
          );
        }

        await roles.write.execTransactionWithRoleSigned(
          [roleTx, eoaSignature],
          sender,
        );
        await viem.assertions.revertWithCustomErrorWithArgs(
          roles.write.execTransactionWithRoleSigned(
            [walletTx, eoaSignature],
            sender,
          ),
          roles,
          "NotAuthorized",
          [walletA.address],
        );
        await roles.write.execTransactionWithRoleSigned(
          [walletTx, walletSignature],
          sender,
        );
        await viem.assertions.revertWithCustomErrorWithArgs(
          roles.write.execTransactionWithRoleSigned(
            [walletTx, walletSignature],
            sender,
          ),
          roles,
          "HashAlreadyConsumed",
          [walletHash],
        );
        assert.equal(
          await roles.read.consumed([walletA.address, walletHash]),
          true,
        );

        // Invalidating a fresh EOA signature also leaves no way to use it via wallet A.
        const cancelledTx = { ...roleTx, salt: toHex(randomBytes(32)) };
        const cancelledData = { ...typedData, message: cancelledTx };
        const cancelledHash = hashTypedData(cancelledData);
        const cancelledSignature = await invoker.signTypedData(cancelledData);
        await roles.write.invalidate([cancelledHash], {
          account: invoker.account,
        });
        await viem.assertions.revertWithCustomErrorWithArgs(
          roles.write.execTransactionWithRoleSigned(
            [cancelledTx, cancelledSignature],
            sender,
          ),
          roles,
          "HashAlreadyConsumed",
          [cancelledHash],
        );
        await viem.assertions.revertWithCustomErrorWithArgs(
          roles.write.execTransactionWithRoleSigned(
            [{ ...cancelledTx, module: walletA.address }, cancelledSignature],
            sender,
          ),
          roles,
          "NotAuthorized",
          [walletA.address],
        );

        // Only the two valid executions consumed 100 each
        assert.equal((await roles.read.allowance([ALLOWANCE_KEY]))[0], 800n);
      });
    });

    it("reverts with ModuleTransactionFailed and rolls back digest consumption on failed inner execution", async () => {
      const fixture = await loadFixture(signedSetup);
      const { roles, invoker, relayer, testContract, ALLOWANCE_KEY } = fixture;

      for (const [data, revertData] of [
        [
          encodeFunctionData({
            abi,
            functionName: "fnThatMaybeReverts",
            args: [100n, true],
          }),
          encodeErrorResult({ abi: testContract.abi, errorName: "AnError" }),
        ],
        [
          encodeFunctionData({
            abi,
            functionName: "revertWith",
            args: ["0x"],
          }),
          "0x" as Hex,
        ],
      ] as const) {
        const roleTx = { ...fixture.roleTx, data };
        const typedData = { ...fixture.typedData, message: roleTx };
        const hash = hashTypedData(typedData);
        const signature = await invoker.signTypedData(typedData);

        await viem.assertions.revertWithCustomErrorWithArgs(
          roles.write.execTransactionWithRoleSigned([roleTx, signature], {
            account: relayer.account,
          }),
          roles,
          "ModuleTransactionFailed",
          [revertData],
        );
        assert.equal(
          await roles.read.consumed([invoker.account.address, hash]),
          false,
        );
      }
      assert.equal((await roles.read.allowance([ALLOWANCE_KEY]))[0], 1000n);
    });

    describe("deadline", () => {
      it("executes at the deadline, and after it reverts SignatureExpired leaving the digest unconsumed", async () => {
        const fixture = await loadFixture(signedSetup);
        const { roles, invoker, relayer } = fixture;
        const deadline = BigInt(await time.latest()) + 100n;
        const onTime = { ...fixture.roleTx, deadline };
        const late = { ...onTime, salt: toHex(randomBytes(32)) };
        const onTimeSignature = await invoker.signTypedData({
          ...fixture.typedData,
          message: onTime,
        });
        const lateData = { ...fixture.typedData, message: late };
        const lateSignature = await invoker.signTypedData(lateData);

        await time.setNextBlockTimestamp(deadline);
        await roles.write.execTransactionWithRoleSigned(
          [onTime, onTimeSignature],
          { account: relayer.account },
        );

        await time.setNextBlockTimestamp(deadline + 1n);
        await viem.assertions.revertWithCustomError(
          roles.write.execTransactionWithRoleSigned([late, lateSignature], {
            account: relayer.account,
          }),
          roles,
          "SignatureExpired",
        );
        assert.equal(
          await roles.read.consumed([
            invoker.account.address,
            hashTypedData(lateData),
          ]),
          false,
        );
      });

      it("checks expiry before verifying the signature", async () => {
        const { roles, relayer, roleTx } = await loadFixture(signedSetup);
        const expired = { ...roleTx, deadline: 0n };

        await viem.assertions.revertWithCustomError(
          roles.write.execTransactionWithRoleSigned([expired, "0x"], {
            account: relayer.account,
          }),
          roles,
          "SignatureExpired",
        );
      });

      it("checks expiry before checking whether the module is enabled", async () => {
        const { roles, relayer, roleTx, typedData } =
          await loadFixture(signedSetup);
        const expired = {
          ...roleTx,
          module: relayer.account.address,
          deadline: 0n,
        };
        const signature = await relayer.signTypedData({
          ...typedData,
          message: expired,
        });

        await viem.assertions.revertWithCustomError(
          roles.write.execTransactionWithRoleSigned([expired, signature], {
            account: relayer.account,
          }),
          roles,
          "SignatureExpired",
        );
      });

      it("checks expiry before invalidation", async () => {
        const { roles, invoker, relayer, roleTx, typedData } =
          await loadFixture(signedSetup);
        const expired = { ...roleTx, deadline: 0n };
        const expiredData = { ...typedData, message: expired };
        const signature = await invoker.signTypedData(expiredData);
        await roles.write.invalidate([hashTypedData(expiredData)], {
          account: invoker.account,
        });

        await viem.assertions.revertWithCustomError(
          roles.write.execTransactionWithRoleSigned([expired, signature], {
            account: relayer.account,
          }),
          roles,
          "SignatureExpired",
        );
      });

      it("checks expiry before role membership", async () => {
        const { roles, stranger, relayer, roleTx, typedData } =
          await loadFixture(signedSetup);
        await roles.write.enableModule([stranger.account.address]);
        const expired = {
          ...roleTx,
          module: stranger.account.address,
          deadline: 0n,
        };
        const signature = await stranger.signTypedData({
          ...typedData,
          message: expired,
        });

        await viem.assertions.revertWithCustomError(
          roles.write.execTransactionWithRoleSigned([expired, signature], {
            account: relayer.account,
          }),
          roles,
          "SignatureExpired",
        );
      });
    });

    describe("invalidate", () => {
      it("an invalidated digest cannot be executed, and nothing runs", async () => {
        const { roles, invoker, relayer, ALLOWANCE_KEY, roleTx, typedData } =
          await loadFixture(signedSetup);
        const hash = hashTypedData(typedData);
        const signature = await invoker.signTypedData(typedData);

        await viem.assertions.emitWithArgs(
          roles.write.invalidate([hash], { account: invoker.account }),
          roles,
          "HashInvalidated",
          [invoker.account.address, hash],
        );
        assert.equal(
          await roles.read.consumed([invoker.account.address, hash]),
          true,
        );

        await viem.assertions.revertWithCustomErrorWithArgs(
          roles.write.execTransactionWithRoleSigned([roleTx, signature], {
            account: relayer.account,
          }),
          roles,
          "HashAlreadyConsumed",
          [hash],
        );
        assert.equal((await roles.read.allowance([ALLOWANCE_KEY]))[0], 1000n);
      });

      it("is keyed by the caller: invalidating another signer's digest does nothing", async () => {
        const { roles, invoker, relayer, ALLOWANCE_KEY, roleTx, typedData } =
          await loadFixture(signedSetup);
        const hash = hashTypedData(typedData);
        const signature = await invoker.signTypedData(typedData);

        // anyone may call it (the relayer is not a module), for itself only
        await viem.assertions.emitWithArgs(
          roles.write.invalidate([hash], { account: relayer.account }),
          roles,
          "HashInvalidated",
          [relayer.account.address, hash],
        );
        assert.equal(
          await roles.read.consumed([relayer.account.address, hash]),
          true,
        );
        assert.equal(
          await roles.read.consumed([invoker.account.address, hash]),
          false,
        );

        await roles.write.execTransactionWithRoleSigned([roleTx, signature], {
          account: relayer.account,
        });
        assert.equal(
          await roles.read.consumed([invoker.account.address, hash]),
          true,
        );
        assert.equal((await roles.read.allowance([ALLOWANCE_KEY]))[0], 900n);
      });

      it("cancels a refused signature that would pass later", async () => {
        const fixture = await loadFixture(signedSetup);
        const { roles, owner, invoker, relayer, ALLOWANCE_KEY } = fixture;
        await roles.write.setAllowance([ALLOWANCE_KEY, 50n, 0n, 0n, 0n, 0n], {
          account: owner.account,
        });
        const cancelledTx = { ...fixture.roleTx, salt: toHex(randomBytes(32)) };
        const cancelledData = { ...fixture.typedData, message: cancelledTx };
        const cancelled = {
          roleTx: cancelledTx,
          hash: hashTypedData(cancelledData),
          signature: await invoker.signTypedData(cancelledData),
        };
        const kept = {
          roleTx: fixture.roleTx,
          hash: hashTypedData(fixture.typedData),
          signature: await invoker.signTypedData(fixture.typedData),
        };

        // refused (over the allowance): the digests stay unconsumed
        for (const { roleTx, hash, signature } of [cancelled, kept]) {
          await viem.assertions.revertWithCustomError(
            roles.write.execTransactionWithRoleSigned([roleTx, signature], {
              account: relayer.account,
            }),
            roles,
            "ConditionViolation",
          );
          assert.equal(
            await roles.read.consumed([invoker.account.address, hash]),
            false,
          );
        }

        await roles.write.invalidate([cancelled.hash], {
          account: invoker.account,
        });
        await roles.write.setAllowance([ALLOWANCE_KEY, 1000n, 0n, 0n, 0n, 0n], {
          account: owner.account,
        });

        await viem.assertions.revertWithCustomError(
          roles.write.execTransactionWithRoleSigned(
            [cancelled.roleTx, cancelled.signature],
            { account: relayer.account },
          ),
          roles,
          "HashAlreadyConsumed",
        );
        // the one not invalidated now passes
        await roles.write.execTransactionWithRoleSigned(
          [kept.roleTx, kept.signature],
          { account: relayer.account },
        );
        assert.equal((await roles.read.allowance([ALLOWANCE_KEY]))[0], 900n);
      });
    });
  });

  describe("across entrypoints", () => {
    /** The invoker calls the test contract through `entrypoint`; the
     *  signed one it signs, and the relayer sends. */
    async function send(
      fixture: Fixture,
      entrypoint: Entrypoint,
      data: Hex,
      value = 0n,
      operation = 0,
    ) {
      const { roles, invoker, relayer, testContractAddress, ROLE_KEY } =
        fixture;
      const sender =
        entrypoint === "execTransactionWithRoleSigned" ? relayer : invoker;
      return sender.sendTransaction({
        to: roles.address,
        data: await encodeEntrypoint(
          roles,
          entrypoint,
          {
            to: testContractAddress,
            value,
            data,
            operation,
            roleKey: ROLE_KEY,
          },
          invoker,
        ),
      });
    }

    for (const entrypoint of ENTRYPOINTS) {
      it(`${entrypoint} consumes only the selected role when both roles allow the call`, async () => {
        const fixture = await loadFixture(signedSetup);
        const { roles, invoker, ROLE_KEY, OTHER_ROLE, ALLOWANCE_KEY } = fixture;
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

      it(`${entrypoint} sends the value it is given`, async () => {
        const fixture = await loadFixture(signedSetup);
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
        const fixture = await loadFixture(signedSetup);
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
        const fixture = await loadFixture(signedSetup);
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
