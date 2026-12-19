import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { after, describe, it } from "node:test";
import { network } from "../network.ts";
import {
  encodeAbiParameters,
  encodeFunctionData,
  isAddressEqual,
  keccak256,
  parseAbi,
  parseAbiParameters,
  parseEther,
  parseEventLogs,
  toBytes,
  toFunctionSelector,
  toHex,
  zeroAddress,
} from "viem";
import type { Address, Hex } from "viem";

import {
  encodeMultisendPayload,
  ExecutionOptions,
  type MetaTransaction,
  type RolesContract,
} from "../utils.ts";
import { createSetup } from "../setup.ts";
import { Status } from "../evaluator/helpers.ts";
import { calldata, capture, tuple, word } from "../evaluator/shape.ts";
import { eq, uint, withinAllowance } from "../evaluator/rule.ts";

const connection = await network.create();
const { viem, networkHelpers } = connection;
const { loadFixture } = networkHelpers;
const { deployRolesMod, deployMultiSend, packCondition } =
  createSetup(connection);

const abi = parseAbi([
  "function doNothing()",
  "function oneParamStatic(uint256)",
  "function otherParamStatic(uint256)",
]);

const DO_NOTHING = toFunctionSelector("doNothing()");
const ONE_PARAM = toFunctionSelector("oneParamStatic(uint256)");

/**
 * Authorization tests
 *
 * Scope: `_authorize` and `_authorizeCall` in `core/Authorization.sol`, and the
 * permission setters in `core/Setup.sol`.
 *
 * Structured to mirror the contract's evaluation pipeline:
 * 1. Calldata length & selector boundaries (`FunctionSignatureTooShort`, empty calldata)
 * 2. Permission precedence, global fallback and explicit denies
 * 3. ExecutionOptions enforcement (`None`, `Send`, `DelegateCall`, `Both`, global)
 * 4. Condition evaluation & cross-stage check ordering
 * 5. Transaction unwrapping (`_authorize` adapter dispatch, per-entry enforcement,
 *    cumulative consumption threading, non-recursiveness)
 */

describe("Authorization", () => {
  after(async () => {
    await connection.close();
  });

  async function eqFirstParam(expected: bigint | number) {
    const first = capture();
    return packCondition({
      shape: calldata(tuple(word({ as: first }))),
      rule: eq(uint(first), expected),
    });
  }

  async function withinAllowanceFirstParam(allowanceKey: Hex) {
    const first = capture();
    return packCondition({
      shape: calldata(tuple(word({ as: first }))),
      rule: withinAllowance(allowanceKey, first),
    });
  }

  async function setup() {
    const [owner, member] = await viem.getWalletClients();

    const avatar = await viem.deployContract("TestAvatar");
    const avatarAddress = avatar.address;

    const roles = await deployRolesMod(
      owner.account.address,
      avatarAddress,
      avatarAddress,
    );

    const targetA = await viem.deployContract("TestContract");
    const targetB = await viem.deployContract("TestContract");
    const targetAddressA = targetA.address;
    const targetAddressB = targetB.address;

    const roleKey = toHex(randomBytes(32));
    await roles.write.grantRole([roleKey, member.account.address, 0n, 0n, 0n]);
    await roles.write.setDefaultRole([roleKey, member.account.address]);

    const exec = (
      to: Address,
      data: Hex = "0x",
      {
        value = 0n,
        operation = 0,
      }: { value?: bigint; operation?: number } = {},
    ) =>
      roles.write.execTransactionFromModule([to, value, data, operation], {
        account: member.account,
      });

    const fundAvatar = async (amount = parseEther("1")) => {
      await owner.sendTransaction({ to: avatarAddress, value: amount });
    };

    return {
      avatar,
      avatarAddress,
      roles,
      owner,
      member,
      targetA,
      targetB,
      targetAddressA,
      targetAddressB,
      roleKey,
      exec,
      fundAvatar,
    };
  }

  async function setupMultiSend() {
    const base = await setup();

    const { multisend, unwrapper } = await deployMultiSend(base.roles);
    const multisendAddress = multisend.address;
    const unwrapperAddress = unwrapper.address;
    const multiSendSelector = toFunctionSelector("multiSend(bytes)");

    const encodeBatch = (txs: MetaTransaction[]) =>
      encodeFunctionData({
        abi: multisend.abi,
        functionName: "multiSend",
        args: [encodeMultisendPayload(txs)],
      });

    return {
      ...base,
      multisend,
      multisendAddress,
      multiSendSelector,
      unwrapper,
      unwrapperAddress,
      encodeBatch,
    };
  }

  // ═══════════════════════════════════════════════════════════════════════════
  // 1. CALLDATA LENGTH & SELECTOR BOUNDARIES
  // ═══════════════════════════════════════════════════════════════════════════

  describe("calldata length", () => {
    it("allows empty calldata (0 bytes) with a target-wide permission", async () => {
      const { roles, targetA, targetAddressA, roleKey, exec } =
        await loadFixture(setup);

      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);

      await viem.assertions.emitWithArgs(
        exec(targetAddressA, "0x"),
        targetA,
        "Invoked",
        ["0x00000000"],
      );
    });

    it("reverts with FunctionSignatureTooShort for 1-3 bytes across permission scopes", async () => {
      const { roles, targetAddressA, roleKey, exec } = await loadFixture(setup);

      const shortPayloads = ["0x12", "0x1234", "0x123456"] as const;

      // Global permission only
      await roles.write.allowFunctionGlobally([roleKey, DO_NOTHING, "0x"]);
      for (const data of shortPayloads) {
        await viem.assertions.revertWithCustomError(
          exec(targetAddressA, data),
          roles,
          "FunctionSignatureTooShort",
        );
      }

      // Target-specific function permission
      await roles.write.allowFunction([
        roleKey,
        targetAddressA,
        DO_NOTHING,
        "0x",
        ExecutionOptions.None,
      ]);
      for (const data of shortPayloads) {
        await viem.assertions.revertWithCustomError(
          exec(targetAddressA, data),
          roles,
          "FunctionSignatureTooShort",
        );
      }

      // Target-wide permission
      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);
      for (const data of shortPayloads) {
        await viem.assertions.revertWithCustomError(
          exec(targetAddressA, data),
          roles,
          "FunctionSignatureTooShort",
        );
      }
    });

    it("does not match empty calldata to local selector 0x00000000", async () => {
      const { roles, targetA, targetAddressA, roleKey, exec, fundAvatar } =
        await loadFixture(setup);

      await roles.write.allowFunction([
        roleKey,
        targetAddressA,
        "0x00000000",
        "0x",
        ExecutionOptions.Send,
      ]);
      await fundAvatar();

      // Explicit 4-byte 0x00000000 selector is allowed
      await viem.assertions.emitWithArgs(
        exec(targetAddressA, "0x00000000"),
        targetA,
        "Invoked",
        ["0x00000000"],
      );

      // Empty calldata must not match selector 0x00000000
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(targetAddressA, "0x"),
        roles,
        "TransactionNotAllowed",
        [targetAddressA, "0x00000000"],
      );

      // Empty calldata ETH transfer must also be rejected
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(targetAddressA, "0x", { value: parseEther("0.5") }),
        roles,
        "TransactionNotAllowed",
        [targetAddressA, "0x00000000"],
      );
    });

    it("does not match empty calldata to global selector 0x00000000", async () => {
      const { roles, targetA, targetAddressA, roleKey, exec } =
        await loadFixture(setup);

      await roles.write.allowFunctionGlobally([roleKey, "0x00000000", "0x"]);

      // Explicit 4-byte 0x00000000 selector resolves via global rule
      await viem.assertions.emitWithArgs(
        exec(targetAddressA, "0x00000000"),
        targetA,
        "Invoked",
        ["0x00000000"],
      );

      // Empty calldata must skip global lookup
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(targetAddressA, "0x"),
        roles,
        "TransactionNotAllowed",
        [targetAddressA, "0x00000000"],
      );
    });

    it("uses target-wide permission for empty calldata even when local selector 0x00000000 is set", async () => {
      const { roles, targetA, targetAddressA, roleKey, exec, fundAvatar } =
        await loadFixture(setup);

      await roles.write.allowFunction([
        roleKey,
        targetAddressA,
        "0x00000000",
        "0x",
        ExecutionOptions.Send,
      ]);
      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);
      await fundAvatar();

      // Empty calldata uses target-wide permission (None), not local 0x00000000 (Send)
      await viem.assertions.emitWithArgs(
        exec(targetAddressA, "0x"),
        targetA,
        "Invoked",
        ["0x00000000"],
      );
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(targetAddressA, "0x", { value: parseEther("0.1") }),
        roles,
        "SendNotAllowed",
        [targetAddressA],
      );

      // Explicit 4-byte 0x00000000 selector still uses the local Send permission
      await viem.assertions.emitWithArgs(
        exec(targetAddressA, "0x00000000", { value: parseEther("0.1") }),
        targetA,
        "Invoked",
        ["0x00000000"],
      );
    });
  });

  // ═══════════════════════════════════════════════════════════════════════════
  // 2. PERMISSION RESOLUTION
  // ═══════════════════════════════════════════════════════════════════════════

  describe("permission resolution", () => {
    describe("global permissions only", () => {
      it("reverts with TransactionNotAllowed when no rule exists", async () => {
        const { roles, targetAddressA, exec } = await loadFixture(setup);

        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, "0x"),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, "0x00000000"],
        );

        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({ abi, functionName: "doNothing" }),
          ),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, DO_NOTHING],
        );
      });

      it("resolves to global function entry on unprotected targets", async () => {
        const {
          roles,
          targetA,
          targetB,
          targetAddressA,
          targetAddressB,
          roleKey,
          exec,
        } = await loadFixture(setup);

        await roles.write.allowFunctionGlobally([roleKey, DO_NOTHING, "0x"]);

        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({ abi, functionName: "doNothing" }),
          ),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );

        await viem.assertions.emitWithArgs(
          exec(
            targetAddressB,
            encodeFunctionData({ abi, functionName: "doNothing" }),
          ),
          targetB,
          "Invoked",
          [DO_NOTHING],
        );
      });

      it("never applies global fallback to address(0), roles, avatar, or target, tracking setAvatar and setTarget", async () => {
        const {
          avatar,
          avatarAddress,
          roles,
          targetA,
          targetAddressA,
          roleKey,
          exec,
        } = await loadFixture(setup);

        const nextTarget = await viem.deployContract("TestAvatar");
        await roles.write.setTarget([nextTarget.address]);

        const execSelector = toFunctionSelector(
          "exec(address,uint256,bytes,uint8)",
        );
        const execCall = encodeFunctionData({
          abi: avatar.abi,
          functionName: "exec",
          args: [targetAddressA, 0n, DO_NOTHING, 0],
        });

        await roles.write.allowFunctionGlobally([roleKey, execSelector, "0x"]);

        for (const protectedAddress of [
          zeroAddress,
          roles.address,
          avatarAddress,
          nextTarget.address,
        ]) {
          await viem.assertions.revertWithCustomErrorWithArgs(
            exec(protectedAddress, execCall),
            roles,
            "TransactionNotAllowed",
            [protectedAddress, execSelector],
          );
        }

        // Moving `target` back to `avatar` unblocks `nextTarget` as an ordinary external contract
        await roles.write.setTarget([avatarAddress]);
        await viem.assertions.emitWithArgs(
          exec(nextTarget.address, execCall),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );

        // Moving `avatar` to `nextTarget` blocks it again while `target` (`avatarAddress`) stays blocked
        await roles.write.setAvatar([nextTarget.address]);
        for (const protectedAddress of [avatarAddress, nextTarget.address]) {
          await viem.assertions.revertWithCustomErrorWithArgs(
            exec(protectedAddress, execCall),
            roles,
            "TransactionNotAllowed",
            [protectedAddress, execSelector],
          );
        }
      });

      it("still honors explicit per-function and target-wide grants on roles, avatar, and target", async () => {
        const {
          avatar,
          avatarAddress,
          roles,
          member,
          targetA,
          targetAddressA,
          roleKey,
          exec,
        } = await loadFixture(setup);

        const nextTarget = await viem.deployContract("TestAvatar");
        await roles.write.setTarget([nextTarget.address]);

        const execSelector = toFunctionSelector(
          "exec(address,uint256,bytes,uint8)",
        );
        const execCall = encodeFunctionData({
          abi: avatar.abi,
          functionName: "exec",
          args: [targetAddressA, 0n, DO_NOTHING, 0],
        });
        const versionSelector = toFunctionSelector("VERSION()");

        await roles.write.allowFunctionGlobally([roleKey, DO_NOTHING, "0x"]);
        await roles.write.allowFunctionGlobally([roleKey, execSelector, "0x"]);
        await roles.write.allowFunctionGlobally([
          roleKey,
          versionSelector,
          "0x",
        ]);

        await roles.write.allowFunction([
          roleKey,
          avatarAddress,
          execSelector,
          "0x",
          ExecutionOptions.None,
        ]);
        await roles.write.allowTarget([
          roleKey,
          nextTarget.address,
          "0x",
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunction([
          roleKey,
          roles.address,
          versionSelector,
          "0x",
          ExecutionOptions.None,
        ]);

        // Explicit grants succeed on all three protected contracts
        await viem.assertions.emitWithArgs(
          exec(avatarAddress, execCall),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );
        await viem.assertions.emitWithArgs(
          exec(nextTarget.address, execCall),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );
        await roles.write.execTransactionWithRole(
          [roles.address, 0n, versionSelector, 0, roleKey],
          { account: member.account },
        );

        // Unconfigured selectors on `avatar` and `roles` still do not fall through to global
        for (const protectedAddress of [avatarAddress, roles.address]) {
          await viem.assertions.revertWithCustomErrorWithArgs(
            exec(protectedAddress, DO_NOTHING),
            roles,
            "TransactionNotAllowed",
            [protectedAddress, DO_NOTHING],
          );
        }

        // Clearing `nextTarget`'s target-wide grant does not expose global fallback
        await roles.write.clearTarget([roleKey, nextTarget.address]);
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(nextTarget.address, execCall),
          roles,
          "TransactionNotAllowed",
          [nextTarget.address, execSelector],
        );
      });
    });

    describe("target-wide permission", () => {
      it("allows any function on target", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          "0x",
          ExecutionOptions.None,
        ]);

        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({ abi, functionName: "doNothing" }),
          ),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );

        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [42n],
            }),
          ),
          targetA,
          "Invoked",
          [ONE_PARAM],
        );
      });

      it("takes precedence over a looser global function entry", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          await eqFirstParam(42),
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunctionGlobally([roleKey, ONE_PARAM, "0x"]);

        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [42n],
            }),
          ),
          targetA,
          "Invoked",
          [ONE_PARAM],
        );

        // 99 fails — target rule governs, does not fall through to global
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [99n],
            }),
          ),
          roles,
          "ConditionViolation",
          [Status.NotEqual],
        );
      });

      it("governs unconfigured selectors even when another selector has a function entry", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        const otherCall = (value: bigint) =>
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "otherParamStatic",
              args: [value],
            }),
          );

        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          await eqFirstParam(42),
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          ONE_PARAM,
          await eqFirstParam(99),
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunctionGlobally([
          roleKey,
          toFunctionSelector("otherParamStatic(uint256)"),
          "0x",
        ]);

        // Unconfigured selector falls back to target-wide (42), not global
        await viem.assertions.emitWithArgs(otherCall(42n), targetA, "Invoked", [
          toFunctionSelector("otherParamStatic(uint256)"),
        ]);
        await viem.assertions.revertWithCustomErrorWithArgs(
          otherCall(99n),
          roles,
          "ConditionViolation",
          [Status.NotEqual],
        );
      });
    });

    describe("per-function permission", () => {
      it("allows only permitted selectors and reverts TransactionNotAllowed for others", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          DO_NOTHING,
          "0x",
          ExecutionOptions.None,
        ]);

        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({ abi, functionName: "doNothing" }),
          ),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );

        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [42n],
            }),
          ),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, ONE_PARAM],
        );
      });

      it("takes precedence over a target-wide permission without merging options or falling through", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec, fundAvatar } =
          await loadFixture(setup);
        await fundAvatar();

        const call = (
          value: bigint,
          opts: { value?: bigint; operation?: number } = {},
        ) =>
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [value],
            }),
            opts,
          );

        // Target-wide is unconstrained with Both; per-function is stricter (== 42, None)
        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          "0x",
          ExecutionOptions.Both,
        ]);
        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          ONE_PARAM,
          await eqFirstParam(42),
          ExecutionOptions.None,
        ]);

        await viem.assertions.emitWithArgs(call(42n), targetA, "Invoked", [
          ONE_PARAM,
        ]);

        // Rejections must not fall through to the looser target-wide permission
        await viem.assertions.revertWithCustomErrorWithArgs(
          call(99n),
          roles,
          "ConditionViolation",
          [Status.NotEqual],
        );
        await viem.assertions.revertWithCustomErrorWithArgs(
          call(42n, { value: 1n }),
          roles,
          "SendNotAllowed",
          [targetAddressA],
        );
        await viem.assertions.revertWithCustomErrorWithArgs(
          call(42n, { operation: 1 }),
          roles,
          "DelegateCallNotAllowed",
          [targetAddressA],
        );
      });

      it("takes precedence over a global function entry for the same selector", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          ONE_PARAM,
          await eqFirstParam(42),
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunctionGlobally([roleKey, ONE_PARAM, "0x"]);

        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [42n],
            }),
          ),
          targetA,
          "Invoked",
          [ONE_PARAM],
        );

        // 99 fails — target-specific function rule governs, not global
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [99n],
            }),
          ),
          roles,
          "ConditionViolation",
          [Status.NotEqual],
        );
      });

      it("falls back to global function entry when selector is not configured on target", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          DO_NOTHING,
          "0x",
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunctionGlobally([roleKey, ONE_PARAM, "0x"]);

        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [42n],
            }),
          ),
          targetA,
          "Invoked",
          [ONE_PARAM],
        );
      });

      it("handles boundary selector 0xffffffff independently of the target-wide permission", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        const maxSelector = "0xffffffff" as const;
        const payload = (n: number) =>
          (maxSelector +
            encodeAbiParameters(parseAbiParameters("uint256"), [
              BigInt(n),
            ]).slice(2)) as Hex;

        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          maxSelector,
          await eqFirstParam(42),
          ExecutionOptions.None,
        ]);
        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          await eqFirstParam(100),
          ExecutionOptions.None,
        ]);

        await viem.assertions.emitWithArgs(
          exec(targetAddressA, payload(42)),
          targetA,
          "Invoked",
          [maxSelector],
        );
        await viem.assertions.revertWithCustomError(
          exec(targetAddressA, payload(100)),
          roles,
          "ConditionViolation",
        );
        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [100n],
            }),
          ),
          targetA,
          "Invoked",
          [ONE_PARAM],
        );
      });
    });

    describe("explicit denies", () => {
      it("blocks target and global fallback for one function until cleared", async () => {
        const {
          roles,
          targetA,
          targetAddressA,
          targetB,
          targetAddressB,
          roleKey,
          exec,
        } = await loadFixture(setup);
        const entry = [roleKey, targetAddressA, DO_NOTHING] as const;
        const expectDenied = () =>
          viem.assertions.revertWithCustomErrorWithArgs(
            exec(targetAddressA, DO_NOTHING),
            roles,
            "TransactionNotAllowed",
            [targetAddressA, DO_NOTHING],
          );

        await roles.write.denyFunction(entry);
        await roles.write.allowFunctionGlobally([roleKey, DO_NOTHING, "0x"]);
        await expectDenied();
        await viem.assertions.emitWithArgs(
          exec(targetAddressB, DO_NOTHING),
          targetB,
          "Invoked",
          [DO_NOTHING],
        );

        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          "0x",
          ExecutionOptions.Both,
        ]);
        await expectDenied();
        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [1n],
            }),
          ),
          targetA,
          "Invoked",
          [ONE_PARAM],
        );

        await roles.write.clearFunction(entry);
        await viem.assertions.emitWithArgs(
          exec(targetAddressA, DO_NOTHING),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );
      });

      it("denies empty calldata and global fallback but preserves per-function grants", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);
        const target = [roleKey, targetAddressA] as const;
        const entry = [...target, DO_NOTHING] as const;
        const expectAllowed = () =>
          viem.assertions.emitWithArgs(
            exec(targetAddressA, DO_NOTHING),
            targetA,
            "Invoked",
            [DO_NOTHING],
          );

        await roles.write.allowFunctionGlobally([roleKey, DO_NOTHING, "0x"]);
        await roles.write.allowTarget([...target, "0x", ExecutionOptions.None]);
        await roles.write.allowFunction([
          ...entry,
          "0x",
          ExecutionOptions.None,
        ]);
        await roles.write.denyTarget(target);
        await expectAllowed();
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, "0x00000000"],
        );

        await roles.write.clearFunction(entry);
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, DO_NOTHING),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, DO_NOTHING],
        );
        await roles.write.clearTarget(target);
        await expectAllowed();
      });

      it("allows replacing a deny at either scope and checks denies before execution options", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);
        const target = [roleKey, targetAddressA] as const;
        const entry = [...target, DO_NOTHING] as const;

        await roles.write.denyTarget(target);
        await roles.write.allowTarget([...target, "0x", ExecutionOptions.None]);
        await viem.assertions.emitWithArgs(
          exec(targetAddressA),
          targetA,
          "Invoked",
          ["0x00000000"],
        );

        await roles.write.allowFunction([
          ...entry,
          "0x",
          ExecutionOptions.Both,
        ]);
        await roles.write.denyFunction(entry);
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, DO_NOTHING, { operation: 1 }),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, DO_NOTHING],
        );
        await roles.write.allowFunction([
          ...entry,
          "0x",
          ExecutionOptions.None,
        ]);
        await viem.assertions.emitWithArgs(
          exec(targetAddressA, DO_NOTHING),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );
      });
    });

    describe("precedence and independence", () => {
      it("resolves most specific first and restores fallback one layer at a time", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);
        const call = (value: bigint) =>
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [value],
            }),
          );

        await roles.write.allowFunctionGlobally([
          roleKey,
          ONE_PARAM,
          await eqFirstParam(3),
        ]);
        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          await eqFirstParam(2),
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          ONE_PARAM,
          await eqFirstParam(1),
          ExecutionOptions.None,
        ]);

        // Level 1: per-function wins
        await viem.assertions.emitWithArgs(call(1n), targetA, "Invoked", [
          ONE_PARAM,
        ]);
        await viem.assertions.revertWithCustomError(
          call(2n),
          roles,
          "ConditionViolation",
        );
        await viem.assertions.revertWithCustomError(
          call(3n),
          roles,
          "ConditionViolation",
        );

        // Clear level 1 -> exposes level 2 (target-wide)
        await roles.write.clearFunction([roleKey, targetAddressA, ONE_PARAM]);
        await viem.assertions.emitWithArgs(call(2n), targetA, "Invoked", [
          ONE_PARAM,
        ]);
        await viem.assertions.revertWithCustomError(
          call(1n),
          roles,
          "ConditionViolation",
        );
        await viem.assertions.revertWithCustomError(
          call(3n),
          roles,
          "ConditionViolation",
        );

        // Clear level 2 -> exposes level 3 (global)
        await roles.write.clearTarget([roleKey, targetAddressA]);
        await viem.assertions.emitWithArgs(call(3n), targetA, "Invoked", [
          ONE_PARAM,
        ]);
        await viem.assertions.revertWithCustomError(
          call(1n),
          roles,
          "ConditionViolation",
        );
        await viem.assertions.revertWithCustomError(
          call(2n),
          roles,
          "ConditionViolation",
        );

        // Clear level 3 -> no permission remains
        await roles.write.clearFunctionGlobally([roleKey, ONE_PARAM]);
        await viem.assertions.revertWithCustomErrorWithArgs(
          call(3n),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, ONE_PARAM],
        );
      });

      it("does not let allowTarget override a previously granted per-function permission", async () => {
        const { roles, targetAddressA, roleKey, exec, fundAvatar } =
          await loadFixture(setup);
        await fundAvatar();

        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          DO_NOTHING,
          "0x",
          ExecutionOptions.Send,
        ]);
        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          "0x",
          ExecutionOptions.None,
        ]);

        // Per-function entry keeps Send enabled regardless of grant order
        await exec(targetAddressA, DO_NOTHING, { value: 1n });

        // Empty calldata uses the target-wide None option
        await exec(targetAddressA, "0x");
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, "0x", { value: 1n }),
          roles,
          "SendNotAllowed",
          [targetAddressA],
        );
      });

      it("clearTarget removes only the target-wide entry, leaving function and global entries intact", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          DO_NOTHING,
          "0x",
          ExecutionOptions.None,
        ]);
        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          "0x",
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunctionGlobally([roleKey, ONE_PARAM, "0x"]);

        await roles.write.clearTarget([roleKey, targetAddressA]);

        // Target-wide paths without a function or global fallback are blocked
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, "0x"),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, "0x00000000"],
        );
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "otherParamStatic",
              args: [1n],
            }),
          ),
          roles,
          "TransactionNotAllowed",
          [targetAddressA, toFunctionSelector("otherParamStatic(uint256)")],
        );

        // Local per-function permission stays allowed
        await viem.assertions.emitWithArgs(
          exec(targetAddressA, DO_NOTHING),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );

        // Global permission stays allowed
        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [42n],
            }),
          ),
          targetA,
          "Invoked",
          [ONE_PARAM],
        );
      });

      it("clearFunction clears only target-specific entry, exposing global fallback", async () => {
        const {
          roles,
          targetA,
          targetB,
          targetAddressA,
          targetAddressB,
          roleKey,
          exec,
        } = await loadFixture(setup);

        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          ONE_PARAM,
          await eqFirstParam(42),
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunctionGlobally([roleKey, ONE_PARAM, "0x"]);

        await roles.write.clearFunction([roleKey, targetAddressA, ONE_PARAM]);

        // Target-specific constraint is gone — global fallback allows param == 99
        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [99n],
            }),
          ),
          targetA,
          "Invoked",
          [ONE_PARAM],
        );

        // Global still works on other targets
        await viem.assertions.emitWithArgs(
          exec(
            targetAddressB,
            encodeFunctionData({
              abi,
              functionName: "oneParamStatic",
              args: [99n],
            }),
          ),
          targetB,
          "Invoked",
          [ONE_PARAM],
        );
      });

      it("clearFunctionGlobally clears only global entry, preserving target-specific entries", async () => {
        const {
          roles,
          targetA,
          targetAddressA,
          targetAddressB,
          roleKey,
          exec,
        } = await loadFixture(setup);

        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          DO_NOTHING,
          "0x",
          ExecutionOptions.None,
        ]);
        await roles.write.allowFunctionGlobally([roleKey, DO_NOTHING, "0x"]);

        await roles.write.clearFunctionGlobally([roleKey, DO_NOTHING]);

        // Target-specific still works
        await viem.assertions.emitWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({ abi, functionName: "doNothing" }),
          ),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );

        // Global no longer works on other targets
        await viem.assertions.revertWithCustomError(
          exec(
            targetAddressB,
            encodeFunctionData({ abi, functionName: "doNothing" }),
          ),
          roles,
          "TransactionNotAllowed",
        );
      });

      it("keeps function entries isolated across targets and selectors", async () => {
        const { roles, targetAddressA, targetAddressB, roleKey, exec } =
          await loadFixture(setup);

        const oneParamCall = encodeFunctionData({
          abi,
          functionName: "oneParamStatic",
          args: [42n],
        });
        for (const target of [targetAddressA, targetAddressB]) {
          for (const selector of [DO_NOTHING, ONE_PARAM]) {
            await roles.write.allowFunction([
              roleKey,
              target,
              selector,
              "0x",
              ExecutionOptions.Both,
            ]);
          }
        }

        // Updating and clearing DO_NOTHING on A affects neither ONE_PARAM on A nor target B
        await roles.write.allowFunction([
          roleKey,
          targetAddressA,
          DO_NOTHING,
          "0x",
          ExecutionOptions.None,
        ]);
        await viem.assertions.revertWithCustomError(
          exec(targetAddressA, DO_NOTHING, { operation: 1 }),
          roles,
          "DelegateCallNotAllowed",
        );
        await exec(targetAddressA, oneParamCall, { operation: 1 });
        await exec(targetAddressB, DO_NOTHING, { operation: 1 });

        await roles.write.clearFunction([roleKey, targetAddressA, DO_NOTHING]);
        await viem.assertions.revertWithCustomError(
          exec(targetAddressA, DO_NOTHING),
          roles,
          "TransactionNotAllowed",
        );
        await exec(targetAddressA, oneParamCall);
        await exec(targetAddressB, DO_NOTHING);
      });
    });
  });

  // ═══════════════════════════════════════════════════════════════════════════
  // 3. EXECUTION OPTIONS
  // ═══════════════════════════════════════════════════════════════════════════

  describe("execution options", () => {
    const scopes = [
      {
        label: "target-wide permission",
        data: "0x" as Hex,
        expectedSelector: "0x00000000" as Hex,
        configure: async (
          roles: RolesContract,
          roleKey: Hex,
          target: Address,
          options: ExecutionOptions,
        ) => {
          await roles.write.allowTarget([roleKey, target, "0x", options]);
        },
      },
      {
        label: "target-specific function permission",
        data: encodeFunctionData({ abi, functionName: "doNothing" }),
        expectedSelector: DO_NOTHING,
        configure: async (
          roles: RolesContract,
          roleKey: Hex,
          target: Address,
          options: ExecutionOptions,
        ) => {
          await roles.write.allowFunction([
            roleKey,
            target,
            DO_NOTHING,
            "0x",
            options,
          ]);
        },
      },
    ];

    for (const scope of scopes) {
      describe(scope.label, () => {
        it("None: allows Call(0), blocks Send and DelegateCall", async () => {
          const { roles, targetA, targetAddressA, roleKey, exec, fundAvatar } =
            await loadFixture(setup);

          await scope.configure(
            roles,
            roleKey,
            targetAddressA,
            ExecutionOptions.None,
          );
          await fundAvatar();

          await viem.assertions.emitWithArgs(
            exec(targetAddressA, scope.data),
            targetA,
            "Invoked",
            [scope.expectedSelector],
          );

          await viem.assertions.revertWithCustomErrorWithArgs(
            exec(targetAddressA, scope.data, {
              value: parseEther("0.1"),
            }),
            roles,
            "SendNotAllowed",
            [targetAddressA],
          );

          await viem.assertions.revertWithCustomErrorWithArgs(
            exec(targetAddressA, scope.data, { operation: 1 }),
            roles,
            "DelegateCallNotAllowed",
            [targetAddressA],
          );
        });

        it("Send: allows value transfer, still blocks DelegateCall", async () => {
          const {
            roles,
            avatarAddress,
            targetA,
            targetAddressA,
            roleKey,
            exec,
            fundAvatar,
          } = await loadFixture(setup);

          await scope.configure(
            roles,
            roleKey,
            targetAddressA,
            ExecutionOptions.Send,
          );
          await fundAvatar();

          const amount = parseEther("0.1");
          await viem.assertions.balancesHaveChanged(
            exec(targetAddressA, scope.data, { value: amount }),
            [
              { address: avatarAddress, amount: -amount },
              { address: targetAddressA, amount },
            ],
          );

          await viem.assertions.revertWithCustomErrorWithArgs(
            exec(targetAddressA, scope.data, { operation: 1 }),
            roles,
            "DelegateCallNotAllowed",
            [targetAddressA],
          );

          // Verify zero-value Call also still works
          await viem.assertions.emitWithArgs(
            exec(targetAddressA, scope.data),
            targetA,
            "Invoked",
            [scope.expectedSelector],
          );
        });

        it("DelegateCall: allows DelegateCall and Call(0), still blocks Send", async () => {
          const {
            roles,
            avatarAddress,
            targetA,
            targetAddressA,
            roleKey,
            exec,
            fundAvatar,
          } = await loadFixture(setup);

          await scope.configure(
            roles,
            roleKey,
            targetAddressA,
            ExecutionOptions.DelegateCall,
          );
          await fundAvatar();

          // DelegateCall executes in avatar's context
          const avatarTarget = await viem.getContractAt(
            "TestContract",
            avatarAddress,
          );
          await viem.assertions.emitWithArgs(
            exec(targetAddressA, scope.data, { operation: 1 }),
            avatarTarget,
            "Invoked",
            [scope.expectedSelector],
          );

          // Regular Call with 0 value still works
          await viem.assertions.emitWithArgs(
            exec(targetAddressA, scope.data),
            targetA,
            "Invoked",
            [scope.expectedSelector],
          );

          // Sending ETH value is still blocked
          await viem.assertions.revertWithCustomErrorWithArgs(
            exec(targetAddressA, scope.data, {
              value: parseEther("0.1"),
            }),
            roles,
            "SendNotAllowed",
            [targetAddressA],
          );
        });

        it("Both: allows Send, DelegateCall, and both together", async () => {
          const {
            roles,
            avatarAddress,
            targetAddressA,
            roleKey,
            exec,
            fundAvatar,
          } = await loadFixture(setup);

          await scope.configure(
            roles,
            roleKey,
            targetAddressA,
            ExecutionOptions.Both,
          );
          await fundAvatar();

          const amount = parseEther("0.1");
          await viem.assertions.balancesHaveChanged(
            exec(targetAddressA, scope.data, { value: amount }),
            [
              { address: avatarAddress, amount: -amount },
              { address: targetAddressA, amount },
            ],
          );

          const avatarTarget = await viem.getContractAt(
            "TestContract",
            avatarAddress,
          );
          await viem.assertions.emitWithArgs(
            exec(targetAddressA, scope.data, { operation: 1 }),
            avatarTarget,
            "Invoked",
            [scope.expectedSelector],
          );

          // Combined value > 0 and DelegateCall passes both option checks
          await viem.assertions.emitWithArgs(
            exec(targetAddressA, scope.data, { value: amount, operation: 1 }),
            avatarTarget,
            "Invoked",
            [scope.expectedSelector],
          );
        });
      });
    }

    describe("global function entry", () => {
      it("always blocks Send and DelegateCall while allowing Call(0)", async () => {
        const { roles, targetA, targetAddressA, roleKey, exec, fundAvatar } =
          await loadFixture(setup);

        await roles.write.allowFunctionGlobally([roleKey, DO_NOTHING, "0x"]);
        await fundAvatar();

        const data = encodeFunctionData({ abi, functionName: "doNothing" });

        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, data, { value: 1n }),
          roles,
          "SendNotAllowed",
          [targetAddressA],
        );

        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, data, { operation: 1 }),
          roles,
          "DelegateCallNotAllowed",
          [targetAddressA],
        );

        await viem.assertions.emitWithArgs(
          exec(targetAddressA, data),
          targetA,
          "Invoked",
          [DO_NOTHING],
        );
      });
    });
  });

  // ═══════════════════════════════════════════════════════════════════════════
  // 4. CONDITION EVALUATION & CHECK ORDERING
  // ═══════════════════════════════════════════════════════════════════════════

  describe("condition evaluation & check ordering", () => {
    it("evaluates target-level condition regardless of which function is called", async () => {
      const { roles, targetA, targetAddressA, roleKey, exec } =
        await loadFixture(setup);

      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        await eqFirstParam(100),
        ExecutionOptions.None,
      ]);

      await viem.assertions.emitWithArgs(
        exec(
          targetAddressA,
          encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [100n],
          }),
        ),
        targetA,
        "Invoked",
        [ONE_PARAM],
      );

      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          targetAddressA,
          encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [50n],
          }),
        ),
        roles,
        "ConditionViolation",
        [Status.NotEqual],
      );

      await exec(
        targetAddressA,
        encodeFunctionData({
          abi,
          functionName: "otherParamStatic",
          args: [100n],
        }),
      );

      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          targetAddressA,
          encodeFunctionData({
            abi,
            functionName: "otherParamStatic",
            args: [200n],
          }),
        ),
        roles,
        "ConditionViolation",
        [Status.NotEqual],
      );
    });

    it("evaluates function-specific conditions", async () => {
      const { roles, targetA, targetAddressA, roleKey, exec } =
        await loadFixture(setup);

      await roles.write.allowFunction([
        roleKey,
        targetAddressA,
        ONE_PARAM,
        await eqFirstParam(42),
        ExecutionOptions.None,
      ]);

      await viem.assertions.emitWithArgs(
        exec(
          targetAddressA,
          encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [42n],
          }),
        ),
        targetA,
        "Invoked",
        [ONE_PARAM],
      );

      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          targetAddressA,
          encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [99n],
          }),
        ),
        roles,
        "ConditionViolation",
        [Status.NotEqual],
      );
    });

    it("evaluates global function conditions", async () => {
      const { roles, targetA, targetAddressA, roleKey, exec } =
        await loadFixture(setup);

      await roles.write.allowFunctionGlobally([
        roleKey,
        ONE_PARAM,
        await eqFirstParam(100),
      ]);

      await viem.assertions.emitWithArgs(
        exec(
          targetAddressA,
          encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [100n],
          }),
        ),
        targetA,
        "Invoked",
        [ONE_PARAM],
      );

      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          targetAddressA,
          encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [50n],
          }),
        ),
        roles,
        "ConditionViolation",
        [Status.NotEqual],
      );
    });

    describe("check ordering", () => {
      it("reverts SendNotAllowed before DelegateCallNotAllowed when both are disallowed", async () => {
        const { roles, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          "0x",
          ExecutionOptions.None,
        ]);

        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(
            targetAddressA,
            encodeFunctionData({ abi, functionName: "doNothing" }),
            {
              value: 1n,
              operation: 1,
            },
          ),
          roles,
          "SendNotAllowed",
          [targetAddressA],
        );
      });

      it("enforces ExecutionOptions before evaluating conditions", async () => {
        const { roles, targetAddressA, roleKey, exec } =
          await loadFixture(setup);

        await roles.write.allowTarget([
          roleKey,
          targetAddressA,
          await eqFirstParam(42),
          ExecutionOptions.None,
        ]);

        const violatingData = encodeFunctionData({
          abi,
          functionName: "oneParamStatic",
          args: [99n],
        });

        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, violatingData, { value: 1n }),
          roles,
          "SendNotAllowed",
          [targetAddressA],
        );

        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(targetAddressA, violatingData, { operation: 1 }),
          roles,
          "DelegateCallNotAllowed",
          [targetAddressA],
        );
      });
    });
  });

  // ═══════════════════════════════════════════════════════════════════════════
  // 5. TRANSACTION UNWRAPPING
  // ═══════════════════════════════════════════════════════════════════════════

  describe("transaction unwrapping", () => {
    it("unwraps and authorizes batch transactions without requiring permission for MultiSend", async () => {
      const {
        roles,
        targetA,
        targetAddressA,
        roleKey,
        exec,
        multisendAddress,
        encodeBatch,
      } = await loadFixture(setupMultiSend);

      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);

      const batchData = encodeBatch([
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({ abi, functionName: "doNothing" }),
        },
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [42n],
          }),
        },
      ]);

      const hash = await exec(multisendAddress, batchData, { operation: 1 });
      await viem.assertions.emitWithArgs(hash, targetA, "Invoked", [
        DO_NOTHING,
      ]);
      await viem.assertions.emitWithArgs(hash, targetA, "Invoked", [ONE_PARAM]);
    });

    it("does not match short calldata (< 4 bytes) to an unwrapper", async () => {
      const {
        roles,
        targetA,
        targetAddressA,
        roleKey,
        exec,
        unwrapperAddress,
      } = await loadFixture(setupMultiSend);

      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);

      // Register unwrappers for selectors with trailing zero bytes
      for (const selector of [
        "0x00000000",
        "0x12000000",
        "0x12340000",
        "0x12345600",
      ] as const) {
        await roles.write.setTransactionUnwrapper([
          targetAddressA,
          selector,
          unwrapperAddress,
        ]);
      }

      // 0 bytes bypasses unwrapper lookup and succeeds with a target-wide permission
      await viem.assertions.emitWithArgs(
        exec(targetAddressA, "0x"),
        targetA,
        "Invoked",
        ["0x00000000"],
      );

      // 1-3 bytes bypass unwrapper lookup and revert FunctionSignatureTooShort
      for (const shortData of ["0x12", "0x1234", "0x123456"] as const) {
        await viem.assertions.revertWithCustomError(
          exec(targetAddressA, shortData),
          roles,
          "FunctionSignatureTooShort",
        );
      }
    });

    it("reverts MalformedMultiEntrypoint when unwrapper rejects payload, value, or operation", async () => {
      const {
        roles,
        targetAddressA,
        roleKey,
        exec,
        fundAvatar,
        multisend,
        multisendAddress,
        encodeBatch,
      } = await loadFixture(setupMultiSend);

      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);
      await fundAvatar();

      // Empty multisend payload
      const emptyPayload = encodeFunctionData({
        abi: multisend.abi,
        functionName: "multiSend",
        args: ["0x"],
      });
      await viem.assertions.revertWithCustomError(
        exec(multisendAddress, emptyPayload, { operation: 1 }),
        roles,
        "MalformedMultiEntrypoint",
      );

      const validBatch = encodeBatch([
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({ abi, functionName: "doNothing" }),
        },
      ]);

      // Outer Call instead of DelegateCall
      await viem.assertions.revertWithCustomError(
        exec(multisendAddress, validBatch, { operation: 0 }),
        roles,
        "MalformedMultiEntrypoint",
      );

      // Non-zero outer ETH value
      await viem.assertions.revertWithCustomError(
        exec(multisendAddress, validBatch, { value: 1n, operation: 1 }),
        roles,
        "MalformedMultiEntrypoint",
      );
    });

    it("refuses bundle entries to zeroAddress, roles, avatar, and target under a global function entry", async () => {
      const {
        avatarAddress,
        roles,
        targetA,
        targetAddressA,
        roleKey,
        exec,
        multisendAddress,
        encodeBatch,
      } = await loadFixture(setupMultiSend);

      const nextTarget = await viem.deployContract("TestAvatar");
      await roles.write.setTarget([nextTarget.address]);

      await roles.write.allowFunctionGlobally([roleKey, DO_NOTHING, "0x"]);
      const doNothing = encodeFunctionData({ abi, functionName: "doNothing" });

      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(zeroAddress, doNothing),
        roles,
        "TransactionNotAllowed",
        [zeroAddress, DO_NOTHING],
      );

      // In a bundle, MultiSendUnwrapper rejects zeroAddress upfront
      const entry = (to: Address) => ({
        to,
        value: 0n,
        operation: 0,
        data: doNothing,
      });
      await viem.assertions.revertWithCustomError(
        exec(
          multisendAddress,
          encodeBatch([entry(targetAddressA), entry(zeroAddress)]),
          { operation: 1 },
        ),
        roles,
        "MalformedMultiEntrypoint",
      );

      // Bundle entries to `roles`, `avatar`, and `target` reach per-entry authorization and fail global fallback
      for (const protectedAddress of [
        roles.address,
        avatarAddress,
        nextTarget.address,
      ]) {
        await viem.assertions.revertWithCustomErrorWithArgs(
          exec(
            multisendAddress,
            encodeBatch([entry(targetAddressA), entry(protectedAddress)]),
            { operation: 1 },
          ),
          roles,
          "TransactionNotAllowed",
          [protectedAddress, DO_NOTHING],
        );
      }

      // Both calls execute when the second destination is also valid.
      const hash = await exec(
        multisendAddress,
        encodeBatch([entry(targetAddressA), entry(targetAddressA)]),
        { operation: 1 },
      );
      const publicClient = await viem.getPublicClient();
      const receipt = await publicClient.waitForTransactionReceipt({ hash });
      const selectors = parseEventLogs({
        abi: targetA.abi,
        eventName: "Invoked",
        logs: receipt.logs.filter((log) =>
          isAddressEqual(log.address, targetAddressA),
        ),
      }).map((log) => log.args.selector);
      assert.deepEqual(selectors, [DO_NOTHING, DO_NOTHING]);
    });

    it("reverts MalformedMultiEntrypoint when a custom unwrapper returns an empty array", async () => {
      const { roles, targetAddressA, roleKey, exec } = await loadFixture(setup);

      const payload = encodeFunctionData({ abi, functionName: "doNothing" });

      // Without an unwrapper, a member with no permissions is rejected
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(targetAddressA, payload),
        roles,
        "TransactionNotAllowed",
        [targetAddressA, DO_NOTHING],
      );

      // Register a custom unwrapper that returns an empty array
      const emptyUnwrapper = await viem.deployContract("TestEmptyUnwrapper");
      await roles.write.setTransactionUnwrapper([
        targetAddressA,
        DO_NOTHING,
        emptyUnwrapper.address,
      ]);

      // Empty unwrapped bundle must revert instead of executing unchecked
      await viem.assertions.revertWithCustomError(
        exec(targetAddressA, payload),
        roles,
        "MalformedMultiEntrypoint",
      );

      // Still reverts even if the target is otherwise allowed on the role
      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);
      await viem.assertions.revertWithCustomError(
        exec(targetAddressA, payload),
        roles,
        "MalformedMultiEntrypoint",
      );
    });

    it("enforces permissions, execution options, conditions, and calldata length on each unwrapped entry", async () => {
      const {
        roles,
        targetAddressA,
        targetAddressB,
        roleKey,
        exec,
        fundAvatar,
        multisendAddress,
        encodeBatch,
      } = await loadFixture(setupMultiSend);

      await roles.write.allowFunction([
        roleKey,
        targetAddressA,
        ONE_PARAM,
        await eqFirstParam(42),
        ExecutionOptions.None,
      ]);
      await fundAvatar();

      const validEntry: MetaTransaction = {
        to: targetAddressA,
        value: 0n,
        operation: 0,
        data: encodeFunctionData({
          abi,
          functionName: "oneParamStatic",
          args: [42n],
        }),
      };

      // Unauthorized inner target
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          multisendAddress,
          encodeBatch([
            validEntry,
            {
              to: targetAddressB,
              value: 0n,
              operation: 0,
              data: encodeFunctionData({ abi, functionName: "doNothing" }),
            },
          ]),
          { operation: 1 },
        ),
        roles,
        "TransactionNotAllowed",
        [targetAddressB, DO_NOTHING],
      );

      // Disallowed inner value transfer
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          multisendAddress,
          encodeBatch([validEntry, { ...validEntry, value: 1n }]),
          { operation: 1 },
        ),
        roles,
        "SendNotAllowed",
        [targetAddressA],
      );

      // Disallowed inner DelegateCall
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          multisendAddress,
          encodeBatch([validEntry, { ...validEntry, operation: 1 }]),
          { operation: 1 },
        ),
        roles,
        "DelegateCallNotAllowed",
        [targetAddressA],
      );

      // Inner condition violation
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          multisendAddress,
          encodeBatch([
            validEntry,
            {
              to: targetAddressA,
              value: 0n,
              operation: 0,
              data: encodeFunctionData({
                abi,
                functionName: "oneParamStatic",
                args: [99n],
              }),
            },
          ]),
          { operation: 1 },
        ),
        roles,
        "ConditionViolation",
        [Status.NotEqual],
      );

      // A missing argument stays missing even when another entry follows.
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(targetAddressA, ONE_PARAM),
        roles,
        "ConditionViolation",
        [Status.Malformed],
      );
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(
          multisendAddress,
          encodeBatch([{ ...validEntry, data: ONE_PARAM }, validEntry]),
          { operation: 1 },
        ),
        roles,
        "ConditionViolation",
        [Status.Malformed],
      );

      // Inner short calldata (1-3 bytes)
      await viem.assertions.revertWithCustomError(
        exec(
          multisendAddress,
          encodeBatch([
            validEntry,
            { to: targetAddressA, value: 0n, operation: 0, data: "0x1234" },
          ]),
          { operation: 1 },
        ),
        roles,
        "FunctionSignatureTooShort",
      );
    });

    it("blocks a denied inner function even when its target is allowed", async () => {
      const {
        roles,
        targetAddressA,
        roleKey,
        exec,
        multisendAddress,
        encodeBatch,
      } = await loadFixture(setupMultiSend);
      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);
      await roles.write.denyFunction([roleKey, targetAddressA, DO_NOTHING]);

      const data = encodeBatch([
        { to: targetAddressA, value: 0n, operation: 0, data: DO_NOTHING },
      ]);
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(multisendAddress, data, { operation: 1 }),
        roles,
        "TransactionNotAllowed",
        [targetAddressA, DO_NOTHING],
      );
    });

    it("threads allowance consumption across unwrapped entries and rejects when cumulative spend exceeds balance", async () => {
      const {
        roles,
        targetAddressA,
        roleKey,
        exec,
        multisendAddress,
        encodeBatch,
      } = await loadFixture(setupMultiSend);

      const ALLOWANCE_KEY = keccak256(toBytes("BATCH_ALLOWANCE"));
      await roles.write.setAllowance([ALLOWANCE_KEY, 1000n, 0n, 0n, 0n, 0n]);

      await roles.write.allowFunction([
        roleKey,
        targetAddressA,
        ONE_PARAM,
        await withinAllowanceFirstParam(ALLOWANCE_KEY),
        ExecutionOptions.None,
      ]);

      // 100 + 200 = 300 <= 1000 succeeds and settles to 700
      const okBatch = encodeBatch([
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [100n],
          }),
        },
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [200n],
          }),
        },
      ]);
      await viem.assertions.emitWithArgs(
        exec(multisendAddress, okBatch, { operation: 1 }),
        roles,
        "ConsumeAllowance",
        [ALLOWANCE_KEY, 300n, 700n],
      );

      // 400 + 400 = 800 > 700 rejects on the second entry before execution
      const overflowBatch = encodeBatch([
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [400n],
          }),
        },
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({
            abi,
            functionName: "oneParamStatic",
            args: [400n],
          }),
        },
      ]);
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(multisendAddress, overflowBatch, { operation: 1 }),
        roles,
        "ConditionViolation",
        [Status.AllowanceExceeded],
      );

      assert.equal((await roles.read.allowance([ALLOWANCE_KEY]))[0], 700n);
    });

    it("does not recursively unwrap nested bundles", async () => {
      const {
        roles,
        targetAddressA,
        roleKey,
        exec,
        multisendAddress,
        multiSendSelector,
        encodeBatch,
      } = await loadFixture(setupMultiSend);

      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);

      const innerBatch = encodeBatch([
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({ abi, functionName: "doNothing" }),
        },
      ]);
      const outerBatch = encodeBatch([
        {
          to: multisendAddress,
          value: 0n,
          operation: 1,
          data: innerBatch,
        },
      ]);

      // Inner call to MultiSend is checked via _authorizeCall, not unwrapped again
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(multisendAddress, outerBatch, { operation: 1 }),
        roles,
        "TransactionNotAllowed",
        [multisendAddress, multiSendSelector],
      );
    });

    it("restores normal transaction authorization when unwrapper is removed", async () => {
      const {
        roles,
        targetAddressA,
        roleKey,
        exec,
        multisendAddress,
        multiSendSelector,
        encodeBatch,
      } = await loadFixture(setupMultiSend);

      await roles.write.allowTarget([
        roleKey,
        targetAddressA,
        "0x",
        ExecutionOptions.None,
      ]);

      // Remove unwrapper
      await roles.write.setTransactionUnwrapper([
        multisendAddress,
        multiSendSelector,
        zeroAddress,
      ]);

      const batchData = encodeBatch([
        {
          to: targetAddressA,
          value: 0n,
          operation: 0,
          data: encodeFunctionData({ abi, functionName: "doNothing" }),
        },
      ]);

      // Now goes directly through _authorizeCall, where MultiSend has no permission
      await viem.assertions.revertWithCustomErrorWithArgs(
        exec(multisendAddress, batchData, { operation: 1 }),
        roles,
        "TransactionNotAllowed",
        [multisendAddress, multiSendSelector],
      );
    });
  });
});
