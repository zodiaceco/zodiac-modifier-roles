import { after, describe, it } from "node:test";
import {
  encodeAbiParameters,
  encodeFunctionData,
  encodePacked,
  parseAbi,
  parseAbiParameters,
  toFunctionSelector,
} from "viem";

import { network } from "../../network.ts";

import { createSetup } from "../../setup.ts";
import {
  Encoding,
  Operator,
  ExecutionOptions,
  ConditionViolationStatus,
  flattenCondition,
  packConditions,
} from "../../utils.ts";

const connection = await network.create();
const { viem, networkHelpers } = connection;
const { loadFixture } = networkHelpers;
const { setupTestContract, setupFn } = createSetup(connection);
const setupOneParam = setupFn("function fn(uint256)");
const setupDynamicParam = setupFn("function fn(bytes)");

describe("Operator - GreaterThan", () => {
  after(async () => {
    await connection.close();
  });

  it("passes when value > compValue", async () => {
    const { allowFunction, invoke } = await loadFixture(setupOneParam);

    await allowFunction(
      flattenCondition({
        paramType: Encoding.AbiEncoded,
        operator: Operator.Matches,
        children: [
          {
            paramType: Encoding.Static,
            operator: Operator.GreaterThan,
            compValue: encodeAbiParameters(parseAbiParameters("uint256"), [
              100n,
            ]),
          },
        ],
      }),
      ExecutionOptions.None,
    );

    // 101 > 100 passes
    await invoke(101n);
  });

  it("fails when value <= compValue", async () => {
    const { roles, allowFunction, invoke } = await loadFixture(setupOneParam);

    await allowFunction(
      flattenCondition({
        paramType: Encoding.AbiEncoded,
        operator: Operator.Matches,
        children: [
          {
            paramType: Encoding.Static,
            operator: Operator.GreaterThan,
            compValue: encodeAbiParameters(parseAbiParameters("uint256"), [
              100n,
            ]),
          },
        ],
      }),
      ExecutionOptions.None,
    );

    // 100 == 100 fails
    await viem.assertions.revertWithCustomErrorWithArgs(
      invoke(100n),
      roles,
      "ConditionViolation",
      [ConditionViolationStatus.ParameterLessThanAllowed],
    );

    // 99 < 100 fails
    await viem.assertions.revertWithCustomErrorWithArgs(
      invoke(99n),
      roles,
      "ConditionViolation",
      [ConditionViolationStatus.ParameterLessThanAllowed],
    );
  });

  it("integrates with Slice operator", async () => {
    const { roles, allowFunction, invoke } =
      await loadFixture(setupDynamicParam);

    // Slice 4 bytes at offset 0, then GreaterThan comparison
    await allowFunction(
      flattenCondition({
        paramType: Encoding.AbiEncoded,
        operator: Operator.Matches,
        children: [
          {
            paramType: Encoding.Dynamic,
            operator: Operator.Slice,
            compValue: encodePacked(["uint16", "uint8"], [0, 4]), // shift=0, size=4
            children: [
              {
                paramType: Encoding.Static,
                operator: Operator.GreaterThan,
                compValue: encodeAbiParameters(parseAbiParameters("uint256"), [
                  100n,
                ]),
              },
            ],
          },
        ],
      }),
      ExecutionOptions.None,
    );

    // 0x00000065 = 101 > 100 passes
    await invoke("0x00000065");

    // 0x00000064 = 100 <= 100 fails
    await viem.assertions.revertWithCustomErrorWithArgs(
      invoke("0x00000064"),
      roles,
      "ConditionViolation",
      [ConditionViolationStatus.ParameterLessThanAllowed],
    );
  });

  it("compares ether value (msg.value)", async () => {
    const abi = parseAbi(["function fn()"]);
    const selector = toFunctionSelector(abi[0]);
    const { roles, member, testContractAddress, roleKey } =
      await loadFixture(setupTestContract);

    // GreaterThan on EtherValue: msg.value must be > 1000 wei
    await roles.write.allowFunction([
      roleKey,
      testContractAddress,
      selector,
      await packConditions(
        flattenCondition({
          paramType: Encoding.EtherValue,
          operator: Operator.GreaterThan,
          compValue: encodeAbiParameters(parseAbiParameters("uint256"), [
            1000n,
          ]),
        }),
      ),
      ExecutionOptions.Send,
    ]);

    // 1001 > 1000 passes
    await roles.write.execTransactionFromModule(
      [
        testContractAddress,
        1001n,
        encodeFunctionData({ abi, functionName: "fn" }),
        0,
      ],
      { account: member.account },
    );

    // 1000 <= 1000 fails
    await viem.assertions.revertWithCustomErrorWithArgs(
      roles.write.execTransactionFromModule(
        [
          testContractAddress,
          1000n,
          encodeFunctionData({ abi, functionName: "fn" }),
          0,
        ],
        { account: member.account },
      ),
      roles,
      "ConditionViolation",
      [ConditionViolationStatus.ParameterLessThanAllowed],
    );
  });

  describe("violation context", () => {
    it("reports the violating node index", async () => {
      const { roles, allowFunction, invoke } = await loadFixture(setupOneParam);

      await allowFunction(
        flattenCondition({
          paramType: Encoding.AbiEncoded,
          operator: Operator.Matches,
          children: [
            {
              paramType: Encoding.Static,
              operator: Operator.GreaterThan,
              compValue: encodeAbiParameters(parseAbiParameters("uint256"), [
                100n,
              ]),
            },
          ],
        }),
        ExecutionOptions.None,
      );

      await viem.assertions.revertWithCustomErrorWithArgs(
        invoke(50n),
        roles,
        "ConditionViolation",
        [ConditionViolationStatus.ParameterLessThanAllowed],
      );
    });
  });
});
