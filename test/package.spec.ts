import assert from "node:assert/strict";
import { describe, it } from "node:test";

import {
  capture,
  checkIntegrity,
  Encoding,
  evaluatorAbi,
  Interpretation,
  multiSendUnwrapperAbi,
  Operator,
  pack,
  rolesAbi,
  signTypedMessageLibAbi,
  Source,
  unpack,
  type Condition,
} from "@zodiaceco/roles-core";
import {
  Evaluator,
  MultiSendUnwrapper,
  Roles,
  SignTypedMessageLib,
} from "../artifacts/contracts.ts";

describe("roles-core package", () => {
  it("exports the public ABIs from the Solidity build", () => {
    assert.deepEqual(rolesAbi, Roles.abi);
    assert.deepEqual(evaluatorAbi, Evaluator.abi);
    assert.deepEqual(multiSendUnwrapperAbi, MultiSendUnwrapper.abi);
    assert.deepEqual(signTypedMessageLibAbi, SignTypedMessageLib.abi);
  });

  it("creates distinct handles for separate captures", () => {
    assert.notEqual(capture(), capture());
  });

  it("throws for unimplemented evaluator operations", () => {
    const data = capture();
    const condition: Condition = {
      shape: { encoding: Encoding.Buffer, as: data },
      rule: {
        operator: Operator.Equal,
        operands: [
          {
            source: Source.Calldata,
            interpretation: Interpretation.Raw,
            capture: data,
          },
          {
            source: Source.Literal,
            interpretation: Interpretation.Raw,
            literal: "0x12",
          },
        ],
      },
    };
    assert.throws(() => pack(condition), /pack is not implemented/);
    assert.throws(() => unpack("0x"), /unpack is not implemented/);
    assert.throws(
      () => checkIntegrity(condition),
      /checkIntegrity is not implemented/,
    );
  });
});
