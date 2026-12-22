import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { maxInt256, minInt256, maxUint256, type Hex } from "viem";

import checkIntegrity from "../../src/evaluator/integrity.ts";
import { network } from "../network.ts";
import { flatten, type Condition } from "./helpers.ts";
import {
  Operator,
  and,
  bitmask,
  eq,
  every,
  from,
  gt,
  int,
  len,
  lt,
  neq,
  or,
  raw,
  ret,
  slice,
  some,
  staticcall,
  to,
  uint,
  value,
  withinAllowance,
  withinRatio,
  type Operand,
  type Rule,
} from "./rule.ts";
import {
  array,
  buffer,
  capture,
  tuple,
  word,
  type Capture,
  type Shape,
} from "./shape.ts";

// The 16-bit boundaries require multi-megabyte ABI inputs and enough gas
// to decode them into memory. Only this test file needs the larger limits.
const connection = await network.create([
  "--no-request-size-limit",
  "--gas-limit",
  "3000000000",
]);
const integrity = await connection.viem.deployContract("TestIntegrity");
after(() => connection.close());

// Integrity runs before serialization. Send the external Condition struct,
// including deliberately out-of-bounds indices for unbound captures.
function packCondition(condition: Condition) {
  const indexes = new Map<Capture, number>();
  const shapes = flatten(condition.shape).map(({ node, parent }, index) => {
    if (node.as) indexes.set(node.as, index);
    return {
      parent,
      encoding: node.encoding,
      leadingBytes: node.leadingBytes ?? 0,
    };
  });
  const rule = flatten(condition.rule).map(({ node, parent }) => ({
    parent,
    operator: node.operator,
    operands: (node.operands ?? []).map((op) => ({
      source: op.source,
      interpretation: op.interpretation,
      index:
        "capture" in op
          ? (indexes.get(op.capture) ?? shapes.length)
          : "index" in op
            ? op.index
            : 0,
      literal: "literal" in op ? op.literal : ("0x" as Hex),
    })),
  }));
  return { shapes, rule };
}

const leaf = eq(from, to);
const bytes = (length: number): Hex => `0x${"00".repeat(length)}`;
const selector = "0x12345678";
const x = capture(),
  y = capture(),
  z = capture();
const opaque = buffer({ as: x });
const xs = array({ as: x }, word());
const ys = array({ as: y }, word());
const arrays = buffer(tuple(xs, ys));
const first = capture(),
  last = capture(),
  element = capture();
const manyArrays = buffer(
  tuple(
    array({ as: first }, word()),
    ...Array.from({ length: 255 }, () => array(word())),
    array({ as: last }, word({ as: element })),
  ),
);

const { revertWithCustomError } = connection.viem.assertions;

describe("Integrity", () => {
  describe("§1 Validation outcome", () => {
    const valid = {
      shape: buffer(),
      rule: staticcall(to, "0x", eq(ret(), value)),
    };
    it("shape errors take precedence even with an invalid rule", async () => {
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      for (const rule of [and(), leaf]) {
        const invalid: Condition = { shape: word(), rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedShape",
          ),
        ]);
      }
    });

    it("valid shapes isolate rule errors without transaction or external state", async () => {
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = { shape: buffer(), rule: and() };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });

    it("empty tables are not an unrestricted condition", async () => {
      const flat = packCondition(valid);
      await integrity.read.enforce([flat]);
      flat.shapes = [];
      flat.rule = [];
      await revertWithCustomError(
        integrity.read.enforce([flat]),
        integrity,
        "IllFormedShape",
      );
    });
  });

  describe("S-01 Shape count", () => {
    it("one root is sufficient but an empty table is invalid", async () => {
      const flat = packCondition({ shape: buffer(), rule: leaf });
      await integrity.read.enforce([flat]);
      flat.shapes = [];
      await revertWithCustomError(
        integrity.read.enforce([flat]),
        integrity,
        "IllFormedShape",
      );
    });
    const wide = (count: number): Shape => ({
      ...buffer(),
      children: Array(count - 1).fill(buffer()),
    });

    it("accepts 257 Arrays and up to 65,535 total shapes, rejecting 65,536", async () => {
      for (const shape of [manyArrays, wide(65535)]) {
        const valid: Condition = { shape, rule: leaf };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      const invalid: Condition = { shape: wide(65536), rule: leaf };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedShape",
        ),
      ]);
    });
  });

  const branching = {
    shape: buffer(tuple(word(), tuple(word()), tuple(word(), word()))),
    rule: and(leaf, or(leaf), and(leaf, leaf)),
  };
  for (const table of ["shapes", "rule"] as const) {
    const prefix = table === "shapes" ? "S" : "R";
    const failure = table === "shapes" ? "IllFormedShape" : "IllFormedRule";
    it(`${prefix}-02 root parent must be zero`, async () => {
      const flat = packCondition(branching);
      await integrity.read.enforce([flat]);
      flat[table][0].parent = 1;
      await revertWithCustomError(
        integrity.read.enforce([flat]),
        integrity,
        failure,
      );
    });
    for (const [label, parent] of [
      ["self-references", 1],
      ["forward references", 2],
      ["out-of-bounds parents", 65535],
    ] as const) {
      it(`${prefix}-03 rejects ${label}`, async () => {
        const flat = packCondition(branching);
        await integrity.read.enforce([flat]);
        flat[table][1].parent = parent;
        await revertWithCustomError(
          integrity.read.enforce([flat]),
          integrity,
          failure,
        );
      });
    }
    it(`${prefix}-04 allows ties and gaps but rejects decreasing parents`, async () => {
      const flat = packCondition(branching);
      await integrity.read.enforce([flat]);
      // Move the last child back without emptying either container.
      const nodes = flat[table];
      nodes.at(-1)!.parent = nodes.at(-3)!.parent;
      await revertWithCustomError(
        integrity.read.enforce([flat]),
        integrity,
        failure,
      );
    });
  }

  it("S-04 rejects decreasing parents even if every shape has valid children", async () => {
    const flat = packCondition({
      shape: buffer(buffer(word()), buffer(word())),
      rule: leaf,
    });
    await integrity.read.enforce([flat]);
    flat.shapes[3].parent = 2;
    flat.shapes[4].parent = 1;
    await revertWithCustomError(
      integrity.read.enforce([flat]),
      integrity,
      "IllFormedShape",
    );
  });

  describe("S-05 Root encoding", () => {
    it("only opaque, normal or variant Buffer roots", async () => {
      for (const shape of [
        buffer(),
        buffer(word()),
        buffer(buffer(), buffer()),
      ]) {
        const valid: Condition = { shape, rule: leaf };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const shape of [word(), tuple(word()), array(word())]) {
        const invalid: Condition = { shape, rule: leaf };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedShape",
          ),
        ]);
      }
    });
  });

  describe("S-06 Children (T-ENC)", () => {
    it("Word is a leaf", async () => {
      const valid: Condition = { shape: buffer(word()), rule: leaf };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = {
        shape: buffer({ ...word(), children: [word()] }),
        rule: leaf,
      };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedShape",
        ),
      ]);
    });

    it("a Buffer is opaque or has one Word or Tuple payload", async () => {
      for (const shape of [buffer(), buffer(word()), buffer(tuple(word()))]) {
        const valid: Condition = { shape, rule: leaf };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const shape of [buffer(buffer()), buffer(array(word()))]) {
        const invalid: Condition = { shape, rule: leaf };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedShape",
          ),
        ]);
      }
    });

    it("variant branches must all be Buffers, including nested variants", async () => {
      for (const shape of [
        buffer(buffer(), buffer()),
        buffer(buffer(), buffer(word()), buffer(buffer(), buffer())),
      ]) {
        const valid: Condition = { shape, rule: leaf };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const branch of [word(), tuple(word()), array(word())]) {
        for (const shape of [
          buffer(branch, buffer()),
          buffer(buffer(), branch),
        ]) {
          const invalid: Condition = { shape, rule: leaf };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedShape/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedShape",
            ),
          ]);
        }
      }
    });

    const fields = [word(), buffer(), tuple(word()), array(word())];
    it("Tuple requires one or more fields of any encoding", async () => {
      for (const shape of [
        buffer(tuple(word())),
        buffer(tuple({}, ...fields)),
      ]) {
        const valid: Condition = { shape, rule: leaf };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      const invalid: Condition = { shape: buffer(tuple({})), rule: leaf };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedShape",
        ),
      ]);
    });

    it("Array requires exactly one element of any encoding", async () => {
      for (const field of fields) {
        const valid: Condition = {
          shape: buffer(tuple(array(field))),
          rule: leaf,
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      for (const shape of [
        buffer(tuple(array({}))),
        buffer(tuple({ ...array(word()), children: [word(), word()] })),
      ]) {
        const invalid: Condition = { shape, rule: leaf };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedShape",
          ),
        ]);
      }
    });
  });

  describe("S-07 leadingBytes (T-ENC)", () => {
    it("only normal Buffers may have nonzero leadingBytes, including 65,535", async () => {
      for (const shape of [
        buffer(
          { leadingBytes: 65535 },
          tuple(word(), array(word()), buffer({ leadingBytes: 65535 }, word())),
        ),
        buffer(buffer(), buffer(word())),
      ]) {
        const valid: Condition = { shape, rule: leaf };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const shape of [
        buffer({ leadingBytes: 1 }),
        buffer({ leadingBytes: 1 }, buffer(), buffer()),
      ]) {
        const invalid: Condition = { shape, rule: leaf };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedShape",
          ),
        ]);
      }

      for (const field of [word(), tuple(word()), array(word())]) {
        const invalid: Condition = {
          shape: buffer(tuple({ ...field, leadingBytes: 1 })),
          rule: leaf,
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedShape/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedShape",
          ),
        ]);
      }
    });
  });

  describe("R-01 Rule count", () => {
    it("one rule is sufficient but an empty table is invalid", async () => {
      const flat = packCondition({ shape: buffer(), rule: leaf });
      await integrity.read.enforce([flat]);
      flat.rule = [];
      await revertWithCustomError(
        integrity.read.enforce([flat]),
        integrity,
        "IllFormedRule",
      );
    });
    // 1 + 32,767 unary containers + 32,767 binary leaves = 65,535
    // rules and 65,534 operands, keeping R-05 independent.
    const tree = and(...Array.from({ length: 32767 }, () => or(leaf)));
    it("accepts 65,535 rules and rejects 65,536", async () => {
      const shape = buffer();
      const valid: Condition = { shape, rule: tree };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = { shape, rule: and(tree) };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });
  });

  function encodedCall(count: number, child = leaf) {
    return staticcall(to, selector, Array(count - 2).fill(value), child);
  }

  describe("R-05 Total operand count", () => {
    function chain(innerCount: number) {
      let rule = encodedCall(innerCount);
      for (let i = 0; i < 256; i++) rule = encodedCall(255, rule);
      return rule;
    }
    // 256 * 255 + 253 + 2 = 65,535.
    it("accepts 65,535 operands across rules and rejects 65,536", async () => {
      const shape = buffer();
      const valid: Condition = { shape, rule: chain(253) };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = { shape, rule: chain(254) };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });
  });

  describe("R-06 Per-rule operand count", () => {
    it("accepts 255 operands and rejects 256", async () => {
      const shape = buffer();
      const valid: Condition = { shape, rule: encodedCall(255) };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = { shape, rule: encodedCall(256) };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });
  });

  const {
    Equal,
    NotEqual,
    GreaterThan,
    LessThan,
    Bitmask,
    Slice,
    Call,
    WithinAllowance,
    WithinRatio,
  } = Operator;
  const comparisons = [Equal, NotEqual, GreaterThan, LessThan];
  describe("R-07 Operator signatures (T-OP)", () => {
    for (const [operator, counts] of [
      [Equal, [2]],
      [NotEqual, [2]],
      [GreaterThan, [2]],
      [LessThan, [2]],
      [Bitmask, [3]],
      [WithinAllowance, [2, 4, 6]],
      [WithinRatio, [4, 6, 8, 10]],
    ] as const) {
      const operands = Array<Operand>(counts.at(-1)! + 1).fill(uint(1));
      if (operator === Bitmask) operands.fill(raw(1));
      if (operator === WithinAllowance) operands[5] = raw("0x");
      if (operator === WithinRatio) operands[7] = operands[9] = raw("0x");

      it(`${Operator[operator]} requires ${counts.join(" or ")} operands`, async () => {
        for (const count of counts) {
          const valid: Condition = {
            shape: buffer(),
            rule: {
              operator,
              operands: operands.slice(0, count),
            },
          };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }
        for (let count = 0; count <= operands.length; count++) {
          if (counts.some((n) => n === count)) continue;
          const invalid: Condition = {
            shape: buffer(),
            rule: { operator, operands: operands.slice(0, count) },
          };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });

      it(`${Operator[operator]} rejects children with a valid operand count`, async () => {
        const shape = buffer();
        const rule = { operator, operands: operands.slice(0, counts[0]) };
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);

        const invalid: Condition = {
          shape,
          rule: { ...rule, children: [leaf] },
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      });
    }

    for (const op of [Operator.And, Operator.Or]) {
      it(`${Operator[op]} requires at least one child`, async () => {
        const shape = buffer();
        for (const rule of [
          { operator: op, operands: [], children: [leaf] },
          {
            operator: op,
            operands: [],
            children: [leaf, leaf],
          },
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        const invalid: Condition = {
          shape,
          rule: { operator: op, operands: [] },
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      });

      it(`${Operator[op]} rejects operands even with a child`, async () => {
        const shape = buffer();
        const rule = { operator: op, children: [leaf] };
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);

        const invalid: Condition = {
          shape,
          rule: { ...rule, operands: [value] },
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      });
    }
    const ids = Array.from({ length: 255 }, () => capture());
    for (const iterate of [some, every]) {
      it(`${iterate.name} requires 1 to 255 arrays`, async () => {
        const shape = buffer(
          tuple({}, ...ids.map((as) => array({ as }, word()))),
        );
        for (const rule of [iterate(ids[0], leaf), iterate(ids, leaf)]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        const invalid: Condition = { shape, rule: iterate([], leaf) };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      });
    }
    it("Slice accepts only two or three operands", async () => {
      const shape = opaque;
      for (const rule of [slice(x, 0, leaf), slice(x, 0, 1, leaf)]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const operands of [[], [raw(x)], [raw(x), int(0), int(1), int(2)]]) {
        const invalid: Condition = {
          shape,
          rule: { operator: Slice, operands, children: [leaf] },
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("Call is raw at two operands and encoded at three through 255", async () => {
      const shape = buffer();
      for (const rule of [
        staticcall(to, "0x", leaf),
        encodedCall(3),
        encodedCall(255),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        { operator: Call, operands: [], children: [leaf] },
        { operator: Call, operands: [to], children: [leaf] },
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
    for (const [form, rule] of [
      ["Some", some(x, leaf)],
      ["Every", every(x, leaf)],
      ["Slice", slice(x, 0, leaf)],
      ["raw Call", staticcall(to, "0x", leaf)],
      ["encoded Call", encodedCall(3)],
    ] as const) {
      it(`${form} requires exactly one child`, async () => {
        const shape = arrays;
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);

        for (const children of [[], [leaf, leaf]]) {
          const invalid: Condition = { shape, rule: { ...rule, children } };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
  });

  describe("O-01 Literal payload length", () => {
    it("allows 65,535 bytes but rejects 65,536 at offset zero", async () => {
      const shape = opaque;
      const valid: Condition = { shape, rule: eq(bytes(65535), x) };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = { shape, rule: eq(bytes(65536), x) };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });
  });

  describe("O-02 Literal pool offsets", () => {
    it("bounds the final prefix at 65,535 even if its payload extends beyond the limit", async () => {
      const shape = opaque;
      const valid: Condition = {
        shape,
        rule: and(eq(bytes(65533), x), eq("0xab", x)),
      };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = {
        shape,
        rule: and(eq(bytes(65534), x), eq("0xab", x)),
      };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });

    it("counts two bytes even for empty literals and skips non-literals across rules", async () => {
      const shape = opaque;
      const valid: Condition = {
        shape,
        rule: and(leaf, eq(x, "0x"), eq(bytes(65531), x), eq(x, "0x")),
      };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = {
        shape,
        rule: and(leaf, eq(x, "0x"), eq(bytes(65532), x), eq(x, "0x")),
      };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });
  });

  describe("O-03 Unused operand fields (T-SRC)", () => {
    for (const [name, operand] of [
      ["Literal", raw(1)],
      ["From", from],
      ["To", to],
      ["Value", value],
    ] as const) {
      it(`${name} must have index zero`, async () => {
        const flat = packCondition({
          shape: buffer(),
          rule: eq(operand, to),
        });
        await integrity.read.enforce([flat]);
        flat.rule[0].operands[0].index = 1;
        await revertWithCustomError(
          integrity.read.enforce([flat]),
          integrity,
          "IllFormedRule",
        );
      });
    }
    for (const [name, operand] of [
      ["Calldata", raw(x)],
      ["Length", raw(len(x))],
      ["ReturnData", ret(65535)],
      ["From", from],
      ["To", to],
      ["Value", value],
    ] as const) {
      it(`${name} must have an empty literal field`, async () => {
        const flat = packCondition({
          shape: buffer(tuple(opaque)),
          rule: staticcall(to, "0x", eq(operand, to)),
        });
        await integrity.read.enforce([flat]);
        flat.rule[1].operands[0].literal = "0x01";
        await revertWithCustomError(
          integrity.read.enforce([flat]),
          integrity,
          "IllFormedRule",
        );
      });
    }
  });

  describe("O-04 Sources and interpretations (T-SRC and T-OP)", () => {
    // The enclosing Call makes ReturnData available in every tested slot.
    const sources = [raw(x), raw(len(x)), ret(1), raw(1), from, to, value];
    for (const operator of comparisons) {
      it(`${Operator[operator]} checks both operands for every source`, async () => {
        for (const operand of sources) {
          for (const read of [uint, int]) {
            const rule = {
              operator,
              operands: [read(operand), read(operand)],
            };
            const valid: Condition = {
              shape: opaque,
              rule: staticcall(to, "0x", rule),
            };
            checkIntegrity(valid);
            await integrity.read.enforce([packCondition(valid)]);
          }
          if (operator === Equal || operator === NotEqual) {
            const valid: Condition = {
              shape: opaque,
              rule: staticcall(to, "0x", {
                operator,
                operands: [operand, operand],
              }),
            };
            checkIntegrity(valid);
            await integrity.read.enforce([packCondition(valid)]);
          }
        }
        const operands =
          operator === Equal || operator === NotEqual
            ? [from, uint(to)]
            : [from, to];
        const invalid: Condition = {
          shape: opaque,
          rule: { operator, operands },
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      });
    }
    for (const [index, role] of ["value", "mask", "expected"].entries()) {
      it(`Bitmask ${role} accepts only Raw from any source`, async () => {
        for (const source of sources) {
          const operands = [value, from, to].with(index, source);
          const valid: Condition = {
            shape: opaque,
            rule: staticcall(to, "0x", { operator: Bitmask, operands }),
          };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }
        for (const numeric of [uint(1), int(1)]) {
          const operands = [value, from, to].with(index, numeric);
          const invalid: Condition = {
            shape: opaque,
            rule: { operator: Bitmask, operands },
          };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
    for (const operator of [Operator.Some, Operator.Every]) {
      for (const index of [0, 1]) {
        it(`${Operator[operator]} slot ${index} requires Raw Calldata`, async () => {
          const operands = [raw(x), raw(y)];
          const valid: Condition = {
            shape: arrays,
            rule: { operator, operands, children: [leaf] },
          };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);

          for (const op of [
            raw(len(x)),
            ret(),
            raw(1),
            from,
            to,
            value,
            uint(operands[index]),
            int(operands[index]),
          ]) {
            const rule = {
              operator,
              operands: operands.with(index, op),
              children: [leaf],
            };
            const invalid: Condition = {
              shape: arrays,
              rule: staticcall(to, "0x", rule),
            };
            await Promise.all([
              assert.rejects(
                async () => checkIntegrity(invalid),
                /IllFormedRule/,
              ),
              revertWithCustomError(
                integrity.read.enforce([packCondition(invalid)]),
                integrity,
                "IllFormedRule",
              ),
            ]);
          }
        });
      }
    }
    it("Slice target requires Raw Calldata", async () => {
      const valid: Condition = { shape: opaque, rule: slice(x, 0, leaf) };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      for (const target of [
        raw(len(x)),
        ret(),
        raw(1),
        from,
        to,
        value,
        uint(x),
        int(x),
      ]) {
        const rule = {
          operator: Slice,
          operands: [target, int(0)],
          children: [leaf],
        };
        const invalid: Condition = {
          shape: opaque,
          rule: staticcall(to, "0x", rule),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("raw Call data accepts only Raw from any source", async () => {
      for (const data of sources) {
        const valid: Condition = {
          shape: opaque,
          rule: staticcall(to, "0x", staticcall(to, data, leaf)),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const data of [uint(1), int(1)]) {
        const invalid: Condition = {
          shape: opaque,
          rule: { operator: Call, operands: [to, data], children: [leaf] },
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("encoded Call selector requires Raw Calldata or Literal", async () => {
      for (const rule of [
        staticcall(to, x, [value], leaf),
        staticcall(to, selector, [value], leaf),
      ]) {
        const valid: Condition = { shape: opaque, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const sel of [
        raw(len(x)),
        ret(),
        from,
        to,
        value,
        uint(x),
        int(x),
        uint(selector),
        int(selector),
      ]) {
        const rule = {
          operator: Call,
          operands: [to, sel, value],
          children: [leaf],
        };
        const invalid: Condition = {
          shape: opaque,
          rule: staticcall(to, "0x", rule),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
    // Keep every slot except the one under test fixed and well-formed.
    for (const [name, rule, slots] of [
      ["Slice", slice(x, 1, 1, leaf), [1, 2]],
      ["raw Call", staticcall(to, "0x", leaf), [0]],
      [
        "encoded Call",
        staticcall(to, selector, [value, value, value], leaf),
        [0, 2, 3, 4],
      ],
      [
        "WithinAllowance",
        withinAllowance(1, 1, {
          inputDecimals: 1,
          balanceDecimals: 1,
          adapter: 1,
        }),
        [0, 1, 2, 3, 4],
      ],
      [
        "WithinRatio",
        withinRatio(1, 1, {
          minBps: 1,
          maxBps: 1,
          refDecimals: 1,
          relDecimals: 1,
          refAdapter: 1,
          relAdapter: 1,
        }),
        [0, 1, 2, 3, 4, 5, 6, 8],
      ],
    ] as const) {
      for (const index of slots) {
        it(`${name} slot ${index} admits every source as Raw, Uint or Int`, async () => {
          for (const source of sources) {
            for (const op of [source, uint(source), int(source)]) {
              const operands = rule.operands!.with(index, op);
              const valid: Condition = {
                shape: opaque,
                rule: staticcall(to, "0x", { ...rule, operands }),
              };
              checkIntegrity(valid);
              await integrity.read.enforce([packCondition(valid)]);
            }
          }
          const operands = rule.operands!.with(index, uint("0x"));
          const invalid: Condition = {
            shape: opaque,
            rule: { ...rule, operands },
          };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        });
      }
    }
    for (const [name, rule, index] of [
      ["WithinAllowance params", withinAllowance(1, 1, { adapter: 1 }), 5],
      [
        "WithinRatio refParams",
        withinRatio(1, 1, { maxBps: 1, refAdapter: 1 }),
        7,
      ],
      [
        "WithinRatio relParams",
        withinRatio(1, 1, { maxBps: 1, relAdapter: 1 }),
        9,
      ],
    ] as const) {
      it(`${name} accepts only Raw from any source`, async () => {
        for (const source of sources) {
          const operands = rule.operands!.with(index, source);
          const valid: Condition = {
            shape: opaque,
            rule: staticcall(to, "0x", { ...rule, operands }),
          };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }
        for (const op of [uint(1), int(1)]) {
          const invalid: Condition = {
            shape: opaque,
            rule: { ...rule, operands: rule.operands!.with(index, op) },
          };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
  });

  describe("O-05 Literal lengths by interpretation and reader", () => {
    for (const size of [0, 65]) {
      const data = bytes(size);
      it(`bytes readers accept ${size} Raw bytes`, async () => {
        const shape = opaque;
        for (const rule of [
          eq(data, x),
          neq(data, x),
          staticcall(to, data, leaf),
          staticcall(to, selector, [data], leaf),
          withinAllowance(0, 1, { params: data }),
          withinRatio(1, 1, { maxBps: 1, refParams: data, relParams: data }),
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [eq(int(data), int(1)), eq(uint(data), uint(1))]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
    for (const interpret of [uint, int]) {
      it(`${interpret.name} literals require 1 to 32 bytes`, async () => {
        for (let n = 1; n <= 32; n++) {
          const valid: Condition = {
            shape: buffer(),
            rule: eq(interpret(bytes(n)), interpret(0)),
          };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [
          eq(interpret("0x"), interpret(0)),
          eq(interpret(bytes(33)), interpret(0)),
        ]) {
          const invalid: Condition = { shape: buffer(), rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }

    for (const [reader, make] of [
      [
        "word",
        (o: Operand) => ({
          operator: WithinAllowance,
          operands: [o, uint(1)],
        }),
      ],
      [
        "uint amount",
        (o: Operand) => ({
          operator: WithinAllowance,
          operands: [raw(0), o],
        }),
      ],
      [
        "uint ratio",
        (o: Operand) => ({
          operator: WithinRatio,
          operands: [uint(1), uint(1), o, uint(1)],
        }),
      ],
      [
        "uint decimals",
        (o: Operand) => ({
          operator: WithinAllowance,
          operands: [raw(0), uint(1), o, uint(0)],
        }),
      ],
      [
        "int bound",
        (o: Operand) => ({
          operator: Slice,
          operands: [raw(x), o],
          children: [leaf],
        }),
      ],
      [
        "address target",
        (o: Operand) => ({
          operator: Call,
          operands: [o, raw("0x")],
          children: [leaf],
        }),
      ],
      [
        "address adapter",
        (o: Operand) => ({
          operator: WithinAllowance,
          operands: [raw(0), uint(1), uint(0), uint(0), o, raw("0x")],
        }),
      ],
    ] as const) {
      for (const length of [0, 1, 20, 31, 33]) {
        it(`${reader} accepts 32 Raw bytes and rejects ${length}`, async () => {
          const shape = opaque;
          const valid: Condition = { shape, rule: make(raw(bytes(32))) };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);

          const invalid: Condition = { shape, rule: make(raw(bytes(length))) };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        });
      }

      for (const interpret of [uint, int]) {
        for (const length of [0, 33]) {
          it(`${reader} accepts 1–32 ${interpret.name} bytes and rejects ${length}`, async () => {
            for (const size of [1, 32]) {
              const valid: Condition = {
                shape: opaque,
                rule: make(interpret(bytes(size))),
              };
              checkIntegrity(valid);
              await integrity.read.enforce([packCondition(valid)]);
            }

            const invalid: Condition = {
              shape: opaque,
              rule: make(interpret(bytes(length))),
            };
            await Promise.all([
              assert.rejects(
                async () => checkIntegrity(invalid),
                /IllFormedRule/,
              ),
              revertWithCustomError(
                integrity.read.enforce([packCondition(invalid)]),
                integrity,
                "IllFormedRule",
              ),
            ]);
          });
        }
      }
    }
    it("encoded Call selector requires exactly four bytes", async () => {
      const shape = buffer();
      const valid: Condition = {
        shape,
        rule: staticcall(to, raw(selector), [value], leaf),
      };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      for (const candidate of [0, 3, 5, 32].map((n) =>
        staticcall(to, raw(bytes(n)), [value], leaf),
      )) {
        const invalid: Condition = { shape, rule: candidate };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("O-06 and C-14 Literal conversion and reference amount", () => {
    for (const [operator, operands, fields] of [
      [
        WithinAllowance,
        [raw(0), uint(1), uint(0), uint(0)],
        [
          [2, "inputDecimals"],
          [3, "balanceDecimals"],
        ],
      ],
      [
        WithinRatio,
        [uint(1), uint(1), uint(0), uint(1), uint(0), uint(0)],
        [
          [0, "referenceAmount"],
          [1, "relativeAmount"],
          [2, "minRatio"],
          [3, "maxRatio"],
          [4, "refDecimals"],
          [5, "relDecimals"],
        ],
      ],
    ] as const) {
      for (const [index, field] of fields) {
        it(`${Operator[operator]} rejects a negative Int for ${field}`, async () => {
          const valid: Condition = {
            shape: buffer(),
            rule: { operator, operands: operands.with(index, int(1)) },
          };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);

          const invalid: Condition = {
            shape: buffer(),
            rule: { operator, operands: operands.with(index, int(-1)) },
          };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        });
      }
    }

    it("unsigned readers decode big-endian and reject negative Int at the literal width", async () => {
      const shape = buffer();
      for (const rule of [
        {
          operator: WithinAllowance,
          operands: [raw(0), uint("0x80")],
        },
        {
          operator: WithinAllowance,
          operands: [raw(0), int("0x0080")],
        },
        {
          operator: WithinAllowance,
          operands: [raw(0), int("0x7fff")],
        },
        {
          operator: WithinAllowance,
          operands: [raw(0), raw(maxUint256)],
        },
        {
          operator: WithinAllowance,
          operands: [raw(0), uint(maxUint256)],
        },
        {
          operator: WithinAllowance,
          operands: [raw(0), uint(0)],
        },
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const candidate of [
        int("0x80"),
        int("0x8000"),
        int("0xff"),
        int(minInt256),
      ].map((o) => ({ operator: WithinAllowance, operands: [raw(0), o] }))) {
        const invalid: Condition = { shape, rule: candidate };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("word readers preserve negative Int and high-bit Raw or Uint values", async () => {
      const shape = buffer();
      for (const rule of [
        {
          operator: WithinAllowance,
          operands: [int(-1), uint(1)],
        },
        {
          operator: WithinAllowance,
          operands: [raw(1n << 255n), uint(1)],
        },
        {
          operator: WithinAllowance,
          operands: [uint(maxUint256), uint(1)],
        },
        gt(int(-1), int(-2)),
        lt(int(-2), int(-1)),
        eq(int(-1), int(-1)),
        neq(uint(maxUint256), uint(0)),
        staticcall(to, selector, [int(-1), uint(maxUint256)], leaf),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        { operator: WithinAllowance, operands: [raw(0), int(-1)] },
        { operator: WithinAllowance, operands: [raw("0xff"), uint(0)] },
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("int readers accept both signed extremes but reject unsigned values above int256", async () => {
      const shape = opaque;
      for (const rule of [
        {
          operator: Slice,
          operands: [raw(x), int(minInt256)],
          children: [leaf],
        },
        {
          operator: Slice,
          operands: [raw(x), int(maxInt256)],
          children: [leaf],
        },
        {
          operator: Slice,
          operands: [raw(x), uint(maxInt256)],
          children: [leaf],
        },
        {
          operator: Slice,
          operands: [raw(x), raw(maxInt256)],
          children: [leaf],
        },
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        {
          operator: Slice,
          operands: [raw(x), uint(1n << 255n)],
          children: [leaf],
        },
        {
          operator: Slice,
          operands: [raw(x), raw(1n << 255n)],
          children: [leaf],
        },
        {
          operator: Slice,
          operands: [raw(x), int(0), uint(maxUint256)],
          children: [leaf],
        },
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
    const addressLimit = 1n << 160n;
    for (const [name, make] of [
      [
        "raw Call target",
        (o: Operand) => ({
          operator: Call,
          operands: [o, raw("0x")],
          children: [leaf],
        }),
      ],
      [
        "encoded Call target",
        (o: Operand) => ({
          operator: Call,
          operands: [o, raw(selector), value],
          children: [leaf],
        }),
      ],
      [
        "allowance adapter",
        (o: Operand) => ({
          operator: WithinAllowance,
          operands: [raw(0), uint(1), uint(0), uint(0), o, raw("0x")],
        }),
      ],
      [
        "reference adapter",
        (o: Operand) => ({
          operator: WithinRatio,
          operands: [
            uint(1),
            uint(1),
            uint(0),
            uint(1),
            uint(0),
            uint(0),
            o,
            raw("0x"),
          ],
        }),
      ],
      [
        "relative adapter",
        (o: Operand) => ({
          operator: WithinRatio,
          operands: [
            uint(1),
            uint(1),
            uint(0),
            uint(1),
            uint(0),
            uint(0),
            uint(0),
            raw("0x"),
            o,
            raw("0x"),
          ],
        }),
      ],
    ] as const) {
      it(`${name} must fit in 160 unsigned bits, including zero`, async () => {
        const shape = buffer();
        for (const candidate of [
          uint(0),
          raw(addressLimit - 1n),
          uint(addressLimit - 1n),
          int(`0x0080${"00".repeat(19)}`),
        ].map(make)) {
          const valid: Condition = { shape, rule: candidate };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }
        for (const candidate of [
          int(-1),
          int(`0x80${"00".repeat(19)}`),
          uint(addressLimit),
          raw(addressLimit),
        ].map(make)) {
          const invalid: Condition = { shape, rule: candidate };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
    const reference = (ref: Operand) => ({
      operator: WithinRatio,
      operands: [ref, uint(0), uint(0), uint(1)],
    });

    it("only literal referenceAmount must be positive, even with zero relativeAmount", async () => {
      const shape = buffer();
      for (const candidate of [uint(1), int("0x01"), raw(1), uint(value)].map(
        reference,
      )) {
        const valid: Condition = { shape, rule: candidate };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      for (const candidate of [
        raw(0),
        ...Array.from({ length: 32 }, (_, i) => [
          uint(bytes(i + 1)),
          int(bytes(i + 1)),
        ]).flat(),
      ].map(reference)) {
        const invalid: Condition = { shape, rule: candidate };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("C-01 Shape indices", () => {
    const shape = buffer({ as: x }, tuple(buffer({ as: y })));
    it("Calldata accepts root and last index but rejects unbound reads and locations", async () => {
      for (const rule of [eq(x, y), slice(y, 0, leaf)]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [eq(x, z), slice(z, 0, leaf), some(z, leaf)]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("Length accepts root and last index but rejects unbound reads", async () => {
      const valid: Condition = { shape, rule: eq(len(x), len(y)) };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const invalid: Condition = { shape, rule: eq(len(z), 1) };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });
    for (const [source, operand] of [
      ["Calldata", raw(y)],
      ["Length", raw(len(y))],
    ] as const) {
      it(`rejects ${source} indices beyond the end of the shape table`, async () => {
        const flat = packCondition({ shape, rule: eq(operand, to) });
        await integrity.read.enforce([flat]);
        flat.rule[0].operands[0].index = 65535;
        await revertWithCustomError(
          integrity.read.enforce([flat]),
          integrity,
          "IllFormedRule",
        );
      });
    }
  });

  const scalar = word({ as: x });
  const structured = tuple({ as: x }, word());

  describe("C-02 Location targets", () => {
    for (const iterate of [some, every]) {
      it(`${iterate.name} accepts only Array targets in every position`, async () => {
        const valid: Condition = { shape: arrays, rule: iterate([y, x], leaf) };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);

        for (const field of [scalar, opaque, structured]) {
          const shape = buffer(tuple(field, ys));
          for (const rule of [iterate([x, y], leaf), iterate([y, x], leaf)]) {
            const invalid: Condition = { shape, rule };
            await Promise.all([
              assert.rejects(
                async () => checkIntegrity(invalid),
                /IllFormedRule/,
              ),
              revertWithCustomError(
                integrity.read.enforce([packCondition(invalid)]),
                integrity,
                "IllFormedRule",
              ),
            ]);
          }
        }
      });
    }
    it("Slice targets Word, Buffer and Array but never Tuple", async () => {
      const rule = slice(x, 0, leaf);
      for (const shape of [buffer(scalar), opaque, arrays]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      const invalid: Condition = { shape: buffer(structured), rule };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });
  });
  describe("C-03 Shape restrictions by source and reader", () => {
    for (const wrap of [raw, uint, int]) {
      it(`${wrap.name} Length requires Buffer or Array`, async () => {
        const rule = eq(wrap(len(x)), wrap(0));
        for (const shape of [opaque, arrays]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const shape of [buffer(scalar), buffer(structured)]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }

    it("Length(Array) is allowed even on slots restricting Calldata to Word or Buffer", async () => {
      const shape = arrays;
      for (const rule of [
        gt(len(x), 0),
        slice(y, len(x), leaf),
        {
          operator: WithinAllowance,
          operands: [raw(0), raw(len(x))],
        },
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        gt(x, 0),
        slice(y, uint(x), leaf),
        { operator: WithinAllowance, operands: [raw(0), raw(x)] },
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
    for (const [name, s] of [
      ["Tuple", structured],
      ["Array", xs],
    ] as const) {
      it(`${name} is readable as bytes but not as a scalar or selector`, async () => {
        const shape = buffer(tuple(s, buffer({ as: y })));
        for (const rule of [
          eq(x, bytes(32)),
          staticcall(to, x, leaf),
          staticcall(to, selector, [x], leaf),
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [
          eq(int(x), int(0)),
          eq(uint(x), uint(0)),
          { operator: WithinAllowance, operands: [raw(x), uint(1)] },
          { operator: WithinAllowance, operands: [raw(0), raw(x)] },
          { operator: Slice, operands: [raw(y), raw(x)], children: [leaf] },
          { operator: Call, operands: [raw(x), raw("0x")], children: [leaf] },
          staticcall(to, raw(x), [value], leaf),
        ]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }

    it("numeric Calldata and wordOrBytes reads require Word or Buffer", async () => {
      const rule = and(eq(uint(x), uint(1)), eq(int(x), int(1)));
      for (const shape of [buffer(scalar), opaque]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const shape of [buffer(structured), arrays]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("a compatible Buffer or sliced Word can supply a selector", async () => {
      const rule = staticcall(to, x, [value], leaf);
      const valid: Condition = { shape: opaque, rule };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      const sliced: Condition = {
        shape: buffer(scalar),
        rule: slice(x, 0, 4, rule),
      };
      checkIntegrity(sliced);
      await integrity.read.enforce([packCondition(sliced)]);

      for (const shape of [buffer(structured), arrays]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("C-10 Comparison interpretations", () => {
    for (const op of comparisons) {
      const operands =
        op === Equal || op === NotEqual
          ? [raw(1), uint(1), int(1)]
          : [uint(1), int(1)];
      it(`${Operator[op]} requires matching interpretations in either order`, async () => {
        const shape = buffer();

        for (const a of operands) {
          const valid: Condition = {
            shape,
            rule: { operator: op, operands: [a, a] },
          };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const a of operands) {
          for (const b of operands) {
            if (a !== b) {
              const invalid: Condition = {
                shape,
                rule: { operator: op, operands: [a, b] },
              };
              await Promise.all([
                assert.rejects(
                  async () => checkIntegrity(invalid),
                  /IllFormedRule/,
                ),
                revertWithCustomError(
                  integrity.read.enforce([packCondition(invalid)]),
                  integrity,
                  "IllFormedRule",
                ),
              ]);
            }
          }
        }
      });
    }
  });

  describe("C-06 Array element scope", () => {
    const nested = buffer(
      tuple(array({ as: x }, array({ as: y }, buffer({ as: z })))),
    );
    const read = and(eq(z, bytes(32)), eq(len(z), 1));
    it("every Array ancestor must be iterated for Calldata and Length", async () => {
      const shape = nested;
      for (const rule of [
        eq(len(x), 1),
        eq(x, bytes(32)),
        some(x, eq(len(y), 1)),
        every(x, some(y, read)),
        some(x, every(y, read)),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        eq(y, bytes(32)),
        eq(len(y), 1),
        eq(len(z), 1),
        eq(z, bytes(32)),
        some(x, eq(z, bytes(32))),
        every(x, eq(len(z), 1)),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("location operands require an outer scope, including zipped targets", async () => {
      const shape = nested;
      for (const rule of [
        some(x, slice(y, 0, leaf)),
        every(x, some(y, leaf)),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        slice(y, 0, leaf),
        some(y, leaf),
        every(y, leaf),
        some([x, y], leaf),
        every([x, y], leaf),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
    const items = buffer(
      tuple(array({ as: x }, buffer({ as: y })), array({ as: z }, word())),
    );
    it("iteration reaches descendants through And, Or, Slice and Call but never siblings", async () => {
      const shape = items;
      for (const rule of [
        some(
          [z, x],
          and(leaf, or(staticcall(to, "0x", slice(y, 0, eq(len(y), 0))), leaf)),
        ),
        every([x, z], eq(y, bytes(32))),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        and(some(x, leaf), eq(y, bytes(32))),
        or(every(x, leaf), eq(len(y), 0)),
        slice(x, 0, eq(y, bytes(32))),
        slice(y, 0, leaf),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
    it("covers every field of a Tuple element, before and after a sibling iteration", async () => {
      const shape = buffer(
        tuple(array({ as: x }, tuple(word({ as: y }), buffer({ as: z })))),
      );
      const fields = and(eq(y, from), eq(len(z), 1));
      for (const rule of [some(x, fields), every(x, fields)]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        eq(y, from),
        eq(len(z), 1),
        and(some(x, leaf), eq(y, from)),
        and(eq(y, from), some(x, leaf)),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    const useElement = eq(element, from);
    it("the 257th Array has an independent element scope", async () => {
      const shape = manyArrays;
      for (const rule of [some(last, useElement), every(last, useElement)]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        useElement,
        some(first, useElement),
        every(first, useElement),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("C-08 Nested iteration", () => {
    for (const outer of [some, every]) {
      for (const inner of [some, every]) {
        it(`${outer.name} then ${inner.name} may share an Array only as siblings`, async () => {
          const shape = arrays;
          for (const rule of [
            outer(x, inner(y, leaf)),
            and(outer(x, leaf), inner(x, leaf)),
          ]) {
            const valid: Condition = { shape, rule };
            checkIntegrity(valid);
            await integrity.read.enforce([packCondition(valid)]);
          }

          for (const rule of [
            outer(x, inner(x, leaf)),
            outer(x, and(leaf, inner([y, x], leaf))),
            outer([x, y], staticcall(to, "0x", inner(y, leaf))),
          ]) {
            const invalid: Condition = { shape, rule };
            await Promise.all([
              assert.rejects(
                async () => checkIntegrity(invalid),
                /IllFormedRule/,
              ),
              revertWithCustomError(
                integrity.read.enforce([packCondition(invalid)]),
                integrity,
                "IllFormedRule",
              ),
            ]);
          }
        });
      }
    }
    it("detects re-iteration of the 257th Array without aliasing the first", async () => {
      const shape = manyArrays;
      const valid: Condition = { shape, rule: some(first, every(last, leaf)) };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      for (const rule of [
        some(last, every(last, leaf)),
        every(last, some(last, leaf)),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("C-09 Distinct iteration operands", () => {
    for (const iterate of [some, every]) {
      it(`${iterate.name} checks indices even for nonadjacent operands with identical element types`, async () => {
        const shape = arrays;
        const valid: Condition = { shape, rule: iterate([x, y], leaf) };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);

        for (const rule of [iterate([x, x], leaf), iterate([x, y, x], leaf)]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
  });

  describe("C-04 Sliced Array reads", () => {
    it("allows locations and Length but rejects byte reads anywhere below Slice", async () => {
      const shape = arrays;
      for (const rule of [
        slice(x, 0, some(x, leaf)),
        slice(x, 0, every(x, leaf)),
        slice(x, 0, slice(x, 0, leaf)),
        slice(x, 0, eq(len(x), 1)),
        slice(x, 0, eq(y, bytes(32))),
        and(slice(x, 0, leaf), eq(x, bytes(32))),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        slice(x, 0, eq(x, bytes(32))),
        slice(x, 0, slice(y, 0, staticcall(to, "0x", eq(x, bytes(32))))),
        slice(x, 0, staticcall(to, x, leaf)),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("only sliced Arrays lose byte access", async () => {
      const rule = slice(x, 0, eq(x, bytes(32)));
      for (const shape of [buffer(scalar), opaque]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      const invalid: Condition = { shape: arrays, rule };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });

    it("a nested Slice of the same Array ends without ending the outer one", async () => {
      const shape = arrays;
      const read = eq(x, bytes(32));
      const inner = slice(x, 0, leaf);
      const outer = slice(x, 0, inner);
      for (const rule of [and(outer, read), and(read, outer)]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        slice(x, 0, and(inner, read)),
        slice(x, 0, and(read, inner)),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("C-07 ReturnData scope", () => {
    const read = eq(ret(65535), value);
    it("requires a strict Call ancestor in the same subtree", async () => {
      const shape = buffer();
      for (const rule of [
        staticcall(to, "0x", read),
        staticcall(to, raw(selector), [value], and(leaf, or(leaf, read))),
        staticcall(to, "0x", staticcall(ret(), ret(1), leaf)),
        staticcall(to, "0x", staticcall(to, selector, [ret()], leaf)),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        read,
        and(staticcall(to, "0x", leaf), read),
        staticcall(ret(), "0x", leaf),
        staticcall(to, ret(), leaf),
        staticcall(to, selector, [ret()], leaf),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("a nested Call ends without ending the outer one", async () => {
      const shape = buffer();
      const inner = staticcall(to, "0x", leaf);
      const outer = staticcall(to, "0x", inner);
      for (const rule of [
        staticcall(to, "0x", and(inner, read)),
        staticcall(to, "0x", and(read, inner)),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [and(outer, read), and(read, outer)]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  const variant = buffer({ as: x }, buffer(), buffer(word()));

  describe("C-05 Calldata length compatibility", () => {
    for (const interpret of [uint, int]) {
      for (const [slot, rawRule, numericRule] of [
        ["Equal left", eq(x, bytes(36)), eq(interpret(x), interpret(1))],
        ["Equal right", eq(bytes(36), x), eq(interpret(1), interpret(x))],
        ["NotEqual left", neq(x, bytes(36)), neq(interpret(x), interpret(1))],
        ["NotEqual right", neq(bytes(36), x), neq(interpret(1), interpret(x))],
        [
          "encoded Call first argument",
          staticcall(to, selector, [x], leaf),
          staticcall(to, selector, [interpret(x)], leaf),
        ],
        [
          "encoded Call later argument",
          staticcall(to, selector, [value, x], leaf),
          staticcall(to, selector, [value, interpret(x)], leaf),
        ],
      ] as const) {
        it(`${slot} accepts a 36-byte Buffer as Raw but rejects it as ${interpret.name}`, async () => {
          const shape = buffer({ as: x, leadingBytes: 4 }, word());
          const rawBytes = { shape, rule: rawRule };
          checkIntegrity(rawBytes);
          await integrity.read.enforce([packCondition(rawBytes)]);

          const oneWord = {
            shape: buffer({ as: x }, word()),
            rule: numericRule,
          };
          checkIntegrity(oneWord);
          await integrity.read.enforce([packCondition(oneWord)]);

          const invalid = { shape, rule: numericRule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        });
      }

      for (const compare of [gt, lt]) {
        it(`${compare.name} rejects a 36-byte ${interpret.name} operand`, async () => {
          const rule = compare(interpret(x), interpret(1));
          const valid = { shape: buffer({ as: x }, word()), rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);

          const invalid = {
            shape: buffer({ as: x, leadingBytes: 4 }, word()),
            rule,
          };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        });
      }
    }

    const tooLong = [
      buffer({ as: x, leadingBytes: 1 }, word()),
      buffer({ as: x, leadingBytes: 4 }, word()),
      buffer({ as: x, leadingBytes: 0 }, tuple(word(), word())),
      buffer({ as: x, leadingBytes: 0 }, tuple(buffer())),
    ];
    for (const [reader, make] of [
      [
        "word",
        (o: Operand) => ({
          operator: WithinAllowance,
          operands: [o, uint(1)],
        }),
      ],
      [
        "uint",
        (o: Operand) => ({
          operator: WithinAllowance,
          operands: [raw(0), o],
        }),
      ],
      [
        "int",
        (o: Operand) => ({
          operator: Slice,
          operands: [raw(y), o],
          children: [leaf],
        }),
      ],
      [
        "address",
        (o: Operand) => ({
          operator: Call,
          operands: [o, raw("0x")],
          children: [leaf],
        }),
      ],
    ] as const) {
      for (const wrap of [raw, uint, int]) {
        it(`${reader} requires ${wrap === raw ? "32" : "1 to 32"} possible bytes for ${wrap.name}`, async () => {
          const rule = make(wrap(x));
          for (const field of [
            scalar,
            buffer({ as: x }, word()),
            buffer({ as: x }, tuple(word())),
            opaque,
            variant,
          ]) {
            const valid: Condition = {
              shape: buffer(tuple(field, buffer({ as: y }))),
              rule,
            };
            checkIntegrity(valid);
            await integrity.read.enforce([packCondition(valid)]);
          }
          for (const field of tooLong) {
            const invalid: Condition = {
              shape: buffer(tuple(field, buffer({ as: y }))),
              rule,
            };
            await Promise.all([
              assert.rejects(
                async () => checkIntegrity(invalid),
                /IllFormedRule/,
              ),
              revertWithCustomError(
                integrity.read.enforce([packCondition(invalid)]),
                integrity,
                "IllFormedRule",
              ),
            ]);
          }
        });
      }
    }

    const select = staticcall(to, raw(x), [value], leaf);
    it("a selector requires four possible bytes even with leadingBytes = 4", async () => {
      const shape = buffer({ as: x, leadingBytes: 4 }, word());
      for (const rule of [
        eq(x, bytes(36)),
        slice(x, 0, leaf),
        slice(x, 0, 4, select),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        select,
        { operator: WithinAllowance, operands: [raw(0), uint(x)] },
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
    for (const [name, s] of [
      ["Word", scalar],
      ["normal Buffer", buffer({ as: x, leadingBytes: 4 }, word())],
    ] as const) {
      const narrow = slice(x, 0, 4, leaf);
      it(`${name} can supply a selector only inside its Slice, never in a sibling branch`, async () => {
        const shape = buffer(tuple(s));
        for (const rule of [
          slice(x, 0, 4, select),
          slice(x, 0, 4, {
            operator: WithinAllowance,
            operands: [raw(0), uint(x)],
          }),
          slice(x, 0, 4, {
            operator: WithinAllowance,
            operands: [raw(0), raw(x)],
          }),
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [and(narrow, select), or(narrow, select), select]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
    it("Slice reads its own bounds before narrowing a 36-byte Buffer", async () => {
      const shape = buffer({ as: x, leadingBytes: 4 }, word());
      for (const rule of [
        slice(x, 0, 4, slice(x, x, leaf)),
        slice(x, 0, 4, slice(x, 0, x, leaf)),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [slice(x, x, leaf), slice(x, 0, x, leaf)]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("selector length needs only one possible match", async () => {
      for (const shape of [opaque, variant]) {
        const valid: Condition = { shape, rule: select };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const shape of tooLong) {
        const invalid: Condition = { shape, rule: select };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("C-12 Bitmask lengths and literal consistency", () => {
    it("all three lengths must agree and be positive", async () => {
      const shape = buffer();
      for (const rule of [
        bitmask("0x01", "0xff", "0x01"),
        bitmask("0x0000", "0xf00f", "0xf00f"),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        bitmask("0x", "0x", "0x"),
        bitmask("0x0102", "0xff", "0x01"),
        bitmask("0x01", "0xffff", "0x01"),
        bitmask("0x01", "0xff", "0x0001"),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
    for (const [name, source] of [
      ["Length", len(x)],
      ["ReturnData", ret()],
      ["From", from],
      ["To", to],
      ["Value", value],
    ] as const) {
      const read = (n: number) =>
        staticcall(to, "0x", bitmask(source, bytes(n), bytes(n)));
      it(`${name} contributes exactly 32 bytes`, async () => {
        const shape = opaque;
        const valid: Condition = { shape, rule: read(32) };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);

        for (const rule of [read(31), read(33)]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
    it("Word has exactly 32 bytes", async () => {
      const shape = buffer(tuple(scalar));
      const valid: Condition = {
        shape,
        rule: bitmask(x, bytes(32), bytes(32)),
      };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      for (const n of [1, 31, 33]) {
        const invalid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("sliced Word permits any positive length up to 32", async () => {
      const shape = buffer(tuple(scalar));
      for (const n of [1, 31, 32]) {
        const valid: Condition = {
          shape,
          rule: slice(x, 0, bitmask(x, bytes(n), bytes(n))),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      for (const n of [0, 33]) {
        const invalid: Condition = {
          shape,
          rule: slice(x, 0, bitmask(x, bytes(n), bytes(n))),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("static Tuple counts nested inline words", async () => {
      const shape = buffer(
        tuple(tuple({ as: x }, word(), tuple(word(), word()))),
      );
      const valid: Condition = {
        shape,
        rule: bitmask(x, bytes(96), bytes(96)),
      };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      for (const n of [64, 95, 97]) {
        const invalid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("Array permits only positive multiples of 32", async () => {
      const shape = buffer(tuple(xs));
      for (const n of [32, 64, 96]) {
        const valid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      for (const n of [0, 31, 33, 63]) {
        const invalid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("dynamic Tuple needs a tail word beyond its head", async () => {
      const shape = buffer(tuple(tuple({ as: x }, word(), buffer())));
      for (const n of [96, 128]) {
        const valid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      for (const n of [64, 95, 97]) {
        const invalid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("nested dynamic Tuple contributes only one head word", async () => {
      const shape = buffer(
        tuple(tuple({ as: x }, tuple(word(), word(), buffer()))),
      );
      for (const n of [64, 96]) {
        const valid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      for (const n of [32, 65]) {
        const invalid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("a Buffer field makes its Tuple dynamic even when its own length is fixed", async () => {
      const shape = buffer(tuple(tuple({ as: x }, buffer(word()))));
      for (const n of [96, 128]) {
        const valid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      for (const n of [32, 97]) {
        const invalid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("normal Buffer adds leading bytes to a static payload", async () => {
      const shape = buffer(
        tuple(buffer({ as: x, leadingBytes: 4 }, tuple(word(), word()))),
      );
      const valid: Condition = {
        shape,
        rule: bitmask(x, bytes(68), bytes(68)),
      };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      for (const n of [64, 67, 69, 100]) {
        const invalid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("dynamic normal Buffer adds leading bytes to the minimum and each word increment", async () => {
      const shape = buffer(
        tuple(buffer({ as: x, leadingBytes: 4 }, tuple(buffer()))),
      );
      for (const n of [68, 100, 132]) {
        const valid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      for (const n of [36, 64, 69]) {
        const invalid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("opaque Buffer permits any positive length", async () => {
      const shape = buffer(tuple(opaque));
      for (const n of [1, 31, 33, 100]) {
        const valid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      const invalid: Condition = {
        shape,
        rule: bitmask(x, bytes(0), bytes(0)),
      };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });

    it("variant Buffer permits any positive length", async () => {
      const shape = buffer(tuple(variant));
      for (const n of [1, 31, 33, 100]) {
        const valid: Condition = {
          shape,
          rule: bitmask(x, bytes(n), bytes(n)),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      const invalid: Condition = {
        shape,
        rule: bitmask(x, bytes(0), bytes(0)),
      };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });

    it("sliced Buffer permits arbitrary positive lengths", async () => {
      const shape = buffer(tuple(buffer({ as: x, leadingBytes: 4 }, word())));
      for (const n of [1, 31, 33, 100]) {
        const valid: Condition = {
          shape,
          rule: slice(x, 0, bitmask(x, bytes(n), bytes(n))),
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }
      const invalid: Condition = {
        shape,
        rule: slice(x, 0, bitmask(x, bytes(0), bytes(0))),
      };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });

    it("dynamic Buffers with 4 and 36 leading bytes share lengths 100, 132 and beyond", async () => {
      const shape = buffer(
        tuple(
          buffer({ as: x, leadingBytes: 4 }, tuple(buffer())),
          buffer({ as: y, leadingBytes: 36 }, tuple(buffer())),
          buffer({ as: z }),
        ),
      );
      for (const rule of [
        bitmask(x, y, z),
        bitmask(x, y, bytes(100)),
        bitmask(x, y, bytes(132)),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      const invalid: Condition = { shape, rule: bitmask(x, y, bytes(68)) };
      await Promise.all([
        assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
        revertWithCustomError(
          integrity.read.enforce([packCondition(invalid)]),
          integrity,
          "IllFormedRule",
        ),
      ]);
    });

    it("incompatible lengths modulo 32 fail even when the third operand allows any length", async () => {
      const payload = buffer({ as: x, leadingBytes: 4 }, tuple(buffer()));
      const anyLength = buffer({ as: z });
      const rule = bitmask(x, y, z);
      const valid: Condition = {
        shape: buffer(tuple(payload, buffer({ as: y }), anyLength)),
        rule,
      };
      checkIntegrity(valid);
      await integrity.read.enforce([packCondition(valid)]);

      for (const other of [
        ys,
        tuple({ as: y }, buffer()),
        buffer({ as: y, leadingBytes: 8 }, tuple(buffer())),
      ]) {
        const invalid: Condition = {
          shape: buffer(tuple(payload, other, anyLength)),
          rule,
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("literal expected bits must be a subset of the mask in every byte", async () => {
      const shape = opaque;
      for (const rule of [
        bitmask(x, "0xf00f", "0x8001"),
        bitmask(x, "0xf00f", "0xf00f"),
        bitmask("0x0000", x, "0xffff"),
        bitmask("0x0000", "0x0000", x),
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        bitmask(x, "0xf00f", "0x0100"),
        bitmask(x, "0xf00f", "0x8010"),
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("C-13 Slice bounds", () => {
    // The slice builder converts Raw bounds to Int. Keep the literal
    // interpretation explicit when checking the same limits across widths.
    for (const [name, limit, outside] of [
      ["Raw", raw(32), raw(33)],
      ["Uint", uint(32), uint(33)],
      ["one-byte Int", int("0xe0"), int("0xdf")], // -32 and -33
    ] as const) {
      for (const position of ["start", "end"]) {
        it(`checks the ${name} ${position} against a Word's 32-byte length`, async () => {
          const shape = buffer(scalar);
          const valid: Condition = {
            shape,
            rule: {
              operator: Slice,
              operands:
                position === "start"
                  ? [raw(x), limit]
                  : [raw(x), int(0), limit],
              children: [leaf],
            },
          };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);

          const invalid: Condition = {
            shape,
            rule: {
              operator: Slice,
              operands:
                position === "start"
                  ? [raw(x), outside]
                  : [raw(x), int(0), outside],
              children: [leaf],
            },
          };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        });
      }
    }

    for (const [name, lower, upper] of [
      ["Raw", raw(1), raw(2)],
      ["Uint", uint(1), uint(2)],
      ["one-byte Int", int("0xfe"), int("0xff")],
    ] as const) {
      it(`rejects reversed ${name} bounds even on a variable-length Buffer`, async () => {
        const valid: Condition = {
          shape: opaque,
          rule: {
            operator: Slice,
            operands: [raw(x), lower, upper],
            children: [leaf],
          },
        };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);

        const invalid: Condition = {
          shape: opaque,
          rule: {
            operator: Slice,
            operands: [raw(x), upper, lower],
            children: [leaf],
          },
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      });
    }

    for (const [name, s] of [
      ["opaque Buffer", opaque],
      ["variant Buffer", variant],
      ["Array", xs],
      [
        "dynamic normal Buffer",
        buffer({ as: x, leadingBytes: 4 }, tuple(buffer())),
      ],
    ] as const) {
      it(`${name} orders same-sign bounds but defers mixed signs and magnitude`, async () => {
        const shape = buffer(tuple(s));
        for (const rule of [
          slice(x, 0, 0, leaf),
          slice(x, 0, 1, leaf),
          slice(x, -2, -2, leaf),
          slice(x, -2, -1, leaf),
          slice(x, 100000, -1, leaf),
          slice(x, -1, 0, leaf),
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [slice(x, 1, 0, leaf), slice(x, -1, -2, leaf)]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
    for (const [name, s, L] of [
      ["Word", scalar, 32],
      ["normal Buffer", buffer({ as: x, leadingBytes: 4 }, word()), 36],
      [
        "multi-word Buffer beyond uint16",
        buffer({ as: x, leadingBytes: 65535 }, tuple(word(), word())),
        65599,
      ],
    ] as const) {
      it(`${name} checks literal starts within [-${L}, ${L}] with optional or dynamic end`, async () => {
        const shape = buffer(tuple(s));
        for (const rule of [
          slice(x, -L, leaf),
          slice(x, L, leaf),
          slice(x, -L, value, leaf),
          slice(x, L, L, leaf),
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [
          slice(x, -L - 1, leaf),
          slice(x, L + 1, leaf),
          slice(x, -L - 1, value, leaf),
          slice(x, L + 1, value, leaf),
        ]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });

      it(`${name} checks literal ends independently of the start`, async () => {
        const shape = buffer(tuple(s));
        for (const rule of [
          slice(x, value, -L, leaf),
          slice(x, value, L, leaf),
          slice(x, -L, -L, leaf),
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [
          slice(x, value, -L - 1, leaf),
          slice(x, value, L + 1, leaf),
          slice(x, 0, L + 1, leaf),
        ]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });

      it(`${name} normalizes negative offsets before comparing mixed signs`, async () => {
        const shape = buffer(tuple(s));
        for (const rule of [
          slice(x, 0, -L, leaf),
          slice(x, -L, 0, leaf),
          slice(x, -2, L - 1, leaf),
          slice(x, L - 1, -1, leaf),
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [
          slice(x, -1, 0, leaf),
          slice(x, 1, -L, leaf),
          slice(x, L, -1, leaf),
        ]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
      const outer = slice(x, 0, 4, leaf);
      const inner = slice(x, L + 1, leaf);
      it(`${name} loses its fixed length inside a Slice but retains it in siblings`, async () => {
        const shape = buffer(tuple(s));
        for (const rule of [
          slice(x, 0, 4, inner),
          slice(x, 0, 4, slice(x, -1, 0, leaf)),
        ]) {
          const valid: Condition = { shape, rule };
          checkIntegrity(valid);
          await integrity.read.enforce([packCondition(valid)]);
        }

        for (const rule of [and(outer, inner), or(outer, inner)]) {
          const invalid: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(invalid),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(invalid)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        }
      });
    }
  });

  describe("C-14 WithinRatio bounds", () => {
    it("orders positive literals by decoded value across interpretations", async () => {
      const shape = buffer();
      for (const rule of [
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(1), uint(1)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), int("0x7f"), raw(128)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(1), int(2)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), raw(1), uint(maxUint256)],
        },
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(2), uint(1)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), raw(128), int("0x7f")],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), int(2), uint(1)],
        },
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("compares high-bit bounds as unsigned", async () => {
      const shape = buffer();
      for (const rule of [
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(1), uint(1n << 255n)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), raw(maxUint256), uint(maxUint256)],
        },
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const rule of [
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(1n << 255n), uint(1)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), raw(maxUint256), uint(1)],
        },
      ]) {
        const invalid: Condition = { shape, rule };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });

    it("zero disables either side but not both, and non-literal bounds are not checked", async () => {
      const shape = buffer();
      for (const rule of [
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(1), uint(0)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(0), uint(1)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), value, uint(1)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(2), uint(value)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), uint(0), uint(value)],
        },
        {
          operator: WithinRatio,
          operands: [uint(1), uint(1), value, uint(0)],
        },
      ]) {
        const valid: Condition = { shape, rule };
        checkIntegrity(valid);
        await integrity.read.enforce([packCondition(valid)]);
      }

      for (const operands of [
        [uint(1), uint(1), uint(0), uint(0)],
        [uint(1), uint(1), raw(0), int("0x00")],
        [uint(1), uint(1), uint(2), uint(1)],
      ]) {
        const invalid: Condition = {
          shape,
          rule: { operator: WithinRatio, operands },
        };
        await Promise.all([
          assert.rejects(async () => checkIntegrity(invalid), /IllFormedRule/),
          revertWithCustomError(
            integrity.read.enforce([packCondition(invalid)]),
            integrity,
            "IllFormedRule",
          ),
        ]);
      }
    });
  });

  describe("C-15 Units decimal difference", () => {
    for (const [op, counts, base] of [
      [WithinAllowance, [4, 6], [raw(1), uint(1)]],
      [WithinRatio, [6, 8, 10], [uint(1), uint(1), uint(1), uint(1)]],
    ] as const) {
      for (const count of counts) {
        const decimals = (a: Operand, b: Operand) => {
          const operands = [...base, a, b];
          while (operands.length < count) operands.push(uint(0), raw("0x"));
          return { operator: op, operands };
        };
        it(`${Operator[op]} with ${count} operands bounds the absolute decimal difference at 77 without wrapping`, async () => {
          const shape = buffer();
          for (const rule of [
            { operator: op, operands: [...base] },
            decimals(uint(0), uint(77)),
            decimals(raw(77), int(0)),
            decimals(uint(maxUint256), uint(maxUint256 - 77n)),
            decimals(uint(0), uint(0)),
            decimals(value, uint(100)),
            decimals(uint(100), value),
          ]) {
            const valid: Condition = { shape, rule };
            checkIntegrity(valid);
            await integrity.read.enforce([packCondition(valid)]);
          }

          for (const rule of [
            decimals(uint(78), uint(0)),
            decimals(int(0), raw(78)),
            decimals(uint(maxUint256), uint(0)),
            decimals(uint(0), uint(maxUint256)),
          ]) {
            const invalid: Condition = { shape, rule };
            await Promise.all([
              assert.rejects(
                async () => checkIntegrity(invalid),
                /IllFormedRule/,
              ),
              revertWithCustomError(
                integrity.read.enforce([packCondition(invalid)]),
                integrity,
                "IllFormedRule",
              ),
            ]);
          }
        });
      }
    }
  });

  describe("C-11 Raw equality lengths", () => {
    const literal = (length: number) => raw(bytes(length));
    const pair = (first: Shape, ...rest: Shape[]) =>
      buffer(tuple(first, ...rest));
    const wordX = pair(word({ as: x }));
    const bufferX = pair(buffer({ as: x }));
    const arrayX = pair(array({ as: x }, word()));
    // 4 + 32 bytes, and 4 + 64 + 32 * n bytes
    const fixedX = pair(buffer({ as: x, leadingBytes: 4 }, word()));
    const dynamicX = pair(
      buffer({ as: x, leadingBytes: 4 }, tuple(array(word()))),
    );

    for (const [name, make] of [
      ["Equal", eq],
      ["NotEqual", neq],
    ] as const) {
      const valid: [string, Shape, Rule][] = [
        ["equal literal lengths", buffer(), make(literal(20), literal(20))],
        ["two empty literals", buffer(), make(literal(0), literal(0))],
        ["a Word and 32 bytes", wordX, make(raw(x), literal(32))],
        ["a Word and From", wordX, make(raw(x), from)],
        ["an opaque Buffer and no bytes", bufferX, make(raw(x), literal(0))],
        ["an opaque Buffer and 20 bytes", bufferX, make(raw(x), literal(20))],
        ["a fixed Buffer and its length", fixedX, make(raw(x), literal(36))],
        ["a dynamic Buffer's minimum", dynamicX, make(raw(x), literal(68))],
        [
          "a dynamic Buffer's next length",
          dynamicX,
          make(raw(x), literal(100)),
        ],
        ["an Array and whole words", arrayX, make(raw(x), literal(96))],
        [
          "a sliced Word and 20 bytes",
          wordX,
          slice(x, 12, make(raw(x), literal(20))),
        ],
        ["Uint literals of any width", buffer(), make(uint("0x01"), uint(1))],
        ["a Uint Word and 20 bytes", wordX, make(uint(x), uint(bytes(20)))],
        ["an Int Word and one byte", wordX, make(int(x), int("0x01"))],
      ];
      for (const [what, shape, rule] of valid) {
        it(`${name} accepts ${what}`, async () => {
          const condition: Condition = { shape, rule };
          checkIntegrity(condition);
          await integrity.read.enforce([packCondition(condition)]);
        });
      }

      const invalid: [string, Shape, Rule][] = [
        [
          "literals of 20 and 32 bytes",
          buffer(),
          make(literal(20), literal(32)),
        ],
        [
          "an empty and a 1-byte literal",
          buffer(),
          make(literal(0), literal(1)),
        ],
        ["a Word and a 20-byte address", wordX, make(raw(x), literal(20))],
        ["a 20-byte address and a Word", wordX, make(literal(20), raw(x))],
        ["To and a 20-byte address", buffer(), make(to, literal(20))],
        [
          "a fixed Buffer and another length",
          fixedX,
          make(raw(x), literal(32)),
        ],
        [
          "a dynamic Buffer below its minimum",
          dynamicX,
          make(raw(x), literal(36)),
        ],
        ["a dynamic Buffer between words", dynamicX, make(raw(x), literal(96))],
        ["an Array and a partial word", arrayX, make(raw(x), literal(33))],
        [
          "a sliced Word and 33 bytes",
          wordX,
          slice(x, 0, make(raw(x), literal(33))),
        ],
        [
          "an Array and a dynamic Buffer offset by 4",
          pair(
            array({ as: x }, word()),
            buffer({ as: y, leadingBytes: 4 }, tuple(array(word()))),
          ),
          make(raw(x), raw(y)),
        ],
      ];
      for (const [what, shape, rule] of invalid) {
        it(`${name} rejects ${what}`, async () => {
          const condition: Condition = { shape, rule };
          await Promise.all([
            assert.rejects(
              async () => checkIntegrity(condition),
              /IllFormedRule/,
            ),
            revertWithCustomError(
              integrity.read.enforce([packCondition(condition)]),
              integrity,
              "IllFormedRule",
            ),
          ]);
        });
      }
    }
  });

  // Only the nested input can express these: the ABI encoder rejects the values
  // that do not fit the external struct, and captures become indices.
  describe("Nested TypeScript input", () => {
    const shape = opaque;

    it("a capture is bound to a single shape", () => {
      checkIntegrity({ shape: arrays, rule: leaf });
      for (const shape of [
        buffer(tuple(word({ as: x }), word({ as: x }))),
        buffer({ as: x }, word({ as: x })),
      ]) {
        assert.throws(
          () => checkIntegrity({ shape, rule: leaf }),
          /IllFormedShape/,
        );
      }
    });

    it("leadingBytes is a uint16", () => {
      for (const leadingBytes of [0, 65535]) {
        checkIntegrity({ shape: buffer({ leadingBytes }, word()), rule: leaf });
      }
      for (const leadingBytes of [-1, 0.5, 65536, NaN]) {
        assert.throws(
          () =>
            checkIntegrity({
              shape: buffer({ leadingBytes }, word()),
              rule: leaf,
            }),
          /IllFormedShape/,
        );
      }
    });

    it("a ReturnData index is a uint16", () => {
      const read = (index: number) => ({
        shape,
        rule: staticcall(to, "0x", eq(ret(index), value)),
      });
      for (const index of [0, 65535]) checkIntegrity(read(index));
      for (const index of [-1, 0.5, 65536, NaN]) {
        assert.throws(() => checkIntegrity(read(index)), /IllFormedRule/);
      }
    });

    it("a literal is whole bytes of hex", () => {
      for (const literal of ["0x", "0xaB01"] as const) {
        checkIntegrity({ shape, rule: eq(x, literal) });
      }
      for (const literal of ["", "ab", "0x1", "0xzz", "0x01 "] as Hex[]) {
        assert.throws(
          () => checkIntegrity({ shape, rule: eq(x, literal) }),
          /IllFormedRule/,
        );
      }
    });

    it("unused fields may be present only when empty", () => {
      const extended = (fields: object, operand: Operand = from) => ({
        shape,
        rule: eq({ ...operand, ...fields } as Operand, to),
      });
      checkIntegrity(extended({ index: 0, literal: "0x" }));
      for (const condition of [
        extended({ index: 1 }),
        extended({ index: 1 }, raw(1)),
        extended({ literal: "0x01" }),
        extended({ literal: "0x01" }, raw(len(x))),
      ]) {
        assert.throws(() => checkIntegrity(condition), /IllFormedRule/);
      }
    });

    it("rejects unknown enum values", () => {
      const unknown = [-1, 0.5, 99];
      for (const encoding of unknown) {
        assert.throws(
          () =>
            checkIntegrity({
              shape: buffer(tuple({ encoding } as Shape)),
              rule: leaf,
            }),
          /IllFormedShape/,
        );
      }
      for (const n of unknown) {
        const source = { source: n, interpretation: 0 } as unknown as Operand;
        const interpretation = { ...from, interpretation: n } as Operand;
        for (const rule of [
          { operator: n as Operator, operands: [from, to] },
          { operator: Equal, operands: [source, to] },
          { operator: Equal, operands: [interpretation, interpretation] },
        ]) {
          assert.throws(() => checkIntegrity({ shape, rule }), /IllFormedRule/);
        }
      }
    });
  });
});
