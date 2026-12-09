import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import type { Address, Hex } from "viem";

import { network } from "../network.ts";
import { flattenCondition, setup, w32 } from "./helpers.ts";
import {
  Interpretation,
  Operator,
  Source,
  and,
  bitmask,
  eq,
  every,
  from,
  gt,
  int,
  len,
  lt,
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
} from "./rule.ts";
import {
  Encoding,
  array,
  buffer,
  calldata,
  capture,
  tuple,
  word,
} from "./shape.ts";

const connection = await network.create();
const { viem } = connection;
const { evaluator } = await setup(connection);

/*
 * Most conditions below are written with capture IDs, as sugar: a shape is
 * tagged with an ID and `opCapture(id)` reads it. `Evaluator.pack` takes
 * plain shape indexes (`Indexed`), so `resolve` turns each ID into the index
 * of the shape tagged with it. An ID no shape carries becomes an index past
 * the last shape.
 */

/** The input of `Evaluator.pack`. */
type Indexed = {
  shapes: { parent: number; encoding: Encoding; leadingBytes: number }[];
  rule: {
    parent: number;
    operator: Operator;
    operands: {
      source: Source;
      index: number;
      literal: Hex;
      i: Interpretation;
    }[];
  }[];
};

type FlatShapeNode = {
  parent: number;
  encoding: Encoding;
  leadingBytes: number;
  captureId: number;
};

type FlatOperand = {
  source: Source;
  captureId: number;
  literal: Hex;
  i: Interpretation;
};

type FlatRuleNode = {
  parent: number;
  operator: Operator;
  operands: FlatOperand[];
};

type FlatCondition = {
  shape: FlatShapeNode[];
  rule: FlatRuleNode[];
};

const ADAPTER: Address = "0x0000000000000000000000000000000000001234";
const SELECTOR: Hex = "0x12345678";
const KEY: Hex = w32(0x11n);

const shapeNode = (
  parent: number,
  encoding: Encoding,
  captureId = 0,
  leadingBytes = 0,
): FlatShapeNode => ({ parent, encoding, leadingBytes, captureId });

const ruleNode = (
  parent: number,
  operator: Operator,
  operands: FlatOperand[] = [],
): FlatRuleNode => ({ parent, operator, operands });

const opCapture = (
  captureId: number,
  i: Interpretation = Interpretation.Raw,
): FlatOperand => ({ source: Source.Calldata, captureId, literal: "0x", i });

const opLiteral = (
  literal: Hex,
  i: Interpretation = Interpretation.Raw,
): FlatOperand => ({ source: Source.Literal, captureId: 0, literal, i });

const opLength = (
  captureId: number,
  i: Interpretation = Interpretation.Uint,
): FlatOperand => ({ source: Source.Length, captureId, literal: "0x", i });

const opReturn = (
  index: number,
  i: Interpretation = Interpretation.Raw,
): FlatOperand => ({
  source: Source.ReturnData,
  captureId: index,
  literal: "0x",
  i,
});

const opLocal = (
  index: number,
  i: Interpretation = Interpretation.Uint,
): FlatOperand => ({
  source: Source.Local,
  captureId: index,
  literal: "0x",
  i,
});

const opSource = (
  source: Source.From | Source.To | Source.Value,
  i: Interpretation = Interpretation.Raw,
): FlatOperand => ({ source, captureId: 0, literal: "0x", i });

function resolve(flat: FlatCondition | Indexed): Indexed {
  if ("shapes" in flat) return flat;

  const indexOf = (id: number) => {
    const index = flat.shape.findIndex(
      (node) => id !== 0 && node.captureId === id,
    );
    return index === -1 ? flat.shape.length : index;
  };
  return {
    shapes: flat.shape.map(({ parent, encoding, leadingBytes }) => ({
      parent,
      encoding,
      leadingBytes,
    })),
    rule: flat.rule.map(({ parent, operator, operands }) => ({
      parent,
      operator,
      operands: operands.map(({ source, captureId, literal, i }) => ({
        source,
        index:
          source === Source.Calldata || source === Source.Length
            ? indexOf(captureId)
            : captureId,
        literal,
        i,
      })),
    })),
  };
}

// Without the sugar: shapes and operands by plain index
const rawShape = (parent: number, encoding: Encoding, leadingBytes = 0) => ({
  parent,
  encoding,
  leadingBytes,
});
const at = (index: number, i: Interpretation = Interpretation.Raw) => ({
  source: Source.Calldata,
  index,
  literal: "0x" as Hex,
  i,
});
const lit = (literal: Hex, index = 0) => ({
  source: Source.Literal,
  index,
  literal,
  i: Interpretation.Raw,
});

const opaqueRoot: FlatShapeNode[] = [shapeNode(0, Encoding.Buffer, 1)];
const validEqualRule: FlatRuleNode[] = [
  ruleNode(0, Operator.Equal, [opCapture(1), opLiteral("0x01")]),
];

// Shared shape with all four encodings captured at top level:
// 1: Word, 2: Buffer, 3: Tuple, 4: Array (with element Word 5)
const allKindsShape: FlatShapeNode[] = [
  shapeNode(0, Encoding.Buffer, 0, 4),
  shapeNode(0, Encoding.Tuple, 3),
  shapeNode(1, Encoding.Word, 1),
  shapeNode(1, Encoding.Buffer, 2),
  shapeNode(1, Encoding.Array, 4),
  shapeNode(4, Encoding.Word, 5),
];

async function expectPackOk(flat: FlatCondition | Indexed) {
  const packed = await evaluator.read.pack([resolve(flat)]);
  assert.ok(packed.length > 2);
}

async function expectShapeError(flat: FlatCondition | Indexed) {
  await viem.assertions.revertWithCustomError(
    evaluator.read.pack([resolve(flat)]),
    evaluator,
    "IllFormedShape",
  );
}

async function expectRuleError(flat: FlatCondition | Indexed) {
  await viem.assertions.revertWithCustomError(
    evaluator.read.pack([resolve(flat)]),
    evaluator,
    "IllFormedRule",
  );
}

describe("Integrity", () => {
  after(async () => {
    await connection.close();
  });

  describe("§1. Layout", () => {
    it("rejects empty shape or empty rule", async () => {
      await expectShapeError({ shape: [], rule: validEqualRule });
      await expectRuleError({ shape: opaqueRoot, rule: [] });
    });

    it("enforces BFS order in shape", async () => {
      // Self-parent (parent == i)
      await expectShapeError({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(1, Encoding.Tuple),
          shapeNode(1, Encoding.Word, 1),
        ],
        rule: validEqualRule,
      });

      // Forward parent (parent > i)
      await expectShapeError({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(2, Encoding.Tuple),
          shapeNode(0, Encoding.Tuple),
          shapeNode(2, Encoding.Word, 1),
        ],
        rule: validEqualRule,
      });

      // Non-monotonic parent (parent < prevParent)
      await expectShapeError({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(0, Encoding.Tuple),
          shapeNode(1, Encoding.Tuple),
          shapeNode(2, Encoding.Word, 1),
          shapeNode(1, Encoding.Word, 2),
        ],
        rule: validEqualRule,
      });
    });

    it("enforces BFS order in rule", async () => {
      // Self-parent (parent == i)
      await expectRuleError({
        shape: opaqueRoot,
        rule: [
          ruleNode(0, Operator.And),
          ruleNode(1, Operator.Equal, [opCapture(1), opLiteral("0x01")]),
        ],
      });

      // Forward parent (parent > i)
      await expectRuleError({
        shape: opaqueRoot,
        rule: [
          ruleNode(0, Operator.And),
          ruleNode(2, Operator.Equal, [opCapture(1), opLiteral("0x01")]),
          ruleNode(0, Operator.Or),
        ],
      });

      // Non-monotonic parent (parent < prevParent)
      await expectRuleError({
        shape: opaqueRoot,
        rule: [
          ruleNode(0, Operator.And),
          ruleNode(0, Operator.Or),
          ruleNode(1, Operator.Equal, [opCapture(1), opLiteral("0x01")]),
          ruleNode(0, Operator.Equal, [opCapture(1), opLiteral("0x02")]),
        ],
      });
    });

    it("enforces per-node operand limit (<= 255) and literal length limit (<= 65535)", async () => {
      const okOps = Array.from({ length: 255 }, () => opCapture(4));
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Some, okOps),
          ruleNode(0, Operator.Equal, [opCapture(5), opLiteral(w32(1))]),
        ],
      });

      const tooManyOps = Array.from({ length: 256 }, () => opCapture(4));
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Some, tooManyOps),
          ruleNode(0, Operator.Equal, [opCapture(5), opLiteral(w32(1))]),
        ],
      });

      await expectPackOk({
        shape: opaqueRoot,
        rule: [
          ruleNode(0, Operator.Equal, [
            opCapture(1),
            opLiteral(`0x${"aa".repeat(65535)}` as Hex),
          ]),
        ],
      });

      await expectRuleError({
        shape: opaqueRoot,
        rule: [
          ruleNode(0, Operator.Equal, [
            opCapture(1),
            opLiteral(`0x${"aa".repeat(65536)}` as Hex),
          ]),
        ],
      });
    });
  });

  describe("§2. Shape", () => {
    it("requires node 0 to be a Buffer", async () => {
      await expectShapeError({
        shape: [shapeNode(0, Encoding.Word, 1)],
        rule: validEqualRule,
      });
      await expectShapeError({
        shape: [shapeNode(0, Encoding.Tuple), shapeNode(0, Encoding.Word, 1)],
        rule: validEqualRule,
      });
      await expectShapeError({
        shape: [shapeNode(0, Encoding.Array), shapeNode(0, Encoding.Word, 1)],
        rule: validEqualRule,
      });
    });

    it("enforces children rules for Word, Tuple, and Array", async () => {
      // Word with child
      await expectShapeError({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(0, Encoding.Tuple),
          shapeNode(1, Encoding.Word, 1),
          shapeNode(2, Encoding.Word),
        ],
        rule: validEqualRule,
      });

      // Empty Tuple
      await expectShapeError({
        shape: [shapeNode(0, Encoding.Buffer), shapeNode(0, Encoding.Tuple, 1)],
        rule: validEqualRule,
      });

      // Array with 0 children
      await expectShapeError({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(0, Encoding.Tuple),
          shapeNode(1, Encoding.Array, 1),
        ],
        rule: validEqualRule,
      });

      // Array with 2 children
      await expectShapeError({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(0, Encoding.Tuple),
          shapeNode(1, Encoding.Array, 1),
          shapeNode(2, Encoding.Word),
          shapeNode(2, Encoding.Word),
        ],
        rule: validEqualRule,
      });
    });

    it("enforces Buffer forms (opaque, normal, variant)", async () => {
      // Opaque root Buffer
      await expectPackOk({ shape: opaqueRoot, rule: validEqualRule });

      // Normal Buffer with Word child -> ok
      await expectPackOk({
        shape: [
          shapeNode(0, Encoding.Buffer, 0, 4),
          shapeNode(0, Encoding.Word, 1),
        ],
        rule: validEqualRule,
      });

      // Normal Buffer with disallowed child (Array or Buffer)
      for (const bad of [Encoding.Array, Encoding.Buffer]) {
        const extra =
          bad === Encoding.Array ? [shapeNode(1, Encoding.Word)] : [];
        await expectShapeError({
          shape: [
            shapeNode(0, Encoding.Buffer, 1),
            shapeNode(0, bad),
            ...extra,
          ],
          rule: validEqualRule,
        });
      }

      // Variant Buffer with opaque + normal (Tuple and Word) Buffer branches -> ok
      await expectPackOk({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(0, Encoding.Buffer, 1),
          shapeNode(0, Encoding.Buffer, 2, 4),
          shapeNode(0, Encoding.Buffer, 4),
          shapeNode(2, Encoding.Tuple),
          shapeNode(3, Encoding.Word, 5),
          shapeNode(4, Encoding.Word, 3),
        ],
        rule: validEqualRule,
      });

      // Variant Buffer with a non-Buffer child
      await expectShapeError({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(0, Encoding.Buffer, 1),
          shapeNode(0, Encoding.Word),
        ],
        rule: validEqualRule,
      });

      // Variant Buffer with a direct variant child (2+ children on branch)
      await expectShapeError({
        shape: [
          shapeNode(0, Encoding.Buffer),
          shapeNode(0, Encoding.Buffer, 1),
          shapeNode(0, Encoding.Buffer),
          shapeNode(2, Encoding.Buffer),
          shapeNode(2, Encoding.Buffer),
        ],
        rule: validEqualRule,
      });

      // Indirect nested variant (variant -> normal -> Tuple -> variant) -> ok
      const b = capture();
      await expectPackOk(
        flattenCondition({
          shape: buffer(
            buffer(),
            buffer(
              { leadingBytes: 4 },
              tuple(buffer(buffer({ as: b }), buffer())),
            ),
          ),
          rule: eq(b, "0x01"),
        }),
      );
    });

    it("allows at most 256 Arrays, each one told apart from the others", async () => {
      // Buffer -> Tuple -> `count` Arrays, each with one Word element. The
      // rule iterates the last Array and reads its element.
      const arrays = (count: number): Indexed => ({
        shapes: [
          rawShape(0, Encoding.Buffer, 4),
          rawShape(0, Encoding.Tuple),
          ...Array.from({ length: count }, () => rawShape(1, Encoding.Array)),
          ...Array.from({ length: count }, (_, i) =>
            rawShape(2 + i, Encoding.Word),
          ),
        ],
        rule: [
          { parent: 0, operator: Operator.Some, operands: [at(1 + count)] },
          {
            parent: 0,
            operator: Operator.Equal,
            operands: [at(1 + 2 * count), lit(w32(1))],
          },
        ],
      });

      await expectPackOk(arrays(256));
      await expectShapeError(arrays(257));

      // Iterating the first Array does not bring the last one's element in scope
      const wrongArray = arrays(256);
      wrongArray.rule[0].operands = [at(2)];
      await expectRuleError(wrongArray);
    });
  });

  describe("§3 & §4. Operators", () => {
    it("And / Or: 0 operands, 1+ children", async () => {
      for (const op of [Operator.And, Operator.Or]) {
        // 0 children
        await expectRuleError({
          shape: opaqueRoot,
          rule: [ruleNode(0, op)],
        });

        // Non-zero operands
        await expectRuleError({
          shape: opaqueRoot,
          rule: [
            ruleNode(0, op, [opLiteral("0x01")]),
            ruleNode(0, Operator.Equal, [opCapture(1), opLiteral("0x01")]),
          ],
        });

        // 1 child, 0 operands -> ok
        await expectPackOk({
          shape: opaqueRoot,
          rule: [
            ruleNode(0, op),
            ruleNode(0, Operator.Equal, [opCapture(1), opLiteral("0x01")]),
          ],
        });
      }
    });

    it("Some / Every: 1+ Raw Array Calldata operands, 1 child", async () => {
      const leaf = ruleNode(0, Operator.Equal, [
        opCapture(5),
        opLiteral(w32(1)),
      ]);

      for (const op of [Operator.Some, Operator.Every]) {
        // 0 operands
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, op, []), leaf],
        });

        // 0 children
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, op, [opCapture(4)])],
        });

        // 2 children
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, op, [opCapture(4)]), leaf, leaf],
        });

        // Non-Capture operand
        for (const badOp of [
          opLiteral(w32(0)),
          opSource(Source.From),
          opSource(Source.To),
          opSource(Source.Value),
        ]) {
          await expectRuleError({
            shape: allKindsShape,
            rule: [ruleNode(0, op, [badOp]), leaf],
          });
        }

        // ReturnData operand (even inside Call)
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.Call, [
              opLiteral(ADAPTER, Interpretation.Uint),
              opLiteral(SELECTOR),
            ]),
            ruleNode(0, op, [opReturn(0)]),
            ruleNode(1, Operator.Equal, [opCapture(1), opLiteral(w32(1))]),
          ],
        });

        // Non-Raw interpretation
        for (const interp of [Interpretation.Uint, Interpretation.Int]) {
          await expectRuleError({
            shape: allKindsShape,
            rule: [ruleNode(0, op, [opCapture(4, interp)]), leaf],
          });
        }

        // Non-Array capture (Word, Buffer, Tuple)
        for (const id of [1, 2, 3]) {
          await expectRuleError({
            shape: allKindsShape,
            rule: [ruleNode(0, op, [opCapture(id)]), leaf],
          });
        }

        // Valid
        await expectPackOk({
          shape: allKindsShape,
          rule: [ruleNode(0, op, [opCapture(4)]), leaf],
        });
      }
    });

    it("Slice: 2 or 3 operands, 1 child, Calldata Raw Word/Buffer/Array target, Uint or Int word bounds", async () => {
      const child = ruleNode(0, Operator.Equal, [
        opCapture(1),
        opLiteral("0x01"),
      ]);

      // Wrong operand counts (1, 4)
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Slice, [opCapture(2)]), child],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(2),
            opLiteral(w32(0), Interpretation.Int),
            opLiteral(w32(1), Interpretation.Int),
            opLiteral(w32(2), Interpretation.Int),
          ]),
          child,
        ],
      });

      // Wrong child counts (0, 2)
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(2),
            opLiteral(w32(0), Interpretation.Int),
          ]),
        ],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(2),
            opLiteral(w32(0), Interpretation.Int),
          ]),
          child,
          child,
        ],
      });

      // Tuple target rejected
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(3),
            opLiteral(w32(0), Interpretation.Int),
          ]),
          child,
        ],
      });

      // Non-Capture target rejected
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opLiteral(w32(1)),
            opLiteral(w32(0), Interpretation.Int),
          ]),
          child,
        ],
      });

      // Non-Raw target rejected
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(2, Interpretation.Uint),
            opLiteral(w32(0), Interpretation.Int),
          ]),
          child,
        ],
      });

      // Tuple or Array capture as start or end bound rejected
      for (const badBound of [
        opCapture(3, Interpretation.Int),
        opCapture(4, Interpretation.Int),
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Slice, [opCapture(2), badBound]), child],
        });
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.Slice, [
              opCapture(2),
              opLiteral(w32(0), Interpretation.Int),
              badBound,
            ]),
            child,
          ],
        });
      }

      // Raw start or end bound rejected
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(1),
            opLiteral(w32(0), Interpretation.Raw),
          ]),
          child,
        ],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(1),
            opLiteral(w32(0), Interpretation.Int),
            opCapture(2, Interpretation.Raw),
          ]),
          child,
        ],
      });

      // Valid targets (Word, Buffer, Array) and both bound Interpretations
      for (const interp of [Interpretation.Uint, Interpretation.Int]) {
        await expectPackOk({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.Slice, [
              opCapture(1),
              opLiteral(w32(0), interp),
              opCapture(2, interp),
            ]),
            child,
          ],
        });
      }
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(4),
            opLiteral(w32(0), Interpretation.Int),
          ]),
          ruleNode(0, Operator.Some, [opCapture(4)]),
          ruleNode(1, Operator.Equal, [opCapture(5), opLiteral(w32(1))]),
        ],
      });
    });

    it("Equal / GreaterThan / LessThan: arity, matching Interpretation, operand kinds", async () => {
      for (const op of [
        Operator.Equal,
        Operator.GreaterThan,
        Operator.LessThan,
      ]) {
        // Wrong operand counts (1, 3)
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, op, [opCapture(1, Interpretation.Uint)])],
        });
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, op, [
              opCapture(1, Interpretation.Uint),
              opLiteral(w32(1), Interpretation.Uint),
              opLiteral(w32(2), Interpretation.Uint),
            ]),
          ],
        });

        // Leaf with child
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, op, [
              opCapture(1, Interpretation.Uint),
              opLiteral(w32(1), Interpretation.Uint),
            ]),
            ruleNode(0, Operator.Equal, [opCapture(1), opLiteral(w32(1))]),
          ],
        });

        // Mismatched Interpretation
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, op, [
              opCapture(1, Interpretation.Uint),
              opLiteral(w32(1), Interpretation.Int),
            ]),
          ],
        });
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, op, [
              opCapture(1, Interpretation.Raw),
              opLiteral(w32(1), Interpretation.Uint),
            ]),
          ],
        });

        // Tuple / Array rejected under Uint and Int (both left and right)
        for (const interp of [Interpretation.Uint, Interpretation.Int]) {
          for (const badId of [3, 4]) {
            await expectRuleError({
              shape: allKindsShape,
              rule: [
                ruleNode(0, op, [
                  opCapture(badId, interp),
                  opLiteral(w32(1), interp),
                ]),
              ],
            });
            await expectRuleError({
              shape: allKindsShape,
              rule: [
                ruleNode(0, op, [
                  opLiteral(w32(1), interp),
                  opCapture(badId, interp),
                ]),
              ],
            });
          }
        }
      }

      // Raw disallowed on GreaterThan and LessThan
      for (const op of [Operator.GreaterThan, Operator.LessThan]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, op, [opCapture(1), opLiteral(w32(1))])],
        });
      }

      // Equal with Raw allows Tuple and un-sliced Array
      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Equal, [opCapture(3), opCapture(4)])],
      });
    });

    it("Bitmask: 3 byte operands, 0 children", async () => {
      const m = opLiteral(w32(0xff));
      const e = opLiteral(w32(0x01));

      // Wrong operand counts (2, 4) and non-zero child
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Bitmask, [opCapture(1), m])],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Bitmask, [opCapture(1), m, e, e])],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Bitmask, [opCapture(1), m, e]),
          ruleNode(0, Operator.Equal, [opCapture(1), m]),
        ],
      });

      // Non-Raw operand in any slot
      for (const pos of [0, 1, 2]) {
        const ops = [opCapture(1), m, e];
        ops[pos] = { ...ops[pos], i: Interpretation.Uint };
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Bitmask, ops)],
        });
      }

      // Valid (including Tuple and un-sliced Array as byte operands)
      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Bitmask, [opCapture(3), opCapture(4), e])],
      });
    });

    it("WithinRatio: 4 Uint word operands, 0 children, bounds", async () => {
      const u = (id: number) => opCapture(id, Interpretation.Uint);
      const uLit = (n: bigint) => opLiteral(w32(n), Interpretation.Uint);
      const base = [u(1), u(2), uLit(9500n), uLit(10500n)];

      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.WithinRatio, base)],
      });

      // Invalid counts: 3, 5, 6
      for (const bad of [
        base.slice(0, 3),
        [...base, uLit(18n)],
        [...base, uLit(18n), uLit(6n)],
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.WithinRatio, bad)],
        });
      }

      // Leaf with child
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.WithinRatio, base),
          ruleNode(0, Operator.Equal, [opCapture(1), opLiteral(w32(1))]),
        ],
      });

      // Every operand is a Uint word operand (reject Raw, Int, Tuple, Array)
      for (const idx of [0, 1, 2, 3]) {
        for (const badOp of [
          opCapture(1, Interpretation.Raw),
          opCapture(1, Interpretation.Int),
          opCapture(3, Interpretation.Uint),
          opCapture(4, Interpretation.Uint),
        ]) {
          const ops = [...base];
          ops[idx] = badOp;
          await expectRuleError({
            shape: allKindsShape,
            rule: [ruleNode(0, Operator.WithinRatio, ops)],
          });
        }
      }

      // Both literal bounds zero -> rejected
      for (const [minLit, maxLit] of [
        [w32(0), w32(0)],
        ["0x00" as Hex, "0x0000" as Hex],
        ["0x" as Hex, "0x00" as Hex],
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.WithinRatio, [
              u(1),
              u(2),
              opLiteral(minLit, Interpretation.Uint),
              opLiteral(maxLit, Interpretation.Uint),
            ]),
          ],
        });
      }

      // One literal bound zero + one non-literal bound -> ok
      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.WithinRatio, [u(1), u(2), uLit(0n), u(1)])],
      });
    });

    it("WithinAllowance: 2 operands, 0 children, Raw word key, Uint word amount", async () => {
      const u = (id: number) => opCapture(id, Interpretation.Uint);
      const uLit = (n: bigint) => opLiteral(w32(n), Interpretation.Uint);
      const base = [opLiteral(KEY), u(1)];

      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.WithinAllowance, base)],
      });

      // Invalid counts: 1, 3, 4
      for (const bad of [
        base.slice(0, 1),
        [...base, uLit(6n)],
        [...base, uLit(6n), uLit(18n)],
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.WithinAllowance, bad)],
        });
      }

      // Leaf with child
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.WithinAllowance, base),
          ruleNode(0, Operator.Equal, [opCapture(1), opLiteral(w32(1))]),
        ],
      });

      // allowanceKey ([0]): word operand with Raw (reject Uint, Int, Tuple, Array)
      for (const badKey of [
        opLiteral(KEY, Interpretation.Uint),
        opLiteral(KEY, Interpretation.Int),
        opCapture(3),
        opCapture(4),
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.WithinAllowance, [badKey, u(1)])],
        });
      }

      // amount ([1]): Uint word operand
      for (const badAmount of [
        opCapture(1, Interpretation.Raw),
        opCapture(1, Interpretation.Int),
        opCapture(3, Interpretation.Uint),
        opCapture(4, Interpretation.Uint),
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.WithinAllowance, [opLiteral(KEY), badAmount]),
          ],
        });
      }
    });

    it("Add / Mul / DivUp: 2 Uint word operands, 1 child, non-zero literal divisor", async () => {
      const u = (id: number) => opCapture(id, Interpretation.Uint);
      const uLit = (n: bigint) => opLiteral(w32(n), Interpretation.Uint);
      const child = ruleNode(0, Operator.GreaterThan, [
        opLocal(0),
        opLiteral(w32(1), Interpretation.Uint),
      ]);

      for (const op of [Operator.Add, Operator.Mul, Operator.DivUp]) {
        const base = [u(1), uLit(2n)];

        await expectPackOk({
          shape: allKindsShape,
          rule: [ruleNode(0, op, base), child],
        });

        // Invalid counts: 1, 3
        for (const bad of [base.slice(0, 1), [...base, uLit(3n)]]) {
          await expectRuleError({
            shape: allKindsShape,
            rule: [ruleNode(0, op, bad), child],
          });
        }

        // 0 children, 2 children
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, op, base)],
        });
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, op, base), child, child],
        });

        // Both are Uint word operands (reject Raw, Int, Tuple, Array)
        for (const idx of [0, 1]) {
          for (const badOp of [
            opCapture(1, Interpretation.Raw),
            opCapture(1, Interpretation.Int),
            opCapture(3, Interpretation.Uint),
            opCapture(4, Interpretation.Uint),
          ]) {
            const ops = [...base];
            ops[idx] = badOp;
            await expectRuleError({
              shape: allKindsShape,
              rule: [ruleNode(0, op, ops), child],
            });
          }
        }
      }

      // A zero literal: rejected as the divisor of DivUp, fine anywhere else
      for (const zero of [w32(0), "0x00" as Hex, "0x" as Hex]) {
        const zeroLit = opLiteral(zero, Interpretation.Uint);
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.DivUp, [u(1), zeroLit]), child],
        });
        await expectPackOk({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.DivUp, [zeroLit, u(1)]), child],
        });
        await expectPackOk({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Mul, [u(1), zeroLit]), child],
        });
      }

      // A non-literal divisor is left to evaluation
      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.DivUp, [u(1), u(1)]), child],
      });
    });

    it("Sub: 2 Uint or Int word operands in any mix, 1 child", async () => {
      const child = ruleNode(0, Operator.GreaterThan, [
        opLocal(0),
        opLiteral(w32(1), Interpretation.Uint),
      ]);
      const numeric = [
        opCapture(1, Interpretation.Uint),
        opCapture(1, Interpretation.Int),
        opLiteral(w32(1), Interpretation.Uint),
        opLiteral(w32(1), Interpretation.Int),
      ];
      const base = [numeric[0], numeric[1]];

      // Every mix of Uint and Int
      for (const a of numeric) {
        for (const b of numeric) {
          await expectPackOk({
            shape: allKindsShape,
            rule: [ruleNode(0, Operator.Sub, [a, b]), child],
          });
        }
      }

      // Invalid counts: 1, 3
      for (const bad of [base.slice(0, 1), [...base, numeric[2]]]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Sub, bad), child],
        });
      }

      // 0 children, 2 children
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Sub, base)],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Sub, base), child, child],
      });

      // Both are Uint or Int word operands (reject Raw, Tuple, Array)
      for (const idx of [0, 1]) {
        for (const badOp of [
          opCapture(1, Interpretation.Raw),
          opCapture(3, Interpretation.Uint),
          opCapture(4, Interpretation.Int),
        ]) {
          const ops = [...base];
          ops[idx] = badOp;
          await expectRuleError({
            shape: allKindsShape,
            rule: [ruleNode(0, Operator.Sub, ops), child],
          });
        }
      }
    });

    it("Abs: 1 Int word operand, 1 child", async () => {
      const child = ruleNode(0, Operator.GreaterThan, [
        opLocal(0),
        opLiteral(w32(1), Interpretation.Uint),
      ]);
      const base = [opCapture(1, Interpretation.Int)];

      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Abs, base), child],
      });

      // Invalid counts: 0, 2
      for (const bad of [[], [...base, ...base]]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Abs, bad), child],
        });
      }

      // 0 children, 2 children
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Abs, base)],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Abs, base), child, child],
      });

      // Int word operand (reject Raw, Uint, Tuple, Array)
      for (const badOp of [
        opCapture(1, Interpretation.Raw),
        opCapture(1, Interpretation.Uint),
        opCapture(3, Interpretation.Int),
        opCapture(4, Interpretation.Int),
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Abs, [badOp]), child],
        });
      }
    });

    it("Price: 2 operands, 1 child, 20-byte Literal adapter, byte operand params", async () => {
      const child = ruleNode(0, Operator.GreaterThan, [
        opLocal(0),
        opLiteral(w32(1), Interpretation.Uint),
      ]);
      const base = [opLiteral(ADAPTER), opLiteral("0x01")];

      // Valid: literal, empty, and captured params
      for (const params of [opLiteral("0x01"), opLiteral("0x"), opCapture(2)]) {
        await expectPackOk({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.Price, [opLiteral(ADAPTER), params]),
            child,
          ],
        });
      }

      // Invalid counts: 1, 3
      for (const bad of [base.slice(0, 1), [...base, opLiteral("0x")]]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Price, bad), child],
        });
      }

      // 0 children, 2 children
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Price, base)],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Price, base), child, child],
      });

      // adapter ([0]): Literal Raw of 20 bytes
      for (const badAdapter of [
        opLiteral("0x"),
        opLiteral(`0x${"11".repeat(19)}` as Hex),
        opLiteral(`0x${"11".repeat(21)}` as Hex),
        opLiteral(ADAPTER, Interpretation.Uint),
        opCapture(2),
        opSource(Source.To),
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.Price, [badAdapter, opLiteral("0x01")]),
            child,
          ],
        });
      }

      // params ([1]): byte operand (Raw)
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Price, [
            opLiteral(ADAPTER),
            opLiteral("0x01", Interpretation.Uint),
          ]),
          child,
        ],
      });
    });

    it("Call: 2+ operands, 1 child, target, callData or 4-byte selector + args", async () => {
      const child = ruleNode(0, Operator.Equal, [
        opReturn(0),
        opLiteral(w32(1)),
      ]);
      const targetUint = opLiteral(ADAPTER, Interpretation.Uint);

      // 1 operand -> rejected
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Call, [targetUint]), child],
      });

      // 0 or 2 children -> rejected
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Call, [targetUint, opLiteral(SELECTOR)])],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Call, [targetUint, opLiteral(SELECTOR)]),
          child,
          child,
        ],
      });

      // target: Uint or Raw word operand (reject Int, Tuple, Array)
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Call, [
            opSource(Source.To, Interpretation.Raw),
            opLiteral(SELECTOR),
          ]),
          child,
        ],
      });
      for (const badTarget of [
        opLiteral(ADAPTER, Interpretation.Int),
        opCapture(3, Interpretation.Uint),
        opCapture(4, Interpretation.Raw),
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.Call, [badTarget, opLiteral(SELECTOR)]),
            child,
          ],
        });
      }

      // 2-operand callData must be a byte operand (Raw)
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Call, [
            targetUint,
            opLiteral(SELECTOR, Interpretation.Uint),
          ]),
          child,
        ],
      });

      // 3+ operands: selector must be 4-byte Literal Raw
      for (const badSelector of [
        opLiteral("0x123456"),
        opLiteral("0x1234567890"),
        opLiteral(SELECTOR, Interpretation.Uint),
        opCapture(2),
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.Call, [
              targetUint,
              badSelector,
              opCapture(1, Interpretation.Uint),
            ]),
            child,
          ],
        });
      }

      // 3+ operands: Uint/Int args reject Tuple/Array, Raw args allow Tuple/un-sliced Array
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Call, [
            targetUint,
            opLiteral(SELECTOR),
            opCapture(1, Interpretation.Uint),
            opCapture(1, Interpretation.Int),
            opCapture(3, Interpretation.Raw),
            opCapture(4, Interpretation.Raw),
          ]),
          child,
        ],
      });
      for (const badArg of [
        opCapture(3, Interpretation.Uint),
        opCapture(4, Interpretation.Int),
      ]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.Call, [
              targetUint,
              opLiteral(SELECTOR),
              badArg,
            ]),
            child,
          ],
        });
      }
    });

    it("Length: Array or Buffer target; a word operand under any Interpretation, a byte operand with Raw", async () => {
      const child = ruleNode(0, Operator.Equal, [
        opCapture(1),
        opLiteral("0x01"),
      ]);
      const one = (i: Interpretation = Interpretation.Uint) =>
        opLiteral(w32(1), i);

      // Target: a Buffer (2) or an Array (4), never a Word (1) or a Tuple (3)
      for (const id of [2, 4]) {
        await expectPackOk({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Equal, [opLength(id), one()])],
        });
      }
      for (const id of [1, 3]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Equal, [opLength(id), one()])],
        });
      }

      // Comparisons: any Interpretation, as long as both sides share it
      for (const i of [
        Interpretation.Uint,
        Interpretation.Int,
        Interpretation.Raw,
      ]) {
        await expectPackOk({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Equal, [opLength(4, i), one(i)])],
        });
        await expectPackOk({
          shape: allKindsShape,
          rule: [ruleNode(0, Operator.Equal, [one(i), opLength(4, i)])],
        });
      }
      for (const op of [Operator.GreaterThan, Operator.LessThan]) {
        for (const i of [Interpretation.Uint, Interpretation.Int]) {
          await expectPackOk({
            shape: allKindsShape,
            rule: [ruleNode(0, op, [opLength(4, i), opLength(2, i)])],
          });
        }
        // Raw only under Equal
        await expectRuleError({
          shape: allKindsShape,
          rule: [
            ruleNode(0, op, [
              opLength(4, Interpretation.Raw),
              one(Interpretation.Raw),
            ]),
          ],
        });
      }
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Equal, [opLength(4), one(Interpretation.Int)]),
        ],
      });

      // Word slots: Slice bounds, WithinRatio, WithinAllowance amount, Call
      // target and args
      const length = opLength(4);
      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Slice, [opCapture(2), length]), child],
      });
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(2),
            one(),
            opLength(4, Interpretation.Int),
          ]),
          child,
        ],
      });
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.WithinRatio, [
            length,
            opLength(2),
            opLiteral(w32(9500), Interpretation.Uint),
            opLiteral(w32(10500), Interpretation.Uint),
          ]),
        ],
      });
      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.WithinAllowance, [opLiteral(KEY), length])],
      });
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Call, [
            opLiteral(ADAPTER, Interpretation.Uint),
            opLiteral(SELECTOR),
            length,
          ]),
          child,
        ],
      });
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Call, [length, opLiteral(SELECTOR)]),
          child,
        ],
      });

      // Byte slots, with Raw only: Bitmask, Call callData, WithinAllowance key
      const rawLength = opLength(4, Interpretation.Raw);
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Bitmask, [
            rawLength,
            opLiteral(w32(1)),
            opLiteral(w32(1)),
          ]),
        ],
      });
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Call, [
            opLiteral(ADAPTER, Interpretation.Uint),
            rawLength,
          ]),
          child,
        ],
      });
      await expectPackOk({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.WithinAllowance, [rawLength, one()])],
      });
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Bitmask, [
            length,
            opLiteral(w32(1)),
            opLiteral(w32(1)),
          ]),
        ],
      });

      // Not the shape itself: never iterated, never a Slice target
      for (const op of [Operator.Some, Operator.Every]) {
        await expectRuleError({
          shape: allKindsShape,
          rule: [ruleNode(0, op, [rawLength]), child],
        });
      }
      await expectRuleError({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            rawLength,
            opLiteral(w32(0), Interpretation.Int),
          ]),
          child,
        ],
      });
    });
  });

  describe("§5. Scope", () => {
    it("rejects a Calldata operand whose index is outside shapes", async () => {
      // Shapes: 0 Buffer, 1 Tuple, 2 Word
      const reads = (index: number, literalIndex = 0): Indexed => ({
        shapes: [
          rawShape(0, Encoding.Buffer, 4),
          rawShape(0, Encoding.Tuple),
          rawShape(1, Encoding.Word),
        ],
        rule: [
          {
            parent: 0,
            operator: Operator.Equal,
            operands: [at(index), lit(w32(1), literalIndex)],
          },
        ],
      });

      // Every shape can be read, the root included
      await expectPackOk(reads(0));
      await expectPackOk(reads(2));

      // One past the last shape, and the highest index
      await expectRuleError(reads(3));
      await expectRuleError(reads(65535));

      // Only a Calldata operand reads a shape: any other index is left alone
      await expectPackOk(reads(2, 65535));
    });

    it("enforces Array element scoping (single, nested, and by plain index)", async () => {
      // Element capture outside Some/Every
      await expectRuleError({
        shape: allKindsShape,
        rule: [ruleNode(0, Operator.Equal, [opCapture(5), opLiteral(w32(1))])],
      });

      // Nested arrays: rows -> row -> cell
      const rows = capture();
      const row = capture();
      const cell = capture();
      const nestedShape = calldata(
        tuple(array({ as: rows }, array({ as: row }, word({ as: cell })))),
      );

      // Valid: cell inside some(rows, some(row, ...))
      await expectPackOk(
        flattenCondition({
          shape: nestedShape,
          rule: some(rows, some(row, eq(cell, w32(1)))),
        }),
      );

      // Invalid: cell inside some(rows, ...) without some(row, ...)
      await expectRuleError(
        flattenCondition({
          shape: nestedShape,
          rule: some(
            rows,
            or(
              and(eq(row, w32(0)), eq(cell, w32(10))),
              and(some(row, eq(cell, w32(10))), eq(row, w32(0))),
            ),
          ),
        }),
      );

      // Invalid: inner Array `row` passed to outer `some([rows, row], ...)` (checked in incoming scope)
      await expectRuleError(
        flattenCondition({
          shape: nestedShape,
          rule: some([rows, row], eq(cell, w32(1))),
        }),
      );

      // By plain index: an Array needs no tag to be iterated
      const element = {
        parent: 0,
        operator: Operator.Equal,
        operands: [at(3), lit(w32(1))],
      };
      const untagged: Indexed = {
        shapes: [
          rawShape(0, Encoding.Buffer, 4),
          rawShape(0, Encoding.Tuple),
          rawShape(1, Encoding.Array),
          rawShape(2, Encoding.Word),
        ],
        rule: [
          { parent: 0, operator: Operator.Some, operands: [at(2)] },
          element,
        ],
      };
      await expectPackOk(untagged);

      // Invalid: its element outside Some/Every
      await expectRuleError({ ...untagged, rule: [element] });
    });

    it("forbids re-iterating or slicing an active Array inside its child (but allows siblings)", async () => {
      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, word({ as: item }))));

      // Re-iterating inside child
      await expectRuleError(
        flattenCondition({
          shape,
          rule: some(items, some(items, eq(item, w32(1)))),
        }),
      );
      await expectRuleError(
        flattenCondition({
          shape,
          rule: every(items, and(some(items, eq(item, w32(1))))),
        }),
      );

      // Slicing active Array inside child
      await expectRuleError(
        flattenCondition({
          shape,
          rule: some(items, slice(items, 0, eq(item, w32(1)))),
        }),
      );

      // Sibling iterations in And/Or -> ok
      await expectPackOk(
        flattenCondition({
          shape,
          rule: and(some(items, eq(item, w32(1))), every(items, gt(item, 0n))),
        }),
      );
    });

    it("restricts a sliced Array capture to Some, Every, and nested Slice (without leaking to siblings)", async () => {
      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, word({ as: item }))));

      // Allowed: nested Slice -> Some
      await expectPackOk(
        flattenCondition({
          shape,
          rule: slice(
            items,
            0,
            2,
            slice(items, 1, some(items, eq(item, w32(1)))),
          ),
        }),
      );

      // Allowed: sibling after Slice reads un-sliced Array as byte operand
      await expectPackOk(
        flattenCondition({
          shape,
          rule: and(
            slice(items, 0, 1, every(items, gt(item, 0n))),
            eq(items, w32(0)),
          ),
        }),
      );

      // Rejected: Equal(Raw), Bitmask, Call callData, Call Raw arg, WithinRatio params, WithinAllowance params
      await expectRuleError(
        flattenCondition({
          shape,
          rule: slice(items, 0, 1, eq(items, w32(0))),
        }),
      );
      await expectRuleError(
        flattenCondition({
          shape,
          rule: slice(items, 0, 1, bitmask(items, w32(1), w32(1))),
        }),
      );
      await expectRuleError(
        flattenCondition({
          shape,
          rule: slice(
            items,
            0,
            1,
            staticcall(ADAPTER, items, eq(ret(0), w32(1))),
          ),
        }),
      );
      await expectRuleError(
        flattenCondition({
          shape,
          rule: slice(
            items,
            0,
            1,
            staticcall(ADAPTER, SELECTOR, [items], eq(ret(0), w32(1))),
          ),
        }),
      );
      await expectRuleError(
        flattenCondition({
          shape,
          rule: slice(
            items,
            0,
            1,
            withinRatio(100n, 100n, {
              minBps: 10000,
              refAdapter: ADAPTER,
              refParams: items,
            }),
          ),
        }),
      );
      await expectRuleError(
        flattenCondition({
          shape,
          rule: slice(
            items,
            0,
            1,
            withinAllowance(KEY, 1n, { adapter: ADAPTER, params: items }),
          ),
        }),
      );

      // Still rejected inside Some over that sliced Array
      await expectRuleError(
        flattenCondition({
          shape,
          rule: slice(items, 0, 1, some(items, eq(items, w32(0)))),
        }),
      );
    });

    it("enforces ReturnData scoping (only inside Call's child, never leaking to siblings or outer Call operands)", async () => {
      const noCapturesShape: FlatShapeNode[] = [shapeNode(0, Encoding.Buffer)];

      // ReturnData at root
      await expectRuleError({
        shape: noCapturesShape,
        rule: [ruleNode(0, Operator.Equal, [opReturn(0), opLiteral(w32(1))])],
      });

      // ReturnData in outermost Call's own target or args
      await expectRuleError({
        shape: noCapturesShape,
        rule: [
          ruleNode(0, Operator.Call, [
            opReturn(0, Interpretation.Uint),
            opLiteral(SELECTOR),
          ]),
          ruleNode(0, Operator.Equal, [opReturn(0), opLiteral(w32(1))]),
        ],
      });
      await expectRuleError({
        shape: noCapturesShape,
        rule: [
          ruleNode(0, Operator.Call, [
            opLiteral(ADAPTER, Interpretation.Uint),
            opLiteral(SELECTOR),
            opReturn(0, Interpretation.Uint),
          ]),
          ruleNode(0, Operator.Equal, [opReturn(0), opLiteral(w32(1))]),
        ],
      });

      // ReturnData does not leak to sibling of Call
      await expectRuleError({
        shape: noCapturesShape,
        rule: [
          ruleNode(0, Operator.And),
          ruleNode(0, Operator.Call, [
            opLiteral(ADAPTER, Interpretation.Uint),
            opLiteral(SELECTOR),
          ]),
          ruleNode(0, Operator.Equal, [opReturn(0), opLiteral(w32(1))]),
          ruleNode(1, Operator.Equal, [opReturn(0), opLiteral(w32(1))]),
        ],
      });

      // Valid: ReturnData inside Call (with no captures in shape), and inside nested Call's operands
      await expectPackOk({
        shape: noCapturesShape,
        rule: [
          ruleNode(0, Operator.Call, [
            opLiteral(ADAPTER, Interpretation.Uint),
            opLiteral(SELECTOR),
          ]),
          ruleNode(0, Operator.Call, [
            opReturn(0, Interpretation.Uint),
            opLiteral(SELECTOR),
            opReturn(1, Interpretation.Raw),
          ]),
          ruleNode(1, Operator.Equal, [opReturn(255), opLiteral(w32(1))]),
        ],
      });
    });

    it("enforces Local scoping (one slot per value operator around the rule, never leaking to siblings or its own operands)", async () => {
      const noCapturesShape: FlatShapeNode[] = [shapeNode(0, Encoding.Buffer)];
      const one = opLiteral(w32(1), Interpretation.Uint);
      const reads = (parent: number, index: number) =>
        ruleNode(parent, Operator.GreaterThan, [opLocal(index), one]);

      // Local at root
      await expectRuleError({
        shape: noCapturesShape,
        rule: [reads(0, 0)],
      });

      // Local in the value operator's own operands
      await expectRuleError({
        shape: noCapturesShape,
        rule: [ruleNode(0, Operator.Add, [opLocal(0), one]), reads(0, 0)],
      });

      // Local does not leak to a sibling of the value operator
      await expectRuleError({
        shape: noCapturesShape,
        rule: [
          ruleNode(0, Operator.And),
          ruleNode(0, Operator.Add, [one, one]),
          reads(0, 0),
          reads(1, 0),
        ],
      });

      // One value operator: slot 0 only
      await expectPackOk({
        shape: noCapturesShape,
        rule: [ruleNode(0, Operator.Add, [one, one]), reads(0, 0)],
      });
      await expectRuleError({
        shape: noCapturesShape,
        rule: [ruleNode(0, Operator.Add, [one, one]), reads(0, 1)],
      });

      // Two nested: the inner one reads slot 0 in its operands, its child
      // reads slots 0 and 1, and slot 2 is out of scope
      const nested = (child: FlatRuleNode) => [
        ruleNode(0, Operator.Add, [one, one]),
        ruleNode(0, Operator.Mul, [opLocal(0), one]),
        child,
      ];
      await expectPackOk({ shape: noCapturesShape, rule: nested(reads(1, 0)) });
      await expectPackOk({ shape: noCapturesShape, rule: nested(reads(1, 1)) });
      await expectRuleError({
        shape: noCapturesShape,
        rule: nested(reads(1, 2)),
      });
      await expectRuleError({
        shape: noCapturesShape,
        rule: [
          ruleNode(0, Operator.Add, [one, one]),
          ruleNode(0, Operator.Mul, [opLocal(1), one]),
          reads(1, 0),
        ],
      });

      // And, Or and Call pass the scope down unchanged
      await expectPackOk({
        shape: noCapturesShape,
        rule: [
          ruleNode(0, Operator.Add, [one, one]),
          ruleNode(0, Operator.And),
          reads(1, 0),
          ruleNode(1, Operator.Call, [
            opLiteral(ADAPTER, Interpretation.Uint),
            opLiteral(SELECTOR),
            opLocal(0),
          ]),
          ruleNode(3, Operator.Equal, [
            opReturn(0),
            opLocal(0, Interpretation.Raw),
          ]),
        ],
      });

      // A Local is a word operand under any Interpretation, and a byte
      // operand with Raw
      for (const i of [
        Interpretation.Raw,
        Interpretation.Uint,
        Interpretation.Int,
      ]) {
        await expectPackOk({
          shape: noCapturesShape,
          rule: [
            ruleNode(0, Operator.Add, [one, one]),
            ruleNode(0, Operator.Equal, [opLocal(0, i), opLiteral(w32(1), i)]),
          ],
        });
      }
      await expectPackOk({
        shape: noCapturesShape,
        rule: [
          ruleNode(0, Operator.Add, [one, one]),
          ruleNode(0, Operator.WithinAllowance, [
            opLocal(0, Interpretation.Raw),
            opLocal(0),
          ]),
        ],
      });

      // It is not Calldata: no Some, Every or Slice over it
      for (const op of [Operator.Some, Operator.Every, Operator.Slice]) {
        await expectRuleError({
          shape: noCapturesShape,
          rule: [
            ruleNode(0, Operator.Add, [one, one]),
            ruleNode(
              0,
              op,
              op === Operator.Slice
                ? [opLocal(0, Interpretation.Raw), one]
                : [opLocal(0, Interpretation.Raw)],
            ),
            reads(1, 0),
          ],
        });
      }
    });

    it("scopes a Length operand like a Calldata one (shape index, Array elements), but not by Slice", async () => {
      // Shapes: 0 Buffer, 1 Tuple, 2 Array, 3 Buffer (its element)
      const reads = (index: number): Indexed => ({
        shapes: [
          rawShape(0, Encoding.Buffer, 4),
          rawShape(0, Encoding.Tuple),
          rawShape(1, Encoding.Array),
          rawShape(2, Encoding.Buffer),
        ],
        rule: [
          {
            parent: 0,
            operator: Operator.Equal,
            operands: [
              { ...at(index, Interpretation.Uint), source: Source.Length },
              { ...lit(w32(1)), i: Interpretation.Uint },
            ],
          },
        ],
      });

      // The root and a top-level Array can be read
      await expectPackOk(reads(0));
      await expectPackOk(reads(2));

      // An element outside Some/Every, one past the last shape, the highest index
      await expectRuleError(reads(3));
      await expectRuleError(reads(4));
      await expectRuleError(reads(65535));

      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, buffer({ as: item }))));

      // The length of an element, only inside Some/Every over its Array
      await expectPackOk(
        flattenCondition({ shape, rule: every(items, eq(len(item), 4n)) }),
      );
      await expectRuleError(
        flattenCondition({
          shape,
          rule: and(every(items, eq(item, "0x01")), eq(len(item), 4n)),
        }),
      );

      // The length of an Array while it is iterated, and while it is sliced
      await expectPackOk(
        flattenCondition({ shape, rule: every(items, eq(len(items), 2n)) }),
      );
      await expectPackOk(
        flattenCondition({ shape, rule: slice(items, 1, eq(len(items), 2n)) }),
      );

      // With Raw too: a byte operand, where the sliced Array itself is not
      await expectPackOk(
        flattenCondition({
          shape,
          rule: slice(items, 1, eq(raw(len(items)), w32(2))),
        }),
      );
      await expectPackOk(
        flattenCondition({
          shape,
          rule: slice(items, 1, bitmask(len(items), w32(1), w32(0))),
        }),
      );
      await expectRuleError(
        flattenCondition({ shape, rule: slice(items, 1, eq(items, w32(2))) }),
      );
    });
  });

  describe("§6. Left to evaluation (accepted by pack)", () => {
    it("accepts out-of-width literal word operands, mismatched Bitmask literals, and any ReturnData index", async () => {
      // 0-byte and 33-byte Uint/Int literal in comparisons
      for (const badLit of ["0x" as Hex, `0x${"11".repeat(33)}` as Hex]) {
        await expectPackOk({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.GreaterThan, [
              opCapture(1, Interpretation.Uint),
              opLiteral(badLit, Interpretation.Uint),
            ]),
          ],
        });
        await expectPackOk({
          shape: allKindsShape,
          rule: [
            ruleNode(0, Operator.LessThan, [
              opCapture(1, Interpretation.Int),
              opLiteral(badLit, Interpretation.Int),
            ]),
          ],
        });
      }

      // Non-32-byte Raw word literal (WithinAllowance allowanceKey & Call target)
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.WithinAllowance, [
            opLiteral("0x1234"),
            opCapture(1, Interpretation.Uint),
          ]),
        ],
      });
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Call, [
            opLiteral(ADAPTER, Interpretation.Raw),
            opLiteral(SELECTOR),
          ]),
          ruleNode(0, Operator.Equal, [opReturn(200), opLiteral(w32(1))]),
        ],
      });

      // Empty or mismatched-length Bitmask literals
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Bitmask, [
            opLiteral("0x"),
            opLiteral("0xff"),
            opLiteral("0x00ff"),
          ]),
        ],
      });

      // Slice with an empty Uint or 33-byte Int literal bound
      await expectPackOk({
        shape: allKindsShape,
        rule: [
          ruleNode(0, Operator.Slice, [
            opCapture(2),
            opLiteral("0x", Interpretation.Uint),
            opLiteral(`0x${"00".repeat(33)}` as Hex, Interpretation.Int),
          ]),
          ruleNode(0, Operator.Equal, [opCapture(2), opLiteral("0x")]),
        ],
      });

      // Builders sanity check: lt / int / from / to / value / every compose cleanly
      const x = capture();
      const xs = capture();
      await expectPackOk(
        flattenCondition({
          shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
          rule: every(
            xs,
            and(lt(int(x), int(-1n)), eq(from, to), gt(value, 0n)),
          ),
        }),
      );
    });
  });
});
