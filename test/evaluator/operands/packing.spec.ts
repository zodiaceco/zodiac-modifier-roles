import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  concatHex,
  decodeFunctionResult,
  encodeFunctionData,
  size,
  toFunctionSelector,
  type Address,
  type Hex,
} from "viem";

import { network } from "../../network.ts";
import {
  Status,
  call,
  flattenCondition,
  setup,
  w32,
  type Condition,
} from "../helpers.ts";
import {
  Operator,
  and,
  eq,
  every,
  from,
  gt,
  int,
  len,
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
} from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { evaluator, core, storePackedCondition, storeCondition, evaluate } =
  await setup(connection);
const callTarget = await viem.deployContract("MockCallTarget");
const SEL_CONSTANT = toFunctionSelector("function constantWord()");
const SEL_ECHO_UINT = toFunctionSelector("function echoUint(uint256)");
const SEL_MULTI_WORDS = toFunctionSelector(
  "function multiWords(uint256,uint256,uint256)",
);

/** `Some` over `count` distinct Arrays. */
function zippedArrays(count: number) {
  const arrays = Array.from({ length: count }, capture);
  const fields = arrays.map((as) => array({ as }, word()));
  return flattenCondition({
    shape: calldata(tuple(fields[0], ...fields.slice(1))),
    rule: some(arrays, eq(from, to)),
  });
}

describe("Operands - packed form", () => {
  after(async () => {
    await connection.close();
  });

  // Shape flags (top nibble of byte 0)
  const IS_INLINE = 0x1;
  const HAS_SELF_CAPTURE = 0x2;
  const HAS_INNER_CAPTURE = 0x4;

  // header (8B) | shapes (9B each: flags|encoding 1, leadingBytes 2, headWords 2, childCount 2, childOffset 2)
  const shapeEntry = (packed: Hex, shape: number) => {
    const start = 2 + (8 + shape * 9) * 2;
    const byte0 = parseInt(packed.slice(start, start + 2), 16);
    return {
      flags: byte0 >> 4,
      encoding: byte0 & 0x0f,
      headWords: parseInt(packed.slice(start + 6, start + 10), 16),
      childCount: parseInt(packed.slice(start + 10, start + 14), 16),
      childOffset: parseInt(packed.slice(start + 14, start + 18), 16),
    };
  };

  it("a rule mixing all seven sources evaluates as written", async () => {
    const currentAvatar = await core.read.avatar();
    const dest: Address = "0x000000000000000000000000000000000000cafe";
    const root = capture();
    const recipient = capture();
    const amount = capture();
    const shape = calldata(
      { as: root },
      tuple(word({ as: recipient }), word({ as: amount })),
    );
    const permission = await storeCondition({
      shape,
      rule: and(
        eq(len(root), 4 + 64),
        eq(recipient, from),
        gt(amount, 100n),
        eq(amount, value),
        staticcall(
          callTarget.address,
          SEL_ECHO_UINT,
          [uint(to)],
          eq(ret(0), to),
        ),
      ),
    });
    const fn = "function fn(address,uint256)";
    assert.equal(
      await evaluate(permission, call(fn, [currentAvatar, 250n]), {
        to: dest,
        value: 250n,
      }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(permission, call(fn, [currentAvatar, 250n]), {
        to: dest,
        value: 249n,
      }),
      Status.NotEqual,
    );
  });

  it("a 1-byte and a >255-byte literal survive packing, and a 65535-byte literal packs", async () => {
    const payload = capture();
    const shape = calldata(tuple(buffer({ as: payload })));

    const oneByte = await storeCondition({
      shape,
      rule: eq(payload, "0xab"),
    });
    assert.equal(
      await evaluate(oneByte, call("function fn(bytes)", ["0xab"])),
      Status.Ok,
    );

    // >255 bytes exercises both bytes of the 16-bit literal length field
    const longLiteral = `0x${"cd".repeat(300)}` as Hex;
    const longPermission = await storeCondition({
      shape,
      rule: eq(payload, longLiteral),
    });
    assert.equal(
      await evaluate(longPermission, call("function fn(bytes)", [longLiteral])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(
        longPermission,
        call("function fn(bytes)", [`0x${"cd".repeat(299)}ce`]),
      ),
      Status.NotEqual,
    );

    // 65535 bytes is the max 16-bit literal length (exceeds EIP-170 deploy limit, so verify pack)
    const maxLiteral = `0x${"ef".repeat(65535)}` as Hex;
    const packed = await evaluator.read.pack([
      flattenCondition({ shape, rule: eq(payload, maxLiteral) }),
    ]);
    assert.ok(packed.length > 65535 * 2);
  });

  it("operands after a long literal are read at the right offset", async () => {
    const payload = capture();
    const longLiteral = `0x${"aa".repeat(300)}` as Hex;
    // Long literal is operands[0], capture is operands[1]
    const permission = await storeCondition({
      shape: calldata(tuple(buffer({ as: payload }))),
      rule: eq(longLiteral, payload),
    });
    assert.equal(
      await evaluate(permission, call("function fn(bytes)", [longLiteral])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(permission, call("function fn(bytes)", ["0xaa"])),
      Status.NotEqual,
    );
  });

  it("sibling rules after a rule with literals are read at the right offset", async () => {
    const first = capture();
    const second = capture();
    const third = capture();
    const longLiteral = `0x${"11".repeat(300)}` as Hex;
    const shape = calldata(
      tuple(buffer({ as: first }), word({ as: second }), buffer({ as: third })),
    );
    const permission = await storeCondition({
      shape,
      rule: and(
        eq(first, longLiteral),
        gt(second, 50n),
        eq(third, "0xdeadbeef"),
      ),
    });
    const fn = "function fn(bytes,uint256,bytes)";
    assert.equal(
      await evaluate(permission, call(fn, [longLiteral, 51n, "0xdeadbeef"])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(permission, call(fn, [longLiteral, 51n, "0xdeadbeee"])),
      Status.NotEqual,
    );
  });

  it("Some with 1 and 2 array operands evaluates, and 255 operands packs", async () => {
    const xs = capture();
    const x = capture();
    const ys = capture();
    const y = capture();

    const oneArr = await storeCondition({
      shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
      rule: some(xs, eq(x, w32(5))),
    });
    assert.equal(
      await evaluate(oneArr, call("function fn(uint256[])", [[1n, 5n]])),
      Status.Ok,
    );

    const twoArrs = await storeCondition({
      shape: calldata(
        tuple(
          array({ as: xs }, word({ as: x })),
          array({ as: ys }, word({ as: y })),
        ),
      ),
      rule: some([xs, ys], eq(x, y)),
    });
    assert.equal(
      await evaluate(
        twoArrs,
        call("function fn(uint256[],uint256[])", [
          [1n, 5n],
          [2n, 5n],
        ]),
      ),
      Status.Ok,
    );

    // The 8-bit operandCount can hold 255 distinct iteration targets.
    const flat = zippedArrays(255);
    const packed = await evaluator.read.pack([flat]);
    const ruleStart = 8 + flat.shapes.length * 9;
    const operandCount = 2 + (ruleStart + 5) * 2;
    assert.equal(packed.slice(operandCount, operandCount + 2), "ff");
  });

  it("pack reverts with IllFormedRule for a 65536-byte literal or 256 operands", async () => {
    const payload = capture();
    const shape = calldata(tuple(buffer({ as: payload })));

    const tooLong = `0x${"ab".repeat(65536)}` as Hex;
    await viem.assertions.revertWithCustomError(
      evaluator.read.pack([
        flattenCondition({ shape, rule: eq(payload, tooLong) }),
      ]),
      evaluator,
      "IllFormedRule",
    );

    // A second literal starting past byte offset 65535 overflows the 16-bit literalOffset
    await viem.assertions.revertWithCustomError(
      evaluator.read.pack([
        flattenCondition({
          shape,
          rule: and(
            eq(payload, `0x${"ef".repeat(65535)}` as Hex),
            eq(payload, "0x01"),
          ),
        }),
      ]),
      evaluator,
      "IllFormedRule",
    );

    await viem.assertions.revertWithCustomError(
      evaluator.read.pack([zippedArrays(256)]),
      evaluator,
      "IllFormedRule",
    );
  });

  async function packWithin30M(condition: Condition) {
    // `read.pack` does not take a gas limit
    const publicClient = await viem.getPublicClient();
    const { data } = await publicClient.call({
      to: evaluator.address,
      data: encodeFunctionData({
        abi: evaluator.abi,
        functionName: "pack",
        args: [flattenCondition(condition)],
      }),
      gas: 30_000_000n,
    });
    return decodeFunctionResult({
      abi: evaluator.abi,
      functionName: "pack",
      data: data!,
    });
  }

  it("a condition close to the contract size limit packs within 30M gas", async () => {
    const x = capture();
    const [first, ...rest] = Array.from({ length: 500 }, (_, i) =>
      eq(x, w32(i + 1)),
    );
    const packed = await packWithin30M({
      shape: calldata(tuple(word({ as: x }))),
      rule: or(first, ...rest),
    });
    // header, 3 shapes, 501 rules, 1000 operands, 500 literals
    assert.equal(size(packed), 8 + 3 * 9 + 501 * 8 + 1000 * 3 + 500 * (2 + 32));

    const permission = await storePackedCondition(packed);
    const fn = "function fn(uint256)";
    assert.equal(await evaluate(permission, call(fn, [500n])), Status.Ok);
    assert.equal(
      await evaluate(permission, call(fn, [501n])),
      Status.OrViolation,
    );
  });

  it("1,431 pairwise comparisons without literals pack within 30M gas", async () => {
    const fields = Array.from({ length: 54 }, capture);
    const [first, ...rest] = fields.map((as) => word({ as }));
    const comparisons = fields.flatMap((a, i) =>
      fields.slice(i + 1).map((b) => eq(a, b)),
    );
    const packed = await packWithin30M({
      shape: calldata(tuple(first, ...rest)),
      rule: or(...comparisons),
    });
    const permission = await storePackedCondition(packed);
    const values = fields.map((_, i) => BigInt(i));
    const fn = "function fn(uint256[54])";
    assert.equal(
      await evaluate(permission, call(fn, [values])),
      Status.OrViolation,
    );
    // Only the last pair matches.
    values[53] = values[52];
    assert.equal(await evaluate(permission, call(fn, [values])), Status.Ok);
  });

  it("Slice with 2 and with 3 operands (literal and capture bounds) evaluates as written, and rules after it are read at the right offset", async () => {
    const payload = capture();
    const startCap = capture();
    const endCap = capture();
    const tailWord = capture();
    const shape = calldata(
      tuple(
        buffer({ as: payload }),
        word({ as: startCap }),
        word({ as: endCap }),
        word({ as: tailWord }),
      ),
    );
    const permission = await storeCondition({
      shape,
      rule: and(
        slice(payload, 2, eq(payload, "0xdeadbeef")),
        slice(payload, startCap, endCap, eq(payload, "0xdead")),
        eq(tailWord, w32(99)),
      ),
    });
    const fn = "function fn(bytes,uint256,uint256,uint256)";
    assert.equal(
      await evaluate(permission, call(fn, ["0x1122deadbeef", 2n, 4n, 99n])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(permission, call(fn, ["0x1122deadbeef", 2n, 4n, 100n])),
      Status.NotEqual,
    );
    assert.equal(
      await evaluate(permission, call(fn, ["0x1122deadbeef", 3n, 5n, 99n])),
      Status.NotEqual,
    );
  });

  it("packs and unpacks Raw, Uint and Int across all seven sources", async () => {
    const currentAvatar = await core.read.avatar();
    const dest: Address = "0x000000000000000000000000000000000000cafe";
    const rawAddr = capture();
    const signedBuf = capture();
    const shape = calldata(
      tuple(buffer({ as: rawAddr }), buffer({ as: signedBuf })),
    );
    const permission = await storeCondition({
      shape,
      rule: and(
        eq(uint(rawAddr), uint(from)),
        eq(uint(from), uint(rawAddr)),
        eq(int(signedBuf), int("0xff")),
        eq(int("0xff"), int(signedBuf)),
        gt(int(value), int(signedBuf)),
        gt(uint(value), 0n),
        gt(int(to), int(signedBuf)),
        eq(uint(to), uint(dest)),
        eq(rawAddr, currentAvatar),
        eq(len(rawAddr), 20n),
        eq(raw(len(rawAddr)), w32(20)),
        gt(int(len(rawAddr)), int(signedBuf)),
        staticcall(
          callTarget.address,
          SEL_ECHO_UINT,
          [int(-5n)],
          and(
            eq(
              ret(0),
              "0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb",
            ),
            eq(int(ret(0)), -5n),
            gt(uint(ret(0)), 0n),
          ),
        ),
      ),
    });
    const fn = "function fn(bytes,bytes)";
    assert.equal(
      await evaluate(permission, call(fn, [currentAvatar, "0xffff"]), {
        to: dest,
        value: 1n,
      }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(permission, call(fn, [currentAvatar, "0x01"]), {
        to: dest,
        value: 1n,
      }),
      Status.NotEqual,
    );
  });

  it("a ReturnData operand keeps its word index, and operands after it are read at the right offset", async () => {
    const x = capture();
    const permission = await storeCondition({
      shape: calldata(tuple(word({ as: x }))),
      rule: staticcall(
        callTarget.address,
        SEL_MULTI_WORDS,
        [uint(10n), uint(20n), uint(30n)],
        and(eq(ret(2), x), eq(ret(1), w32(20)), eq(ret(0), w32(10))),
      ),
    });
    assert.equal(
      await evaluate(permission, call("function fn(uint256)", [30n])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(permission, call("function fn(uint256)", [20n])),
      Status.NotEqual,
    );
  });

  it("From, To and Value take no extra bytes, and operands after them are read at the right offset", async () => {
    const currentAvatar = await core.read.avatar();
    const dest: Address = "0x000000000000000000000000000000000000babe";
    const a = capture();
    const b = capture();
    const c = capture();
    const permission = await storeCondition({
      shape: calldata(tuple(word({ as: a }), word({ as: b }), word({ as: c }))),
      rule: and(eq(from, a), eq(to, b), eq(value, c)),
    });
    const fn = "function fn(address,address,uint256)";
    assert.equal(
      await evaluate(permission, call(fn, [currentAvatar, dest, 123n]), {
        to: dest,
        value: 123n,
      }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(permission, call(fn, [currentAvatar, dest, 124n]), {
        to: dest,
        value: 123n,
      }),
      Status.NotEqual,
    );
  });

  it("Call with 2 and with 3+ operands evaluates as written, and rules after it are read at the right offset", async () => {
    const x = capture();
    const tailWord = capture();
    const permission = await storeCondition({
      shape: calldata(tuple(word({ as: x }), word({ as: tailWord }))),
      rule: and(
        staticcall(callTarget.address, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
        staticcall(
          callTarget.address,
          SEL_MULTI_WORDS,
          [uint(x), uint(2n), uint(3n)],
          and(eq(uint(ret(0)), 7n), eq(uint(ret(2)), 3n)),
        ),
        eq(tailWord, w32(99)),
      ),
    });
    const fn = "function fn(uint256,uint256)";
    assert.equal(await evaluate(permission, call(fn, [7n, 99n])), Status.Ok);
    assert.equal(
      await evaluate(permission, call(fn, [7n, 100n])),
      Status.NotEqual,
    );
  });

  it("a Calldata operand is packed with the index of its shape", async () => {
    // header (8 bytes) | shapes (9 each) | rules (8 each) | operands (3 each)
    const operand = (packed: Hex, shapes: number, n: number) => {
      const start = 2 + (8 + shapes * 9 + 1 * 8 + n * 3) * 2;
      return packed.slice(start, start + 6);
    };

    // Shapes, breadth-first: 0 Buffer, 1 Tuple, 2 a, 3 b, 4 c
    const c = capture();
    const packed = await evaluator.read.pack([
      flattenCondition({
        shape: calldata(tuple(word(), word(), word({ as: c }))),
        rule: eq(c, w32(1)),
      }),
    ]);
    // Header: version (1), shapeCount (2), ruleCount (2), operandCount (2), flags (1)
    assert.equal(packed.slice(2, 18), "0100050001000200");
    // source Calldata (0), Raw (0), shape 4
    assert.equal(operand(packed, 5, 0), "000004");
    // source Literal (3), Raw (0), literal offset 0
    assert.equal(operand(packed, 5, 1), "300000");

    // Shapes, breadth-first: 0 Buffer, 1 Tuple, 2 Word, 3 xs, 4 its element
    const xs = capture();
    const packedLength = await evaluator.read.pack([
      flattenCondition({
        shape: calldata(tuple(word(), array({ as: xs }, word()))),
        rule: eq(len(xs), 2),
      }),
    ]);
    // source Length (1), Uint (1), shape 3
    assert.equal(operand(packedLength, 5, 0), "110003");
    // source Literal (3), Uint (1), literal offset 0
    assert.equal(operand(packedLength, 5, 1), "310000");
  });

  it("shapes pack flags, headWords, childCount and childOffset (including nested dynamic tuples)", async () => {
    const a = capture();
    const packed = await evaluator.read.pack([
      flattenCondition({
        shape: calldata(
          tuple(
            word({ as: a }),
            tuple(tuple(word(), word()), word()),
            buffer(),
            array(tuple(word(), word(), word())),
            tuple(word(), buffer()),
            tuple(tuple(word(), word(), buffer()), word()),
            array(tuple(word(), buffer())),
          ),
        ),
        rule: eq(a, w32(1)),
      }),
    ]);

    // Breadth-first:
    //    0 Buffer         1 Tuple (7 children: slot words 1+3+1+1+1+1+1 = 9)
    //    2 Word(a)        3 Tuple(Tuple(W,W), W)
    //    4 Buffer         5 Array(Tuple(W,W,W))   6 Tuple(W, Buf)
    //    7 Tuple(Tuple(W,W,Buf), W)               8 Array(Tuple(W, Buf))
    //    9 Tuple(W,W), 10 W                       (fields of 3)
    //   11 Tuple(W,W,W)                           (element of 5)
    //   12 W, 13 Buf                              (fields of 6)
    //   14 Tuple(W,W,Buf), 15 W                   (fields of 7)
    //   16 Tuple(W,Buf)                           (element of 8)
    //   17..18 W (of 9), 19..21 W (of 11), 22..24 W,W,Buf (of 14), 25..26 W,Buf (of 16)
    assert.equal(parseInt(packed.slice(4, 8), 16), 27);
    const entries = Array.from({ length: 27 }, (_, i) => shapeEntry(packed, i));

    assert.deepEqual(
      entries.map((e) => e.headWords),
      [
        1, 9, 1, 3, 1, 1, 2, 2, 1, 2, 1, 3, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1,
        1, 1, 1,
      ],
    );
    assert.deepEqual(
      entries.map((e) => e.flags),
      [
        HAS_INNER_CAPTURE,
        HAS_INNER_CAPTURE,
        IS_INLINE | HAS_SELF_CAPTURE,
        IS_INLINE,
        0,
        0,
        0,
        0,
        0,
        IS_INLINE,
        IS_INLINE,
        IS_INLINE,
        IS_INLINE,
        0,
        0,
        IS_INLINE,
        0,
        IS_INLINE,
        IS_INLINE,
        IS_INLINE,
        IS_INLINE,
        IS_INLINE,
        IS_INLINE,
        IS_INLINE,
        0,
        IS_INLINE,
        0,
      ],
    );
    assert.deepEqual(
      entries.slice(0, 17).map((e) => [e.childCount, e.childOffset]),
      [
        [1, 1],
        [7, 1],
        [0, 0],
        [2, 6],
        [0, 0],
        [1, 6],
        [2, 6],
        [2, 7],
        [1, 8],
        [2, 8],
        [0, 0],
        [3, 8],
        [0, 0],
        [0, 0],
        [3, 8],
        [0, 0],
        [2, 9],
      ],
    );
  });

  it("HAS_INNER_CAPTURE reflects strict descendants only", async () => {
    // Captured tuple whose children are uncaptured, alongside a captured tuple
    // that also has a captured descendant.
    const leafTuple = capture();
    const outerTuple = capture();
    const innerWord = capture();
    const packed = await evaluator.read.pack([
      flattenCondition({
        shape: calldata(
          tuple(
            tuple({ as: leafTuple }, word(), word()),
            tuple({ as: outerTuple }, word({ as: innerWord }), word()),
          ),
        ),
        rule: and(
          eq(leafTuple, concatHex([w32(1), w32(2)])),
          eq(outerTuple, concatHex([w32(3), w32(4)])),
          eq(innerWord, w32(3)),
        ),
      }),
    ]);

    // BFS: 0 Buffer, 1 Tuple, 2 leafTuple, 3 outerTuple, 4..5 of leafTuple, 6 innerWord, 7 word
    assert.deepEqual(
      Array.from({ length: 8 }, (_, i) => shapeEntry(packed, i).flags),
      [
        HAS_INNER_CAPTURE,
        IS_INLINE | HAS_INNER_CAPTURE,
        IS_INLINE | HAS_SELF_CAPTURE,
        IS_INLINE | HAS_SELF_CAPTURE | HAS_INNER_CAPTURE,
        IS_INLINE,
        IS_INLINE,
        IS_INLINE | HAS_SELF_CAPTURE,
        IS_INLINE,
      ],
    );
  });

  it("header flags, rule links, sources and literal offsets are packed", async () => {
    const x = capture();
    const y = capture();
    const packed = await evaluator.read.pack([
      flattenCondition({
        shape: calldata(tuple(word({ as: x }), word({ as: y }))),
        rule: and(
          eq(x, from),
          eq(y, to),
          gt(x, value),
          withinAllowance(w32(7), x),
          staticcall(callTarget.address, SEL_CONSTANT, eq(ret(0), w32(42))),
        ),
      }),
    ]);

    // Header: version=1, shapeCount=4, ruleCount=7, operandCount=12, flags=0x1f (all 5 set)
    assert.equal(packed.slice(2, 18), "0100040007000c1f");

    // Rules (8 bytes each, starting at byte 8 + 4*9 = 44):
    //   0: And (5 children @ +1, 0 ops)
    //   1: Equal(x, from) (0 children, 2 ops @ 0)
    //   2: Equal(y, to) (0 children, 2 ops @ 2)
    //   3: GreaterThan(x, value) (0 children, 2 ops @ 4)
    //   4: WithinAllowance(w32(7), x) (0 children, 2 ops @ 6)
    //   5: Call(target, sel) (1 child @ +1, 2 ops @ 8)
    //   6: Equal(ret(0), w32(42)) (0 children, 2 ops @ 10)
    const ruleEntry = (n: number) => {
      const start = 2 + (8 + 4 * 9 + n * 8) * 2;
      return {
        operator: parseInt(packed.slice(start, start + 2), 16),
        childCount: parseInt(packed.slice(start + 2, start + 6), 16),
        childOffset: parseInt(packed.slice(start + 6, start + 10), 16),
        operandCount: parseInt(packed.slice(start + 10, start + 12), 16),
        operandStart: parseInt(packed.slice(start + 12, start + 16), 16),
      };
    };
    assert.deepEqual(
      Array.from({ length: 7 }, (_, i) => ruleEntry(i)),
      [
        {
          operator: Operator.And,
          childCount: 5,
          childOffset: 1,
          operandCount: 0,
          operandStart: 0,
        },
        {
          operator: Operator.Equal,
          childCount: 0,
          childOffset: 0,
          operandCount: 2,
          operandStart: 0,
        },
        {
          operator: Operator.Equal,
          childCount: 0,
          childOffset: 0,
          operandCount: 2,
          operandStart: 2,
        },
        {
          operator: Operator.GreaterThan,
          childCount: 0,
          childOffset: 0,
          operandCount: 2,
          operandStart: 4,
        },
        {
          operator: Operator.WithinAllowance,
          childCount: 0,
          childOffset: 0,
          operandCount: 2,
          operandStart: 6,
        },
        {
          operator: Operator.Call,
          childCount: 1,
          childOffset: 1,
          operandCount: 2,
          operandStart: 8,
        },
        {
          operator: Operator.Equal,
          childCount: 0,
          childOffset: 0,
          operandCount: 2,
          operandStart: 10,
        },
      ],
    );

    // Operands (3 bytes each, starting at byte 8 + 4*9 + 7*8 = 100):
    //   1: From (4), 3: To (5), 5: Value (6)
    //   6: Literal w32(7) (3, offset 0 -> 2+32=34 bytes)
    //   8: Literal callTarget (3, offset 34 -> 2+20=22 bytes)
    //   9: Literal SEL_CONSTANT (3, offset 56 -> 2+4=6 bytes)
    //  10: ReturnData 0 (2)
    //  11: Literal w32(42) (3, offset 62)
    const operandHex = (n: number) => {
      const start = 2 + (8 + 4 * 9 + 7 * 8 + n * 3) * 2;
      return packed.slice(start, start + 6);
    };
    assert.equal(operandHex(1), "400000");
    assert.equal(operandHex(3), "500000");
    assert.equal(operandHex(5), "610000");
    assert.equal(operandHex(6), "300000");
    assert.equal(operandHex(8), "310022"); // 34 = 0x22
    assert.equal(operandHex(9), "300038"); // 56 = 0x38
    assert.equal(operandHex(10), "200000");
    assert.equal(operandHex(11), "30003e"); // 62 = 0x3e
  });

  it("nested dynamic tuples and arrays of dynamic tuples evaluate cleanly", async () => {
    const innerWord = capture();
    const outerWord = capture();
    const arr = capture();
    const elemBuf = capture();
    const permission = await storeCondition({
      shape: calldata(
        tuple(
          tuple(
            tuple(word({ as: innerWord }), word(), buffer()),
            word({ as: outerWord }),
          ),
          array({ as: arr }, tuple(word(), buffer({ as: elemBuf }))),
        ),
      ),
      rule: and(
        eq(innerWord, w32(11)),
        eq(outerWord, w32(22)),
        some(arr, eq(elemBuf, "0xbeef")),
      ),
    });
    const fn =
      "function fn(((uint256,uint256,bytes),uint256),(uint256,bytes)[])";
    assert.equal(
      await evaluate(
        permission,
        call(fn, [
          [[11n, 0n, "0x1234"], 22n],
          [
            [1n, "0xaaaa"],
            [2n, "0xbeef"],
          ],
        ]),
      ),
      Status.Ok,
    );
    assert.equal(
      await evaluate(
        permission,
        call(fn, [[[11n, 0n, "0x1234"], 23n], [[2n, "0xbeef"]]]),
      ),
      Status.NotEqual,
    );
  });

  it("reverts with UnsupportedVersion on an unrecognized packed format version or truncated header", async () => {
    const a = capture();
    const packed = await evaluator.read.pack([
      flattenCondition({
        shape: calldata(tuple(word({ as: a }))),
        rule: eq(a, w32(1)),
      }),
    ]);
    const badVersion = await storePackedCondition(
      `0x02${packed.slice(4)}` as Hex,
    );
    await viem.assertions.revertWithCustomError(
      evaluate(badVersion, call("function fn(uint256)", [1n])),
      evaluator,
      "UnsupportedVersion",
    );

    const truncatedHeader = await storePackedCondition("0x01000100010002");
    await viem.assertions.revertWithCustomError(
      evaluate(truncatedHeader, call("function fn(uint256)", [1n])),
      evaluator,
      "UnsupportedVersion",
    );
  });

  it("a shape past index 255 is read by its operand", async () => {
    // 300 words: the last one is shape 301, beyond one byte
    const last = capture();
    const words = Array.from({ length: 299 }, () => word());
    const permission = await storeCondition({
      shape: calldata(tuple(word(), ...words.slice(1), word({ as: last }))),
      rule: eq(last, w32(7)),
    });
    const args = (tail: bigint) =>
      `0x00000000${"00".repeat(32 * 299)}${w32(tail).slice(2)}` as Hex;
    assert.equal(await evaluate(permission, args(7n)), Status.Ok);
    assert.equal(await evaluate(permission, args(8n)), Status.NotEqual);
  });

  it("fields past 255 in a shape are read whole", async () => {
    const zeros = (count: number) => `0x${"00".repeat(count)}` as Hex;
    const words = (count: number) =>
      Array.from({ length: count }, () => word());
    const x = capture();
    const rule = eq(x, w32(7));

    // leadingBytes
    const prefixed = await storeCondition({
      shape: buffer({ leadingBytes: 300 }, tuple(word({ as: x }))),
      rule,
    });
    assert.equal(
      await evaluate(prefixed, concatHex([zeros(300), w32(7)])),
      Status.Ok,
    );

    // headWords: the bytes tail comes after a head of 300 words
    const wideHead = await storeCondition({
      shape: calldata(tuple(word(), ...words(298), buffer({ as: x }))),
      rule,
    });
    assert.equal(
      await evaluate(
        wideHead,
        concatHex([zeros(4 + 299 * 32), w32(300 * 32), w32(32), w32(7)]),
      ),
      Status.Ok,
    );

    // childOffset: 300 siblings sit between the inner tuple and its child
    const farChild = await storeCondition({
      shape: calldata(tuple(tuple(word(), word({ as: x })), ...words(300))),
      rule,
    });
    assert.equal(
      await evaluate(
        farChild,
        concatHex([zeros(4 + 32), w32(7), zeros(300 * 32)]),
      ),
      Status.Ok,
    );
  });

  it("fields past 255 in a rule are read whole", async () => {
    const xs = capture();
    const x = capture();
    const n = capture();
    const shape = calldata(
      tuple(word({ as: n }), array({ as: xs }, word({ as: x }))),
    );
    const fn = "function fn(uint256,uint256[])";
    const isOneTo300 = Array.from({ length: 300 }, (_, i) => eq(n, w32(i + 1)));

    // 300 siblings sit between the first child and its own children
    const cases = [
      ["And", and(eq(len(xs), 1n), eq(n, w32(999)))],
      ["Every", every(xs, eq(x, w32(999)))],
    ] as const;
    for (const [label, first] of cases) {
      const permission = await storeCondition({
        shape,
        rule: or(first, ...isOneTo300),
      });
      // The first child passes
      assert.equal(
        await evaluate(permission, call(fn, [999n, [999n]])),
        Status.Ok,
        `${label}: first`,
      );
      // Only the last child passes
      assert.equal(
        await evaluate(permission, call(fn, [300n, [1n]])),
        Status.Ok,
        `${label}: last`,
      );
      assert.equal(
        await evaluate(permission, call(fn, [301n, [1n]])),
        Status.OrViolation,
        `${label}: none`,
      );
    }
  });

  it("WithinRatio with 4, 6, and 10 operands evaluates as written, and rules after it are read at the right offset", async () => {
    const adapter = await viem.deployContract("MockPricingParameterized");
    await adapter.write.setPrice(["0xaa", 2n * 10n ** 18n]);

    const a = capture();
    const b = capture();
    const c = capture();
    const tailWord = capture();
    const shape = calldata(
      tuple(
        word({ as: a }),
        word({ as: b }),
        word({ as: c }),
        word({ as: tailWord }),
      ),
    );
    const permission = await storeCondition({
      shape,
      rule: and(
        withinRatio(a, b, { minBps: 9000, maxBps: 11000 }),
        withinRatio(a, c, {
          minBps: 9000,
          maxBps: 11000,
          refDecimals: 6,
          relDecimals: 18,
        }),
        withinRatio(a, c, {
          minBps: 19000,
          maxBps: 21000,
          refDecimals: 6,
          relDecimals: 18,
          relAdapter: adapter.address,
          relParams: "0xaa",
        }),
        eq(tailWord, w32(99)),
      ),
    });

    const fn = "function fn(uint256,uint256,uint256,uint256)";
    // a = 1000 (6 dec), b = 1000 (100% of a), c = 1000e12 (100% unpriced, 200% with rel price 2e18)
    assert.equal(
      await evaluate(
        permission,
        call(fn, [1000n, 1000n, 1000n * 10n ** 12n, 99n]),
      ),
      Status.Ok,
    );
    // Trailing rule fails -> proves offset after 4, 6, and 10 operand WithinRatio rules is right
    assert.equal(
      await evaluate(
        permission,
        call(fn, [1000n, 1000n, 1000n * 10n ** 12n, 100n]),
      ),
      Status.NotEqual,
    );
    // 10-operand rule fails when rel exceeds maxBps
    assert.equal(
      await evaluate(
        permission,
        call(fn, [1000n, 1000n, 1100n * 10n ** 12n, 99n]),
      ),
      Status.RatioAboveMax,
    );
  });

  it("WithinAllowance with 2, 4, and 6 operands evaluates as written, and rules after it are read at the right offset", async () => {
    const adapter = await viem.deployContract("MockPricingParameterized");
    await adapter.write.setPrice(["0xbb", 2n * 10n ** 18n]);

    const key2 = w32(101);
    const key4 = w32(102);
    const key6 = w32(103);
    await core.write.setAllowance([key2, 1000n]);
    await core.write.setAllowance([key4, 1000n * 10n ** 6n]);
    await core.write.setAllowance([key6, 2000n * 10n ** 6n]);

    const a = capture();
    const b = capture();
    const c = capture();
    const tailWord = capture();
    const shape = calldata(
      tuple(
        word({ as: a }),
        word({ as: b }),
        word({ as: c }),
        word({ as: tailWord }),
      ),
    );
    const permission = await storeCondition({
      shape,
      rule: and(
        withinAllowance(key2, a),
        withinAllowance(key4, b, { balanceDecimals: 6, inputDecimals: 18 }),
        withinAllowance(key6, c, {
          balanceDecimals: 6,
          inputDecimals: 18,
          adapter: adapter.address,
          params: "0xbb",
        }),
        eq(tailWord, w32(77)),
      ),
    });

    const fn = "function fn(uint256,uint256,uint256,uint256)";
    // a = 1000 (<= 1000), b = 1000e18 (-> 1000e6), c = 1000e18 * 2 (-> 2000e6)
    assert.equal(
      await evaluate(
        permission,
        call(fn, [1000n, 1000n * 10n ** 18n, 1000n * 10n ** 18n, 77n]),
      ),
      Status.Ok,
    );
    // Trailing rule fails -> proves offsets after 2, 4, and 6 operand WithinAllowance rules are right
    assert.equal(
      await evaluate(
        permission,
        call(fn, [1000n, 1000n * 10n ** 18n, 1000n * 10n ** 18n, 78n]),
      ),
      Status.NotEqual,
    );
    // 6-operand rule fails when priced amount exceeds allowance
    assert.equal(
      await evaluate(
        permission,
        call(fn, [1000n, 1000n * 10n ** 18n, 1001n * 10n ** 18n, 77n]),
      ),
      Status.AllowanceExceeded,
    );
  });
});
