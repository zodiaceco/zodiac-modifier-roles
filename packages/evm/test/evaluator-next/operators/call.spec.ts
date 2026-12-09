import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  concat,
  encodeFunctionData,
  keccak256,
  pad,
  size,
  toFunctionSelector,
  zeroAddress,
  type Address,
  type Hex,
} from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import {
  and,
  eq,
  every,
  from,
  gt,
  int,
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
  type OperandInput,
} from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { evaluator, core, storeScopeConfig, evaluate, evaluateResult } =
  await setup(connection);

const target = await viem.deployContract("MockCallTarget");
const target2 = await viem.deployContract("MockCallTarget");
const fallbackTarget = await viem.deployContract("MockCallFallback");
const hasher = await viem.deployContract("MockCalldataHasher");

const SEL_CONSTANT = toFunctionSelector("function constantWord()");
const SEL_ECHO_UINT = toFunctionSelector("function echoUint(uint256)");
const SEL_ECHO_INT = toFunctionSelector("function echoInt(int256)");
const SEL_ECHO_ADDRESS = toFunctionSelector("function echoAddress(address)");
const SEL_ECHO_BYTES = toFunctionSelector("function echoBytes(bytes)");
const SEL_ECHO_TWO_BYTES = toFunctionSelector(
  "function echoTwoBytes(bytes,bytes)",
);
const SEL_ECHO_MIXED = toFunctionSelector(
  "function echoMixed(uint256,bytes,int256,bytes,address)",
);
const SEL_ECHO_FIVE = toFunctionSelector(
  "function echoFiveSources(uint256,uint256,address,address,uint256)",
);
const SEL_MULTI_WORDS = toFunctionSelector(
  "function multiWords(uint256,uint256,uint256)",
);
const SEL_RETURN_DYNAMIC = toFunctionSelector("function returnDynamic(bytes)");
const SEL_IS_EVEN = toFunctionSelector("function isEven(uint256)");
const SEL_LOOKUP = toFunctionSelector("function lookup(uint256)");
const SEL_RETURN_RAW = toFunctionSelector("function returnRawBytes(bytes)");
const SEL_RETURN_INDEXED = toFunctionSelector(
  "function returnIndexedWords(uint256)",
);
const SEL_ALWAYS_REVERTS = toFunctionSelector("function alwaysReverts()");
const SEL_WRITE_STATE = toFunctionSelector("function writeState(uint256)");
const SEL_ECHO_OR_BURN = toFunctionSelector(
  "function echoOrBurnGas(uint256,uint256)",
);

const FN_UINT = "function fn(uint256)";
const FN_INT = "function fn(int256)";
const FN_BYTES = "function fn(bytes)";
const FN_TWO_BYTES = "function fn(bytes,bytes)";
const FN_ADDR = "function fn(address)";

let keySeq = 1n;
const nextKey = (): Hex => w32(keySeq++);

describe("Operator - Call", () => {
  after(async () => {
    await connection.close();
  });

  describe("raw calldata (2 operands)", () => {
    it("sends literal calldata as-is and the child reads the return word", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          call("function echoUint(uint256)", [777n]),
          eq(uint(ret(0)), 777n),
        ),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);

      const failConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          call("function echoUint(uint256)", [777n]),
          eq(uint(ret(0)), 778n),
        ),
      });
      assert.equal(await evaluate(failConfig, "0x"), Status.NotEqual);
    });

    it("a no-argument call is a 4-byte calldata literal", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(target.address, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
    });

    it("forwards a captured Buffer as the calldata", async () => {
      const innerData = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: innerData }))),
        rule: staticcall(target.address, innerData, eq(uint(ret(0)), 123n)),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(FN_BYTES, [call("function echoUint(uint256)", [123n])]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(FN_BYTES, [call("function echoUint(uint256)", [124n])]),
        ),
        Status.NotEqual,
      );
    });

    it("empty calldata reaches the fallback", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          fallbackTarget.address,
          "0x",
          eq(uint(ret(0)), 0xfa11bac0n),
        ),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
    });

    it("an uncaptured calldata operand is Malformed", async () => {
      const live = capture();
      const dead = capture();
      const scopeConfig = await storeScopeConfig({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
          buffer({ leadingBytes: 4 }, tuple(word(), buffer({ as: dead }))),
        ),
        rule: staticcall(target.address, dead, eq(uint(ret(0)), 42n)),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_UINT, [1n])),
        Status.Malformed,
      );
    });
  });

  describe("encoded arguments (selector + args)", () => {
    it("a Uint argument is one static word", async () => {
      const x = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: x }))),
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint(x)],
          eq(uint(ret(0)), uint(x)),
        ),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_UINT, [999n])),
        Status.Ok,
      );
    });

    it("a short Uint literal is zero-extended into its word", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint("0xff")],
          eq(uint(ret(0)), 255n),
        ),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
    });

    it("an Int argument is sign-extended into its word", async () => {
      const shortNeg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_INT,
          [int("0xff")],
          eq(int(ret(0)), -1n),
        ),
      });
      assert.equal(await evaluate(shortNeg, "0x"), Status.Ok);

      const x = capture();
      const fullNeg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: x }))),
        rule: staticcall(
          target.address,
          SEL_ECHO_INT,
          [int(x)],
          eq(int(ret(0)), -500n),
        ),
      });
      assert.equal(await evaluate(fullNeg, call(FN_INT, [-500n])), Status.Ok);
      assert.equal(
        await evaluate(fullNeg, call(FN_INT, [500n])),
        Status.NotEqual,
      );
    });

    it("a Raw argument is a dynamic bytes, with offset, length and padding", async () => {
      const payload = "0xdeadbeef01" as Hex;
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_BYTES,
          [raw(payload)],
          and(eq(ret(0), keccak256(payload)), eq(uint(ret(1)), 5n)),
        ),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
    });

    it("an empty Raw argument encodes as empty bytes", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_BYTES,
          [raw("0x")],
          and(eq(ret(0), keccak256("0x")), eq(uint(ret(1)), 0n)),
        ),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
    });

    it("a Raw argument of 32 and of 33 bytes pads to the next word", async () => {
      const b32 = `0x${"ab".repeat(32)}` as Hex;
      const b33 = `0x${"cd".repeat(33)}` as Hex;

      const cfg32 = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_BYTES,
          [raw(b32)],
          and(eq(ret(0), keccak256(b32)), eq(uint(ret(1)), 32n)),
        ),
      });
      assert.equal(await evaluate(cfg32, "0x"), Status.Ok);

      const cfg33 = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_BYTES,
          [raw(b33)],
          and(eq(ret(0), keccak256(b33)), eq(uint(ret(1)), 33n)),
        ),
      });
      assert.equal(await evaluate(cfg33, "0x"), Status.Ok);
    });

    it("two Raw arguments get back-to-back tails", async () => {
      const a = capture();
      const b = capture();
      const first = "0x112233" as Hex;
      const second = `0x${"44".repeat(33)}` as Hex;
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: a }), buffer({ as: b }))),
        rule: staticcall(
          target.address,
          SEL_ECHO_TWO_BYTES,
          [raw(a), raw(b)],
          and(
            eq(ret(0), keccak256(first)),
            eq(uint(ret(1)), 3n),
            eq(ret(2), keccak256(second)),
            eq(uint(ret(3)), 33n),
          ),
        ),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_TWO_BYTES, [first, second])),
        Status.Ok,
      );
    });

    it("static and dynamic arguments mix in any order", async () => {
      const b1 = "0xabcdef" as Hex;
      const b2 = `0x${"77".repeat(40)}` as Hex;
      const addr: Address = "0x000000000000000000000000000000000000beef";

      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_MIXED,
          [uint(123n), raw(b1), int(-7n), raw(b2), uint(addr)],
          and(
            eq(uint(ret(0)), 123n),
            eq(ret(1), keccak256(b1)),
            eq(int(ret(2)), -7n),
            eq(ret(3), keccak256(b2)),
            eq(uint(ret(4)), uint(addr)),
          ),
        ),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
    });

    it("the calldata sent is byte-identical to the canonical ABI encoding", async () => {
      const b3 = "0x112233" as Hex;
      const b5 = "0xdeadbeef01" as Hex;
      const b32 = `0x${"ab".repeat(32)}` as Hex;
      const b33 = `0x${"cd".repeat(33)}` as Hex;
      const b40 = `0x${"77".repeat(40)}` as Hex;
      const addr: Address = "0x000000000000000000000000000000000000beef";

      // The hasher returns keccak256(msg.data) and msg.data.length, so a
      // missing or dirty padding byte, or a wrong offset, changes the result
      const cases: [string, OperandInput[], unknown[]][] = [
        ["function f(uint256)", [uint("0xff")], [255n]],
        ["function f(int256)", [int("0xff")], [-1n]],
        ["function f(bytes)", [raw("0x")], ["0x"]],
        ["function f(bytes)", [raw(b5)], [b5]],
        ["function f(bytes)", [raw(b32)], [b32]],
        ["function f(bytes)", [raw(b33)], [b33]],
        ["function f(bytes,bytes)", [raw(b3), raw(b33)], [b3, b33]],
        [
          "function f(uint256,bytes,int256,bytes,address)",
          [uint(123n), raw(b3), int(-7n), raw(b40), uint(addr)],
          [123n, b3, -7n, b40, addr],
        ],
      ];

      for (const [signature, args, values] of cases) {
        const expected = call(signature, values);
        const scopeConfig = await storeScopeConfig({
          shape: buffer(),
          rule: staticcall(
            hasher.address,
            toFunctionSelector(signature),
            args,
            and(
              eq(ret(0), keccak256(expected)),
              eq(uint(ret(1)), BigInt(size(expected))),
            ),
          ),
        });
        assert.equal(
          await evaluate(scopeConfig, "0x"),
          Status.Ok,
          `${signature} with ${JSON.stringify(values, (_, v) =>
            typeof v === "bigint" ? v.toString() : v,
          )}`,
        );
      }
    });

    it("a Raw Word capture is sent as 32 bytes of dynamic data, not as a static word", async () => {
      const w = capture();
      const expected = w32(0x123456);
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: w }))),
        rule: staticcall(
          target.address,
          SEL_ECHO_BYTES,
          [raw(w)],
          and(eq(ret(0), keccak256(expected)), eq(uint(ret(1)), 32n)),
        ),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_UINT, [0x123456n])),
        Status.Ok,
      );
    });

    it("takes arguments from Capture, Literal, From, To and Value", async () => {
      const currentAvatar = await core.read.avatar();
      const dest: Address = "0x000000000000000000000000000000000000cafe";
      const cap = capture();

      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: cap }))),
        rule: staticcall(
          target.address,
          SEL_ECHO_FIVE,
          [uint(cap), uint(99n), uint(from), uint(to), uint(value)],
          and(
            eq(uint(ret(0)), 11n),
            eq(uint(ret(1)), 99n),
            eq(ret(2), from),
            eq(ret(3), to),
            eq(uint(ret(4)), 555n),
          ),
        ),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_UINT, [11n]), {
          to: dest,
          value: 555n,
        }),
        Status.Ok,
      );
      // Confirm From matched avatar and To matched dest explicitly
      const verifyExact = await storeScopeConfig({
        shape: calldata(tuple(word({ as: cap }))),
        rule: staticcall(
          target.address,
          SEL_ECHO_FIVE,
          [uint(cap), uint(99n), uint(from), uint(to), uint(value)],
          and(
            eq(ret(2), pad(currentAvatar, { size: 32 })),
            eq(ret(3), pad(dest, { size: 32 })),
          ),
        ),
      });
      assert.equal(
        await evaluate(verifyExact, call(FN_UINT, [11n]), {
          to: dest,
          value: 555n,
        }),
        Status.Ok,
      );
    });

    it("a sliced capture is a narrowed argument", async () => {
      const buf = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(
          buf,
          2,
          4,
          staticcall(
            target.address,
            SEL_ECHO_UINT,
            [uint(buf)],
            eq(uint(ret(0)), 0xbeefn),
          ),
        ),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_BYTES, ["0x1122beef3344"])),
        Status.Ok,
      );
    });

    it("a Uint or Int argument outside 1..32 bytes is Malformed", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));

      const uintCfg = await storeScopeConfig({
        shape,
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint(buf)],
          eq(uint(ret(0)), 0n),
        ),
      });
      assert.equal(
        await evaluate(uintCfg, call(FN_BYTES, ["0x"])),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(uintCfg, call(FN_BYTES, [`0x${"01".repeat(33)}`])),
        Status.Malformed,
      );

      const intCfg = await storeScopeConfig({
        shape,
        rule: staticcall(
          target.address,
          SEL_ECHO_INT,
          [int(buf)],
          eq(int(ret(0)), 0n),
        ),
      });
      assert.equal(
        await evaluate(intCfg, call(FN_BYTES, ["0x"])),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(intCfg, call(FN_BYTES, [`0x${"01".repeat(33)}`])),
        Status.Malformed,
      );
    });

    it("an uncaptured argument is Malformed", async () => {
      const live = capture();
      const dead = capture();
      const scopeConfig = await storeScopeConfig({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
          buffer({ leadingBytes: 4 }, tuple(word(), word({ as: dead }))),
        ),
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint(dead)],
          eq(uint(ret(0)), 0n),
        ),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_UINT, [1n])),
        Status.Malformed,
      );
    });
  });

  describe("selector", () => {
    it("a 4-byte selector sliced from calldata", async () => {
      const packed = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: packed }))),
        rule: slice(
          packed,
          0,
          4,
          staticcall(
            target.address,
            packed,
            [uint(999n)],
            eq(uint(ret(0)), 999n),
          ),
        ),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(FN_BYTES, [concat([SEL_ECHO_UINT, "0x1122"])]),
        ),
        Status.Ok,
      );
      // A selector the target does not have
      assert.equal(
        await evaluate(scopeConfig, call(FN_BYTES, ["0xdeadbeef1122"])),
        Status.CallReverted,
      );
    });

    it("Malformed when a Literal selector is not exactly 4 bytes", async () => {
      const selectors: Hex[] = [
        "0x",
        SEL_ECHO_UINT.slice(0, 8) as Hex,
        concat([SEL_ECHO_UINT, "0x00"]),
      ];
      for (const selector of selectors) {
        const scopeConfig = await storeScopeConfig({
          shape: buffer(),
          rule: staticcall(
            target.address,
            selector,
            [uint(999n)],
            eq(uint(ret(0)), 999n),
          ),
        });
        assert.equal(await evaluate(scopeConfig, "0x"), Status.Malformed);
      }
    });

    it("Malformed when a captured selector is not exactly 4 bytes", async () => {
      const selector = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: selector }))),
        rule: staticcall(
          target.address,
          selector,
          [uint(999n)],
          eq(uint(ret(0)), 999n),
        ),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_BYTES, [SEL_ECHO_UINT])),
        Status.Ok,
      );
      for (const bytes of [
        "0x",
        SEL_ECHO_UINT.slice(0, 8) as Hex,
        concat([SEL_ECHO_UINT, "0x00"]),
      ]) {
        assert.equal(
          await evaluate(scopeConfig, call(FN_BYTES, [bytes])),
          Status.Malformed,
        );
      }
    });

    it("Malformed when the selector is a 32-byte word (To)", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          to,
          [uint(999n)],
          eq(uint(ret(0)), 999n),
        ),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Malformed);
    });
  });

  describe("target", () => {
    it("a 20-byte Uint literal", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(target.address, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
    });

    it("a captured address word", async () => {
      const addr = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: addr }))),
        rule: staticcall(addr, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_ADDR, [target.address])),
        Status.Ok,
      );
    });

    it("Malformed when a captured word has dirty upper bytes (never its low 20 bytes)", async () => {
      const addr = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: addr }))),
        rule: staticcall(addr, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      // One bit above the address, and a full dirty prefix
      for (const prefix of [1n, 0xdeadbeefn]) {
        const dirty = (prefix << 160n) | BigInt(target.address);
        assert.equal(
          await evaluate(scopeConfig, call(FN_UINT, [dirty])),
          Status.Malformed,
        );
      }
      assert.equal(
        await evaluate(scopeConfig, call(FN_UINT, [BigInt(target.address)])),
        Status.Ok,
      );
    });

    it("a 20-byte address sliced from a packed buffer", async () => {
      const packed = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: packed }))),
        rule: slice(
          packed,
          4,
          24,
          staticcall(packed, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
        ),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(FN_BYTES, [concat(["0x11223344", target.address, "0x5566"])]),
        ),
        Status.Ok,
      );
    });

    it("To: calls the destination of the transaction", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(to, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      assert.equal(
        await evaluate(scopeConfig, "0x", { to: target.address }),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, "0x", { to: fallbackTarget.address }),
        Status.NotEqual,
      );
    });

    it("From: calls the avatar", async () => {
      const originalAvatar = await core.read.avatar();
      const scopeConfig = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(from, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      try {
        await core.write.setAvatar([target.address]);
        assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
      } finally {
        await core.write.setAvatar([originalAvatar]);
      }
    });

    it("a Uint target is 1..32 bytes, else Malformed", async () => {
      const targets: [Hex, Status][] = [
        // The address, zero-extended to a full word
        [pad(target.address, { size: 32 }), Status.Ok],
        // 33 bytes, and no bytes at all
        [concat(["0x00", pad(target.address, { size: 32 })]), Status.Malformed],
        ["0x", Status.Malformed],
      ];
      for (const [literal, expected] of targets) {
        const scopeConfig = await storeScopeConfig({
          shape: buffer(),
          rule: staticcall(uint(literal), SEL_CONSTANT, eq(uint(ret(0)), 42n)),
        });
        assert.equal(await evaluate(scopeConfig, "0x"), expected);
      }
    });

    it("an uncaptured target is Malformed", async () => {
      const live = capture();
      const dead = capture();
      const scopeConfig = await storeScopeConfig({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
          buffer({ leadingBytes: 4 }, tuple(word(), word({ as: dead }))),
        ),
        rule: staticcall(dead, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      assert.equal(
        await evaluate(scopeConfig, call(FN_UINT, [1n])),
        Status.Malformed,
      );
    });
  });

  describe("call failures", () => {
    it("CallNotAContract for an EOA and for the zero address", async () => {
      const eoa: Address = "0x000000000000000000000000000000000000dead";
      const eoaCfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(eoa, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      assert.equal(await evaluate(eoaCfg, "0x"), Status.CallNotAContract);

      const zeroCfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(zeroAddress, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
      });
      assert.equal(await evaluate(zeroCfg, "0x"), Status.CallNotAContract);
    });

    it("CallNotAContract for a precompile", async () => {
      const identityPrecompile: Address =
        "0x0000000000000000000000000000000000000004";
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(identityPrecompile, w32(1), eq(uint(ret(0)), 1n)),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.CallNotAContract);
    });

    it("CallReverted when the function reverts", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ALWAYS_REVERTS,
          eq(uint(ret(0)), 0n),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.CallReverted);
    });

    it("CallReverted when the selector is unknown and there is no fallback", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(target.address, "0x12345678", eq(uint(ret(0)), 0n)),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.CallReverted);
    });

    it("CallReverted when the function writes state", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_WRITE_STATE,
          [uint(99n)],
          eq(uint(ret(0)), 99n),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.CallReverted);
    });

    it("CallInvalidResult when nothing is returned", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_RETURN_RAW,
          [raw("0x")],
          eq(uint(ret(0)), 0n),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.CallInvalidResult);
    });

    it("CallInvalidResult when the return is not whole words (31 and 33 bytes)", async () => {
      const cfg31 = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_RETURN_RAW,
          [raw(`0x${"aa".repeat(31)}`)],
          eq(uint(ret(0)), 0n),
        ),
      });
      assert.equal(await evaluate(cfg31, "0x"), Status.CallInvalidResult);

      const cfg33 = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_RETURN_RAW,
          [raw(`0x${"bb".repeat(33)}`)],
          eq(uint(ret(0)), 0n),
        ),
      });
      assert.equal(await evaluate(cfg33, "0x"), Status.CallInvalidResult);
    });

    it("the child does not run when the call fails", async () => {
      // Child would fail with AllowanceExceeded or NotEqual if evaluated
      const key = nextKey();
      await core.write.setAllowance([key, 0n, 1n]);

      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ALWAYS_REVERTS,
          withinAllowance(key, 100n),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.CallReverted);

      const invalidCfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_RETURN_RAW,
          [raw("0x")],
          eq(ret(0), w32(0)),
        ),
      });
      assert.equal(await evaluate(invalidCfg, "0x"), Status.CallInvalidResult);
    });

    it("a failing Call inside an Or lets the next branch pass", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: or(
          staticcall(target.address, SEL_ALWAYS_REVERTS, eq(uint(ret(0)), 0n)),
          staticcall(target.address, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });
  });

  describe("return data", () => {
    it("one word", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint(314159n)],
          eq(uint(ret(0)), 314159n),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });

    it("several words, each read by its index", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_MULTI_WORDS,
          [uint(10n), uint(20n), uint(30n)],
          and(
            eq(uint(ret(0)), 10n),
            eq(uint(ret(1)), 20n),
            eq(uint(ret(2)), 30n),
          ),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });

    it("a dynamic return is read as its offset, length and data words", async () => {
      const payload = "0xdeadbeef" as Hex;
      const paddedPayload = `0xdeadbeef${"00".repeat(28)}` as Hex;
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_RETURN_DYNAMIC,
          [raw(payload)],
          and(
            eq(uint(ret(0)), 32n),
            eq(uint(ret(1)), 4n),
            eq(ret(2), paddedPayload),
          ),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });

    it("a bool return compares against 0 and 1", async () => {
      const x = capture();
      const expectTrue = await storeScopeConfig({
        shape: calldata(tuple(word({ as: x }))),
        rule: staticcall(
          target.address,
          SEL_IS_EVEN,
          [uint(x)],
          eq(uint(ret(0)), 1n),
        ),
      });
      assert.equal(await evaluate(expectTrue, call(FN_UINT, [4n])), Status.Ok);
      assert.equal(
        await evaluate(expectTrue, call(FN_UINT, [5n])),
        Status.NotEqual,
      );

      const expectFalse = await storeScopeConfig({
        shape: calldata(tuple(word({ as: x }))),
        rule: staticcall(
          target.address,
          SEL_IS_EVEN,
          [uint(x)],
          eq(uint(ret(0)), 0n),
        ),
      });
      assert.equal(await evaluate(expectFalse, call(FN_UINT, [5n])), Status.Ok);
      assert.equal(
        await evaluate(expectFalse, call(FN_UINT, [4n])),
        Status.NotEqual,
      );
    });

    it("reads word 255 from a 256-word return", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_RETURN_INDEXED,
          [uint(256n)],
          and(eq(uint(ret(0)), 1n), eq(uint(ret(255)), 256n)),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });
  });

  describe("scope", () => {
    it("two Calls in an And each read their own return", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: and(
          staticcall(
            target.address,
            SEL_ECHO_UINT,
            [uint(11n)],
            eq(uint(ret(0)), 11n),
          ),
          staticcall(
            target.address,
            SEL_ECHO_UINT,
            [uint(22n)],
            eq(uint(ret(0)), 22n),
          ),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });

    it("nested: the inner Call's operands read the outer return (both target and argument)", async () => {
      await target.write.setLookup([7n, target2.address, 555n]);

      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_LOOKUP,
          [uint(7n)],
          staticcall(
            ret(0),
            SEL_ECHO_UINT,
            [uint(ret(1))],
            eq(uint(ret(0)), 555n),
          ),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });

    it("nested: the inner child reads the inner return, not the outer", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint(100n)],
          staticcall(
            target.address,
            SEL_ECHO_UINT,
            [uint(200n)],
            eq(uint(ret(0)), 100n),
          ),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.NotEqual);
    });

    it("nested: an index only the outer return has is Malformed in the inner child", async () => {
      // Control: word 2 of the outer return is readable in the outer child
      const outerOnly = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_MULTI_WORDS,
          [uint(10n), uint(20n), uint(30n)],
          eq(uint(ret(2)), 30n),
        ),
      });
      assert.equal(await evaluate(outerOnly, "0x"), Status.Ok);

      // The inner Call returns one word, which replaces the outer three
      const nested = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_MULTI_WORDS,
          [uint(10n), uint(20n), uint(30n)],
          staticcall(
            target.address,
            SEL_ECHO_UINT,
            [uint(1n)],
            eq(uint(ret(2)), 30n),
          ),
        ),
      });
      assert.equal(await evaluate(nested, "0x"), Status.Malformed);
    });

    it("nested: after the inner Call, a sibling reads the outer return again", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_MULTI_WORDS,
          [uint(10n), uint(20n), uint(30n)],
          and(
            staticcall(
              target.address,
              SEL_ECHO_UINT,
              [uint(999n)],
              eq(uint(ret(0)), 999n),
            ),
            eq(uint(ret(0)), 10n),
            eq(uint(ret(2)), 30n),
          ),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });

    it("nested: a failing inner Call inside an Or leaves the outer return intact", async () => {
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint(77n)],
          or(
            staticcall(
              target.address,
              SEL_ALWAYS_REVERTS,
              eq(uint(ret(0)), 0n),
            ),
            eq(uint(ret(0)), 77n),
          ),
        ),
      });
      assert.equal(await evaluate(cfg, "0x"), Status.Ok);
    });

    it("the child still reads calldata captures", async () => {
      const x = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: x }))),
        rule: staticcall(
          target.address,
          SEL_CONSTANT,
          and(eq(uint(ret(0)), 42n), gt(uint(x), uint(ret(0)))),
        ),
      });
      assert.equal(await evaluate(cfg, call(FN_UINT, [43n])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(FN_UINT, [42n])),
        Status.NotGreaterThan,
      );
    });

    it("a Slice inside the child is undone once the Call returns", async () => {
      const buf = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: and(
          staticcall(
            target.address,
            SEL_CONSTANT,
            slice(buf, 0, 2, eq(buf, "0xaabb")),
          ),
          eq(buf, "0xaabbccdd"),
        ),
      });
      assert.equal(
        await evaluate(cfg, call(FN_BYTES, ["0xaabbccdd"])),
        Status.Ok,
      );
    });

    it("a Call under a Slice sends the narrowed capture", async () => {
      const buf = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: and(
          slice(
            buf,
            1,
            3,
            staticcall(
              target.address,
              SEL_ECHO_BYTES,
              [raw(buf)],
              and(eq(ret(0), keccak256("0xbbcc")), eq(uint(ret(1)), 2n)),
            ),
          ),
          eq(buf, "0xaabbccdd"),
        ),
      });
      assert.equal(
        await evaluate(cfg, call(FN_BYTES, ["0xaabbccdd"])),
        Status.Ok,
      );
    });
  });

  describe("inside Some / Every", () => {
    it("Every over a Call: one call per element, with the element as argument", async () => {
      const xs = capture();
      const x = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
        rule: every(
          xs,
          staticcall(
            target.address,
            SEL_IS_EVEN,
            [uint(x)],
            eq(uint(ret(0)), 1n),
          ),
        ),
      });
      const fn = "function fn(uint256[])";
      assert.equal(await evaluate(cfg, call(fn, [[2n, 4n, 6n]])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(fn, [[2n, 5n, 6n]])),
        Status.NotEqual,
      );
      assert.equal(await evaluate(cfg, call(fn, [[]])), Status.Ok);
    });

    it("Call over an Every: one call, each element compared to its return", async () => {
      const xs = capture();
      const x = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
        rule: staticcall(
          target.address,
          SEL_CONSTANT,
          every(xs, gt(uint(x), uint(ret(0)))),
        ),
      });
      const fn = "function fn(uint256[])";
      assert.equal(await evaluate(cfg, call(fn, [[43n, 100n]])), Status.Ok);
      assert.equal(
        await evaluate(cfg, call(fn, [[43n, 42n]])),
        Status.NotGreaterThan,
      );
    });

    it("Some stops calling at the first matching element", async () => {
      const xs = capture();
      const x = capture();
      const burns = capture();
      const burn = capture();

      const cfg = await storeScopeConfig({
        shape: calldata(
          tuple(
            array({ as: xs }, word({ as: x })),
            array({ as: burns }, word({ as: burn })),
          ),
        ),
        rule: some(
          [xs, burns],
          staticcall(
            target.address,
            SEL_ECHO_OR_BURN,
            [uint(x), uint(burn)],
            eq(uint(ret(0)), 7n),
          ),
        ),
      });

      const fn = "function fn(uint256[],uint256[])";
      const publicClient = await viem.getPublicClient();
      const gasOf = (data: Hex) =>
        publicClient.estimateGas({
          to: core.address,
          data: encodeFunctionData({
            abi: core.abi,
            functionName: "evaluate",
            args: [
              evaluator.address,
              BigInt(cfg),
              zeroAddress,
              0n,
              data,
              0,
              [],
            ],
          }),
        });

      // Element 0 matches. Element 1 would burn gas if it were called
      const stopsBeforeBurn = call(fn, [
        [7n, 8n],
        [0n, 400n],
      ]);
      // Same, with nothing to burn on element 1
      const stopsBeforeCheap = call(fn, [
        [7n, 8n],
        [0n, 0n],
      ]);
      // Element 0 misses and burns. Element 1 matches
      const burnsThenMatches = call(fn, [
        [8n, 7n],
        [400n, 0n],
      ]);

      assert.equal(await evaluate(cfg, stopsBeforeBurn), Status.Ok);
      assert.equal(await evaluate(cfg, stopsBeforeCheap), Status.Ok);
      assert.equal(await evaluate(cfg, burnsThenMatches), Status.Ok);

      const beforeBurn = await gasOf(stopsBeforeBurn);
      const beforeCheap = await gasOf(stopsBeforeCheap);
      const afterBurn = await gasOf(burnsThenMatches);

      // The burn is expensive when its element is called
      assert.ok(afterBurn - beforeBurn > 20_000n);
      // And costs nothing when Some has already stopped: what is left is the
      // calldata cost of the two non-zero bytes of 400
      assert.ok(beforeBurn - beforeCheap < 1_000n);
    });

    it("a failing call on one element does not end Some", async () => {
      const targets = capture();
      const t = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(array({ as: targets }, word({ as: t })))),
        rule: some(targets, staticcall(t, SEL_CONSTANT, eq(uint(ret(0)), 42n))),
      });
      const fn = "function fn(address[])";
      // CallNotAContract on element 0, then a match on element 1
      assert.equal(
        await evaluate(cfg, call(fn, [[zeroAddress, target.address]])),
        Status.Ok,
      );
      // No element matches: the calls' own statuses are not reported
      assert.equal(
        await evaluate(cfg, call(fn, [[zeroAddress, zeroAddress]])),
        Status.SomeViolation,
      );
    });
  });

  describe("consumptions", () => {
    it("passes the child's consumptions out", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 1000n, 5n]);

      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: staticcall(
          target.address,
          SEL_ECHO_UINT,
          [uint(250n)],
          withinAllowance(key, ret(0)),
        ),
      });
      const res = await evaluateResult(cfg, "0x");
      assert.equal(res.status, Status.Ok);
      assert.deepEqual(res.consumptions, [
        { allowanceKey: key, balance: 1000n, consumed: 250n },
      ]);
    });

    it("forwards incoming consumptions into the child and accumulates them", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 100n, 7n]);

      const amount = capture();
      const cfg = await storeScopeConfig({
        shape: calldata(tuple(word({ as: amount }))),
        rule: and(
          withinAllowance(key, 60n),
          staticcall(
            target.address,
            SEL_ECHO_UINT,
            [uint(amount)],
            withinAllowance(key, ret(0)),
          ),
        ),
      });

      const ok = await evaluateResult(cfg, call(FN_UINT, [40n]));
      assert.equal(ok.status, Status.Ok);
      assert.deepEqual(ok.consumptions, [
        { allowanceKey: key, balance: 100n, consumed: 100n },
      ]);

      const exceeded = await evaluateResult(cfg, call(FN_UINT, [41n]));
      assert.equal(exceeded.status, Status.AllowanceExceeded);
      assert.deepEqual(exceeded.consumptions, []);
    });

    it("a failing call returns the incoming list untouched", async () => {
      const key1 = nextKey();
      const key2 = nextKey();
      await core.write.setAllowance([key1, 500n, 1n]);
      await core.write.setAllowance([key2, 500n, 2n]);

      const incoming = [{ allowanceKey: key1, balance: 500n, consumed: 100n }];
      // Failing Call inside Or; second branch passes and preserves incoming list
      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: or(
          staticcall(
            target.address,
            SEL_ALWAYS_REVERTS,
            withinAllowance(key2, 50n),
          ),
          staticcall(target.address, SEL_CONSTANT, eq(uint(ret(0)), 42n)),
        ),
      });
      const res = await evaluateResult(cfg, "0x", { consumptions: incoming });
      assert.equal(res.status, Status.Ok);
      assert.deepEqual(res.consumptions, incoming);
    });

    it("a failing child after consuming inside a Call discards the consumption", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 100n, 3n]);

      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: or(
          staticcall(
            target.address,
            SEL_ECHO_UINT,
            [uint(80n)],
            and(withinAllowance(key, ret(0)), eq(uint(ret(0)), 999n)),
          ),
          withinAllowance(key, 90n),
        ),
      });
      // First branch calls successfully, consumes 80, then fails eq -> must roll back so fallback consumes 90
      const res = await evaluateResult(cfg, "0x");
      assert.equal(res.status, Status.Ok);
      assert.deepEqual(res.consumptions, [
        { allowanceKey: key, balance: 100n, consumed: 90n },
      ]);
    });

    it("a failing Call after an allowance check in an And discards the consumption", async () => {
      const key = nextKey();
      await core.write.setAllowance([key, 100n, 4n]);

      const cfg = await storeScopeConfig({
        shape: buffer(),
        rule: or(
          and(
            withinAllowance(key, 80n),
            staticcall(
              target.address,
              SEL_ALWAYS_REVERTS,
              eq(uint(ret(0)), 0n),
            ),
          ),
          withinAllowance(key, 90n),
        ),
      });
      const res = await evaluateResult(cfg, "0x");
      assert.equal(res.status, Status.Ok);
      assert.deepEqual(res.consumptions, [
        { allowanceKey: key, balance: 100n, consumed: 90n },
      ]);
    });
  });
});
