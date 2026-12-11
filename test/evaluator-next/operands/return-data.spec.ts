import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { maxUint256, toFunctionSelector, type Address } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { and, eq, gt, int, lt, or, ret, staticcall, uint } from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { storeScopeConfig, evaluate } = await setup(connection);

const target = await viem.deployContract("MockCallTarget");

const SEL_ECHO_UINT = toFunctionSelector("function echoUint(uint256)");
const SEL_ECHO_INT = toFunctionSelector("function echoInt(int256)");
const SEL_ECHO_ADDRESS = toFunctionSelector("function echoAddress(address)");
const SEL_MULTI_WORDS = toFunctionSelector(
  "function multiWords(uint256,uint256,uint256)",
);

const FN_UINT = "function fn(uint256)";
const FN_BYTES = "function fn(bytes)";

describe("Operands - ReturnData", () => {
  after(async () => {
    await connection.close();
  });

  it("eq(ret(0), literal) passes on the returned word", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(42n)],
        eq(ret(0), w32(42)),
      ),
    });
    assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
  });

  it("eq(ret(0), literal) fails as NotEqual on another word", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(42n)],
        eq(ret(0), w32(43)),
      ),
    });
    assert.equal(await evaluate(scopeConfig, "0x"), Status.NotEqual);
  });

  it("eq(literal, ret(0)) with the return on the right", async () => {
    const okConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(99n)],
        eq(w32(99), ret(0)),
      ),
    });
    assert.equal(await evaluate(okConfig, "0x"), Status.Ok);

    const failConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(99n)],
        eq(w32(100), ret(0)),
      ),
    });
    assert.equal(await evaluate(failConfig, "0x"), Status.NotEqual);
  });

  it("eq(ret(0), capture) compares a return word with a calldata word", async () => {
    const x = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(word({ as: x }))),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(500n)],
        eq(ret(0), x),
      ),
    });
    assert.equal(await evaluate(scopeConfig, call(FN_UINT, [500n])), Status.Ok);
    assert.equal(
      await evaluate(scopeConfig, call(FN_UINT, [501n])),
      Status.NotEqual,
    );
  });

  it("eq(ret(0), ret(1)) compares two return words", async () => {
    const equalCfg = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_MULTI_WORDS,
        [uint(77n), uint(77n), uint(88n)],
        eq(ret(0), ret(1)),
      ),
    });
    assert.equal(await evaluate(equalCfg, "0x"), Status.Ok);

    const diffCfg = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_MULTI_WORDS,
        [uint(77n), uint(77n), uint(88n)],
        eq(ret(0), ret(2)),
      ),
    });
    assert.equal(await evaluate(diffCfg, "0x"), Status.NotEqual);
  });

  it("gt / lt read the word as Uint", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(100n)],
        and(gt(ret(0), 99n), lt(ret(0), 101n)),
      ),
    });
    assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);

    const gtFail = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(100n)],
        gt(ret(0), 100n),
      ),
    });
    assert.equal(await evaluate(gtFail, "0x"), Status.NotGreaterThan);

    const ltFail = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(100n)],
        lt(ret(0), 100n),
      ),
    });
    assert.equal(await evaluate(ltFail, "0x"), Status.NotLessThan);
  });

  it("signed gt / lt read a negative return word as Int", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_INT,
        [int(-50n)],
        and(gt(int(ret(0)), -100n), lt(int(ret(0)), -10n)),
      ),
    });
    assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);

    const failCfg = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_INT,
        [int(-50n)],
        gt(int(ret(0)), 0n),
      ),
    });
    assert.equal(await evaluate(failCfg, "0x"), Status.NotGreaterThan);
  });

  it("a word with the top bit set is large as Uint and negative as Int", async () => {
    const asUint = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(maxUint256)],
        gt(uint(ret(0)), 0n),
      ),
    });
    assert.equal(await evaluate(asUint, "0x"), Status.Ok);

    const asInt = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(maxUint256)],
        gt(int(ret(0)), 0n),
      ),
    });
    assert.equal(await evaluate(asInt, "0x"), Status.NotGreaterThan);
  });

  it("Raw eq against a 20-byte buffer is NotEqual, Uint eq passes", async () => {
    const addr: Address = "0x000000000000000000000000000000000000abcd";
    const buf = capture();
    const shape = calldata(tuple(buffer({ as: buf })));

    const rawCfg = await storeScopeConfig({
      shape,
      rule: staticcall(
        target.address,
        SEL_ECHO_ADDRESS,
        [uint(addr)],
        eq(ret(0), buf),
      ),
    });
    assert.equal(
      await evaluate(rawCfg, call(FN_BYTES, [addr])),
      Status.NotEqual,
    );

    const uintCfg = await storeScopeConfig({
      shape,
      rule: staticcall(
        target.address,
        SEL_ECHO_ADDRESS,
        [uint(addr)],
        eq(uint(ret(0)), uint(buf)),
      ),
    });
    assert.equal(await evaluate(uintCfg, call(FN_BYTES, [addr])), Status.Ok);
  });

  it("ret(n) reads the last word", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_MULTI_WORDS,
        [uint(1n), uint(2n), uint(3n)],
        eq(uint(ret(2)), 3n),
      ),
    });
    assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
  });

  it("an index past the last word is Malformed", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_MULTI_WORDS,
        [uint(1n), uint(2n), uint(3n)],
        eq(uint(ret(3)), 0n),
      ),
    });
    assert.equal(await evaluate(scopeConfig, "0x"), Status.Malformed);
  });

  it("an index past the last word lets an enclosing Or pass on another branch", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: buffer(),
      rule: staticcall(
        target.address,
        SEL_ECHO_UINT,
        [uint(55n)],
        or(eq(uint(ret(1)), 0n), eq(uint(ret(0)), 55n)),
      ),
    });
    assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);
  });
});
