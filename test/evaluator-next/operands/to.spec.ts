import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, zeroAddress, type Address } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { eq, every, from, slice, to, uint } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { core, storeScopeConfig, evaluate } = await setup(connection);

const DEST_A: Address = "0x0000000000000000000000000000000000001111";
const DEST_B: Address = "0x0000000000000000000000000000000000002222";

describe("Operands - To", () => {
  after(async () => {
    await connection.close();
  });

  const addr = capture();
  const singleAddr = calldata(tuple(word({ as: addr })));
  const fn = "function fn(address)";

  it("eq(capture, to) passes when the word is the destination", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: singleAddr,
      rule: eq(addr, to),
    });
    assert.equal(
      await evaluate(scopeConfig, call(fn, [DEST_A]), { to: DEST_A }),
      Status.Ok,
    );
  });

  it("eq(capture, to) fails as NotEqual for another address", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: singleAddr,
      rule: eq(addr, to),
    });
    assert.equal(
      await evaluate(scopeConfig, call(fn, [DEST_B]), { to: DEST_A }),
      Status.NotEqual,
    );
  });

  it("eq(to, capture) with to on the left", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: singleAddr,
      rule: eq(to, addr),
    });
    assert.equal(
      await evaluate(scopeConfig, call(fn, [DEST_A]), { to: DEST_A }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, [DEST_B]), { to: DEST_A }),
      Status.NotEqual,
    );
  });

  it("fails as NotEqual when the upper 12 bytes of the word are dirty", async () => {
    const dirty = (1n << 160n) | BigInt(DEST_A);
    const scopeConfig = await storeScopeConfig({
      shape: singleAddr,
      rule: eq(addr, to),
    });
    assert.equal(
      await evaluate(scopeConfig, call("function fn(uint256)", [dirty]), {
        to: DEST_A,
      }),
      Status.NotEqual,
    );
  });

  it("a 20-byte address sliced from a packed buffer passes with Interpretation.Uint", async () => {
    const rawBuf = capture();
    const shape = calldata(tuple(buffer({ as: rawBuf })));

    const rawScope = await storeScopeConfig({
      shape,
      rule: slice(rawBuf, 4, 24, eq(rawBuf, to)),
    });
    assert.equal(
      await evaluate(
        rawScope,
        call("function fn(bytes)", [concat(["0x11223344", DEST_A, "0x5566"])]),
        { to: DEST_A },
      ),
      Status.NotEqual,
    );

    const uintScope = await storeScopeConfig({
      shape,
      rule: slice(rawBuf, 4, 24, eq(uint(rawBuf), uint(to))),
    });
    assert.equal(
      await evaluate(
        uintScope,
        call("function fn(bytes)", [concat(["0x11223344", DEST_A, "0x5566"])]),
        { to: DEST_A },
      ),
      Status.Ok,
    );
    assert.equal(
      await evaluate(
        uintScope,
        call("function fn(bytes)", [concat(["0x11223344", DEST_B, "0x5566"])]),
        { to: DEST_A },
      ),
      Status.NotEqual,
    );
  });

  it("eq(to, from) compares the destination with the avatar", async () => {
    const currentAvatar = await core.read.avatar();
    const scopeConfig = await storeScopeConfig({
      shape: buffer(),
      rule: eq(to, from),
    });
    assert.equal(
      await evaluate(scopeConfig, "0x", { to: currentAvatar }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, "0x", { to: DEST_A }),
      Status.NotEqual,
    );
  });

  it("handles zeroAddress as the destination", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: singleAddr,
      rule: eq(addr, to),
    });
    assert.equal(
      await evaluate(scopeConfig, call(fn, [zeroAddress]), { to: zeroAddress }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, [DEST_A]), { to: zeroAddress }),
      Status.NotEqual,
    );
  });

  it("follows the destination of each evaluation under one scopeConfig", async () => {
    const scopeConfig = await storeScopeConfig({
      shape: singleAddr,
      rule: eq(addr, to),
    });
    assert.equal(
      await evaluate(scopeConfig, call(fn, [DEST_A]), { to: DEST_A }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, [DEST_B]), { to: DEST_B }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(fn, [DEST_A]), { to: DEST_B }),
      Status.NotEqual,
    );
  });

  it("is the same on every iteration of Every", async () => {
    const addrs = capture();
    const item = capture();
    const scopeConfig = await storeScopeConfig({
      shape: calldata(tuple(array({ as: addrs }, word({ as: item })))),
      rule: every(addrs, eq(item, to)),
    });
    const arrFn = "function fn(address[])";
    assert.equal(
      await evaluate(scopeConfig, call(arrFn, [[DEST_A, DEST_A]]), {
        to: DEST_A,
      }),
      Status.Ok,
    );
    assert.equal(
      await evaluate(scopeConfig, call(arrFn, [[DEST_A, DEST_B]]), {
        to: DEST_A,
      }),
      Status.NotEqual,
    );
    assert.equal(
      await evaluate(scopeConfig, call(arrFn, [[]]), { to: DEST_A }),
      Status.Ok,
    );
  });

  it("fails as Malformed against a zero capture", async () => {
    const live = capture();
    const dead = capture();
    const scopeConfig = await storeScopeConfig({
      shape: buffer(
        buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
        buffer({ leadingBytes: 4 }, tuple(word(), word({ as: dead }))),
      ),
      rule: eq(dead, to),
    });
    assert.equal(
      await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)]), {
        to: DEST_A,
      }),
      Status.Malformed,
    );
  });
});
