import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, pad, zeroAddress } from "viem";
import type { Address } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { avatar, eq, every, slice, uint } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { evaluator, core, storePermission, evaluate } = await setup(connection);

const OTHER_ADDRESS: Address = "0x000000000000000000000000000000000000bbbb";
const NEW_AVATAR: Address = "0x000000000000000000000000000000000000cccc";

describe("Operands - Avatar", () => {
  after(async () => {
    await connection.close();
  });

  const addr = capture();
  const singleAddr = calldata(tuple(word({ as: addr })));
  const fn = "function fn(address)";

  it("eq(capture, avatar) passes when the word is the avatar", async () => {
    const current = await core.read.avatar();
    const permission = await storePermission({
      shape: singleAddr,
      rule: eq(addr, avatar),
    });
    assert.equal(await evaluate(permission, call(fn, [current])), Status.Ok);
  });

  it("eq(capture, avatar) fails as NotEqual for another address", async () => {
    const permission = await storePermission({
      shape: singleAddr,
      rule: eq(addr, avatar),
    });
    assert.equal(
      await evaluate(permission, call(fn, [OTHER_ADDRESS])),
      Status.NotEqual,
    );
  });

  it("fails as NotEqual when the upper 12 bytes of the word are dirty", async () => {
    const current = await core.read.avatar();
    const dirty = (1n << 160n) | BigInt(current);
    const permission = await storePermission({
      shape: singleAddr,
      rule: eq(addr, avatar),
    });
    assert.equal(
      await evaluate(permission, call("function fn(uint256)", [dirty])),
      Status.NotEqual,
    );
  });

  it("eq(avatar, capture) with the avatar on the left", async () => {
    const current = await core.read.avatar();
    const permission = await storePermission({
      shape: singleAddr,
      rule: eq(avatar, addr),
    });
    assert.equal(await evaluate(permission, call(fn, [current])), Status.Ok);
    assert.equal(
      await evaluate(permission, call(fn, [OTHER_ADDRESS])),
      Status.NotEqual,
    );
  });

  it("matches an address inside a normal tuple", async () => {
    const current = await core.read.avatar();
    const recipient = capture();
    const shape = calldata(
      tuple(tuple(word(), word({ as: recipient }), buffer())),
    );
    const permission = await storePermission({
      shape,
      rule: eq(recipient, avatar),
    });
    const tupleFn = "function fn((uint256,address,bytes))";
    assert.equal(
      await evaluate(permission, call(tupleFn, [[1n, current, "0xdeadbeef"]])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(
        permission,
        call(tupleFn, [[1n, OTHER_ADDRESS, "0xdeadbeef"]]),
      ),
      Status.NotEqual,
    );
  });

  it("fails as NotEqual against a 20-byte buffer holding the avatar", async () => {
    const current = await core.read.avatar();
    const raw = capture();
    const permission = await storePermission({
      shape: calldata(tuple(buffer({ as: raw }))),
      rule: eq(raw, avatar),
    });
    assert.equal(
      await evaluate(permission, call("function fn(bytes)", [current])),
      Status.NotEqual,
    );
  });

  it("a 20-byte address sliced from a packed buffer fails raw eq, and passes with Interpretation.Uint", async () => {
    const current = await core.read.avatar();
    const raw = capture();
    const shape = calldata(tuple(buffer({ as: raw })));
    const rawPermission = await storePermission({
      shape,
      rule: slice(raw, 4, 24, eq(raw, avatar)),
    });
    assert.equal(
      await evaluate(
        rawPermission,
        call("function fn(bytes)", [concat(["0x11223344", current, "0x5566"])]),
      ),
      Status.NotEqual,
    );

    const uintPermission = await storePermission({
      shape,
      rule: slice(raw, 4, 24, eq(uint(raw), uint(avatar))),
    });
    const avatarLeftPermission = await storePermission({
      shape,
      rule: slice(raw, 4, 24, eq(uint(avatar), uint(raw))),
    });
    for (const permission of [uintPermission, avatarLeftPermission]) {
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes)", [
            concat(["0x11223344", current, "0x5566"]),
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes)", [
            concat(["0x11223344", OTHER_ADDRESS, "0x5566"]),
          ]),
        ),
        Status.NotEqual,
      );
    }
  });

  it("a 32-byte slice holding the left-padded avatar passes", async () => {
    const current = await core.read.avatar();
    const raw = capture();
    const permission = await storePermission({
      shape: calldata(tuple(buffer({ as: raw }))),
      rule: slice(raw, 4, 36, eq(raw, avatar)),
    });
    assert.equal(
      await evaluate(
        permission,
        call("function fn(bytes)", [
          concat(["0x11223344", pad(current, { size: 32 }), "0x5566"]),
        ]),
      ),
      Status.Ok,
    );
    assert.equal(
      await evaluate(
        permission,
        call("function fn(bytes)", [
          concat(["0x11223344", pad(OTHER_ADDRESS, { size: 32 }), "0x5566"]),
        ]),
      ),
      Status.NotEqual,
    );
  });

  it("fails as Malformed against a zero capture", async () => {
    const live = capture();
    const dead = capture();
    const shape = buffer(
      buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
      buffer({ leadingBytes: 4 }, tuple(word(), word({ as: dead }))),
    );
    const permission = await storePermission({
      shape,
      rule: eq(dead, avatar),
    });
    assert.equal(
      await evaluate(permission, concat(["0xaabbccdd", w32(7)])),
      Status.Malformed,
    );
  });

  it("every(recipients, eq(recipient, avatar)) checks each element", async () => {
    const current = await core.read.avatar();
    const recipients = capture();
    const recipient = capture();
    const permission = await storePermission({
      shape: calldata(
        tuple(array({ as: recipients }, word({ as: recipient }))),
      ),
      rule: every(recipients, eq(recipient, avatar)),
    });
    const arrFn = "function fn(address[])";
    assert.equal(
      await evaluate(permission, call(arrFn, [[current, current]])),
      Status.Ok,
    );
    assert.equal(
      await evaluate(permission, call(arrFn, [[current, OTHER_ADDRESS]])),
      Status.NotEqual,
    );
    assert.equal(await evaluate(permission, call(arrFn, [[]])), Status.Ok);
  });

  it("handles zeroAddress as avatar and follows avatar changes on Core", async () => {
    const original = await core.read.avatar();
    const permission = await storePermission({
      shape: singleAddr,
      rule: eq(addr, avatar),
    });
    try {
      await core.write.setAvatar([NEW_AVATAR]);
      assert.equal(
        await evaluate(permission, call(fn, [original])),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(permission, call(fn, [NEW_AVATAR])),
        Status.Ok,
      );

      await core.write.setAvatar([zeroAddress]);
      assert.equal(
        await evaluate(permission, call(fn, [zeroAddress])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call(fn, [NEW_AVATAR])),
        Status.NotEqual,
      );
    } finally {
      await core.write.setAvatar([original]);
    }
  });

  it("reads the avatar of the calling Core, not a fixed address", async () => {
    const otherCore = await viem.deployContract("MockCore", [NEW_AVATAR]);
    const permission = await storePermission({
      shape: singleAddr,
      rule: eq(addr, avatar),
    });
    const [okStatus] = await otherCore.read.evaluate([
      evaluator.address,
      permission,
      zeroAddress,
      0n,
      call(fn, [NEW_AVATAR]),
      [],
    ]);
    assert.equal(okStatus, Status.Ok);

    const [failStatus] = await otherCore.read.evaluate([
      evaluator.address,
      permission,
      zeroAddress,
      0n,
      call(fn, [await core.read.avatar()]),
      [],
    ]);
    assert.equal(failStatus, Status.NotEqual);
  });

  it("reverts when Core returns dirty upper bits from avatar()", async () => {
    // The fallback's first word is the hash of the selector, too large for an address.
    const caller = await viem.deployContract("MockCalldataHasher");
    const permission = await storePermission({
      shape: singleAddr,
      rule: eq(addr, avatar),
    });
    await viem.assertions.revert(
      evaluator.read.evaluate(
        [permission, zeroAddress, 0n, call(fn, [OTHER_ADDRESS]), []],
        { account: caller.address },
      ),
    );
  });

  it("a rule with no Avatar operand evaluates from a caller without avatar(), while one with Avatar reverts", async () => {
    const withoutAvatar = await storePermission({
      shape: singleAddr,
      rule: eq(addr, pad(OTHER_ADDRESS)),
    });
    const [status] = await evaluator.read.evaluate([
      withoutAvatar,
      zeroAddress,
      0n,
      call(fn, [OTHER_ADDRESS]),
      [],
    ]);
    assert.equal(status, Status.Ok);

    const withAvatar = await storePermission({
      shape: singleAddr,
      rule: eq(addr, avatar),
    });
    await viem.assertions.revert(
      evaluator.read.evaluate([
        withAvatar,
        zeroAddress,
        0n,
        call(fn, [OTHER_ADDRESS]),
        [],
      ]),
    );
  });
});
