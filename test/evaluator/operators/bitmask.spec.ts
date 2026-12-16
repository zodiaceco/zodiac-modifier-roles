import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, toFunctionSelector } from "viem";
import type { Address, Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import {
  and,
  avatar,
  bitmask,
  etherValue,
  every,
  or,
  ret,
  slice,
  some,
  staticcall,
  uint,
} from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { viem } = connection;
const { core, storeScopeConfig, evaluate } = await setup(connection);

describe("Operator - Bitmask", () => {
  after(async () => {
    await connection.close();
  });

  describe("single-word and sub-word", () => {
    it("passes when (value & mask) == expected and fails with BitmaskViolation otherwise", async () => {
      const buf = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(buf, "0xffff", "0xaabb"),
      });
      const fn = "function fn(bytes)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xaabb"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xaacc"])),
        Status.BitmaskViolation,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x00bb"])),
        Status.BitmaskViolation,
      );
    });

    it("ignores bits outside the mask on sub-word lengths", async () => {
      const buf = capture();
      // High nibble must be 0xa; low nibble is unmasked
      const oneByte = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(buf, "0xf0", "0xa0"),
      });
      const fn = "function fn(bytes)";

      assert.equal(await evaluate(oneByte, call(fn, ["0xa0"])), Status.Ok);
      assert.equal(await evaluate(oneByte, call(fn, ["0xab"])), Status.Ok);
      assert.equal(await evaluate(oneByte, call(fn, ["0xaf"])), Status.Ok);
      assert.equal(
        await evaluate(oneByte, call(fn, ["0xbb"])),
        Status.BitmaskViolation,
      );

      // 17-byte sub-word check
      const seventeen = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(
          buf,
          `0x${"f0".repeat(17)}` as Hex,
          `0x${"a0".repeat(17)}` as Hex,
        ),
      });
      assert.equal(
        await evaluate(seventeen, call(fn, [`0x${"af".repeat(17)}`])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(seventeen, call(fn, [`0x${"af".repeat(16)}bf`])),
        Status.BitmaskViolation,
      );
    });

    it("fails when expected has bits set outside mask", async () => {
      const buf = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(buf, "0xf0", "0xaf"),
      });
      const fn = "function fn(bytes)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xaf"])),
        Status.BitmaskViolation,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xa0"])),
        Status.BitmaskViolation,
      );
    });

    it("handles all-zero mask (passes for zero expected, fails for non-zero expected)", async () => {
      const buf = capture();
      const fn = "function fn(bytes)";

      const zeroExp = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(buf, "0x0000", "0x0000"),
      });
      assert.equal(await evaluate(zeroExp, call(fn, ["0xffff"])), Status.Ok);
      assert.equal(await evaluate(zeroExp, call(fn, ["0x1234"])), Status.Ok);

      const nonZeroExp = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(buf, "0x0000", "0x0001"),
      });
      assert.equal(
        await evaluate(nonZeroExp, call(fn, ["0x0001"])),
        Status.BitmaskViolation,
      );
    });

    it("masks a full 32-byte Word", async () => {
      const w = capture();
      // Check top byte == 0xab and bottom byte == 0x05, ignore the middle 30 bytes
      const mask = `0xff${"00".repeat(30)}0f` as Hex;
      const expected = `0xab${"00".repeat(30)}05` as Hex;
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: w }))),
        rule: bitmask(w, mask, expected),
      });
      const fn = "function fn(bytes32)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, [`0xab${"de".repeat(30)}f5`])),
        Status.Ok,
      );
      // Wrong top byte
      assert.equal(
        await evaluate(scopeConfig, call(fn, [`0xac${"de".repeat(30)}f5`])),
        Status.BitmaskViolation,
      );
      // Wrong bottom nibble
      assert.equal(
        await evaluate(scopeConfig, call(fn, [`0xab${"de".repeat(30)}f6`])),
        Status.BitmaskViolation,
      );
    });
  });

  describe("slice boundaries", () => {
    async function checkSlice(length: number) {
      const value = capture();
      const mask = capture();
      const expected = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(
          tuple(
            buffer({ as: value }),
            buffer({ as: mask }),
            buffer({ as: expected }),
          ),
        ),
        rule: slice(
          value,
          32,
          -32,
          slice(
            mask,
            32,
            -32,
            slice(expected, 32, -32, bitmask(value, mask, expected)),
          ),
        ),
      });

      // Every byte before and after the slices fails the mask check:
      // (0xcc & 0x0f) != 0xff and (0xbb & 0x33) != 0xee.
      const check = (payload: string) =>
        evaluate(
          scopeConfig,
          call("function fn(bytes,bytes,bytes)", [
            `0x${"cc".repeat(32)}${payload}${"bb".repeat(32)}`,
            `0x${"0f".repeat(32)}${"f0".repeat(length)}${"33".repeat(32)}`,
            `0x${"ff".repeat(32)}${"a0".repeat(length)}${"ee".repeat(32)}`,
          ]),
        );

      assert.equal(await check("ab".repeat(length)), Status.Ok);
      const rest = "ab".repeat(length - 1);
      assert.equal(await check(`ff${rest}`), Status.BitmaskViolation);
      assert.equal(await check(`${rest}ff`), Status.BitmaskViolation);
    }

    it("ignores surrounding bytes for a 10-byte slice shorter than one word", () =>
      checkSlice(10));

    it("ignores surrounding bytes for a 40-byte slice with overlapping reads", () =>
      checkSlice(40));
  });

  describe("multi-word", () => {
    it("checks 33-byte payload crossing a word boundary", async () => {
      const buf = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(
          buf,
          `0x${"ff".repeat(33)}` as Hex,
          `0x${"ab".repeat(33)}` as Hex,
        ),
      });
      const fn = "function fn(bytes)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, [`0x${"ab".repeat(33)}`])),
        Status.Ok,
      );
      // Mismatch on the 33rd byte
      assert.equal(
        await evaluate(scopeConfig, call(fn, [`0x${"ab".repeat(32)}ac`])),
        Status.BitmaskViolation,
      );
      // 32 bytes instead of 33 -> length mismatch
      assert.equal(
        await evaluate(scopeConfig, call(fn, [`0x${"ab".repeat(32)}`])),
        Status.Malformed,
      );
    });

    it("checks 64-byte and 65-byte payloads", async () => {
      const buf = capture();
      const fn = "function fn(bytes)";

      const sixtyFour = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(
          buf,
          `0x${"ff".repeat(64)}` as Hex,
          `0x${"ab".repeat(64)}` as Hex,
        ),
      });
      assert.equal(
        await evaluate(sixtyFour, call(fn, [`0x${"ab".repeat(64)}`])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(sixtyFour, call(fn, [`0xcd${"ab".repeat(63)}`])),
        Status.BitmaskViolation,
      );
      assert.equal(
        await evaluate(sixtyFour, call(fn, [`0x${"ab".repeat(63)}cd`])),
        Status.BitmaskViolation,
      );

      const sixtyFive = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(
          buf,
          `0x${"ff".repeat(64)}f0` as Hex,
          `0x${"ab".repeat(64)}c0` as Hex,
        ),
      });
      assert.equal(
        await evaluate(sixtyFive, call(fn, [`0x${"ab".repeat(64)}cf`])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(sixtyFive, call(fn, [`0x${"ab".repeat(64)}df`])),
        Status.BitmaskViolation,
      );
    });
  });

  describe("with Slice (replaces shift)", () => {
    it("masks a shifted window inside a Buffer via Slice", async () => {
      const buf = capture();
      // Replaces shift=3, mask=0xffff, expected=0xaabb
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(buf, 3, 5, bitmask(buf, "0xffff", "0xaabb")),
      });
      const fn = "function fn(bytes)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x000000aabb"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x112233aabb4455"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x000000ccdd"])),
        Status.BitmaskViolation,
      );
      // Shorter than end=5 -> Slice returns Malformed
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x000000aa"])),
        Status.Malformed,
      );
    });

    it("masks a prefix of a longer Buffer via Slice(0, n)", async () => {
      const buf = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(buf, 0, 1, bitmask(buf, "0xf0", "0xa0")),
      });
      const fn = "function fn(bytes)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xab7777"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xaf8888888888"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0xbb"])),
        Status.BitmaskViolation,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x"])),
        Status.Malformed,
      );
    });

    it("masks a negative-indexed suffix of a Word", async () => {
      const w = capture();
      // Check low byte (last byte of 32-byte word) has bit 0 set and bit 1 clear
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: w }))),
        rule: slice(w, -1, bitmask(w, "0x03", "0x01")),
      });
      const fn = "function fn(uint256)";

      assert.equal(await evaluate(scopeConfig, call(fn, [0x01n])), Status.Ok);
      assert.equal(await evaluate(scopeConfig, call(fn, [0xfdn])), Status.Ok);
      assert.equal(
        await evaluate(scopeConfig, call(fn, [0x02n])),
        Status.BitmaskViolation,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [0x03n])),
        Status.BitmaskViolation,
      );
    });

    it("masks at a dynamic capture offset via Slice", async () => {
      const start = capture();
      const end = capture();
      const buf = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(
          tuple(word({ as: start }), word({ as: end }), buffer({ as: buf })),
        ),
        rule: slice(buf, start, end, bitmask(buf, "0xff", "0xcd")),
      });
      const fn = "function fn(uint256,uint256,bytes)";

      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [5n, 6n, "0x0000000000cd4444444444"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [5n, 6n, "0x0000000000ab"])),
        Status.BitmaskViolation,
      );
      // Dynamic range of 2 bytes doesn't match 1-byte mask -> Malformed
      assert.equal(
        await evaluate(scopeConfig, call(fn, [5n, 7n, "0x0000000000cd44"])),
        Status.Malformed,
      );
    });

    it("slices captured mask and expected, including nested slices on value and mask", async () => {
      const val = capture();
      const maskBuf = capture();
      const expBuf = capture();
      const fn = "function fn(bytes,bytes,bytes)";

      // Narrow captured mask only
      const maskSliced = await storeScopeConfig({
        shape: calldata(
          tuple(buffer({ as: val }), buffer({ as: maskBuf }), buffer()),
        ),
        rule: slice(maskBuf, 1, 3, bitmask(val, maskBuf, "0xa0b0")),
      });
      assert.equal(
        await evaluate(maskSliced, call(fn, ["0xafbf", "0x00f0f099", "0x"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(maskSliced, call(fn, ["0xafcf", "0x00f0f099", "0x"])),
        Status.BitmaskViolation,
      );

      // Narrow captured expected only
      const expSliced = await storeScopeConfig({
        shape: calldata(
          tuple(buffer({ as: val }), buffer(), buffer({ as: expBuf })),
        ),
        rule: slice(expBuf, 2, 4, bitmask(val, "0xf0f0", expBuf)),
      });
      assert.equal(
        await evaluate(expSliced, call(fn, ["0xafbf", "0x", "0x1122a0b099"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(expSliced, call(fn, ["0xafcf", "0x", "0x1122a0b099"])),
        Status.BitmaskViolation,
      );

      // Nested slices narrowing value, mask, and expected together
      const nested = await storeScopeConfig({
        shape: calldata(
          tuple(
            buffer({ as: val }),
            buffer({ as: maskBuf }),
            buffer({ as: expBuf }),
          ),
        ),
        rule: slice(
          val,
          2,
          4,
          slice(
            maskBuf,
            1,
            3,
            slice(expBuf, 0, 2, bitmask(val, maskBuf, expBuf)),
          ),
        ),
      });
      assert.equal(
        await evaluate(
          nested,
          call(fn, ["0x1122afbf33", "0x99f0f088", "0xa0b077"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          nested,
          call(fn, ["0x1122afcf33", "0x99f0f088", "0xa0b077"]),
        ),
        Status.BitmaskViolation,
      );
    });

    it("returns Malformed on a zero-length Slice inside Bitmask", async () => {
      const buf = capture();
      const fn = "function fn(bytes)";

      // Slice(2, 2) succeeds on a 4-byte buffer, leaving Bitmask's empty check to reject
      const emptyLiterals = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(buf, 2, 2, bitmask(buf, "0x", "0x")),
      });
      assert.equal(
        await evaluate(emptyLiterals, call(fn, ["0x11223344"])),
        Status.Malformed,
      );

      const nonEmptyMask = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(buf, 2, 2, bitmask(buf, "0xff", "0xaa")),
      });
      assert.equal(
        await evaluate(nonEmptyMask, call(fn, ["0x11223344"])),
        Status.Malformed,
      );
    });

    it("restores the capture after a sliced Bitmask", async () => {
      const buf = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: and(
          slice(buf, 1, 3, bitmask(buf, "0xffff", "0xaabb")),
          bitmask(buf, "0xff0000ff", "0x11000022"),
        ),
      });
      const fn = "function fn(bytes)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x11aabb22"])),
        Status.Ok,
      );
      // Inner slice passes, outer full-buffer check fails on byte 0
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x99aabb22"])),
        Status.BitmaskViolation,
      );
      // Inner slice fails
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x11ccbb22"])),
        Status.BitmaskViolation,
      );
    });

    it("composes Slice and Bitmask per element inside Every and Some", async () => {
      const words = capture();
      const w = capture();
      const everyWord = await storeScopeConfig({
        shape: calldata(tuple(array({ as: words }, word({ as: w })))),
        rule: every(words, slice(w, -1, bitmask(w, "0x03", "0x01"))),
      });
      const fnWords = "function fn(uint256[])";

      assert.equal(
        await evaluate(everyWord, call(fnWords, [[0x01n, 0x105n, 0xfdn]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(everyWord, call(fnWords, [[0x01n, 0x02n]])),
        Status.BitmaskViolation,
      );

      const bufs = capture();
      const b = capture();
      const someBuf = await storeScopeConfig({
        shape: calldata(tuple(array({ as: bufs }, buffer({ as: b })))),
        rule: some(bufs, slice(b, 1, 3, bitmask(b, "0xffff", "0xaabb"))),
      });
      const fnBufs = "function fn(bytes[])";

      assert.equal(
        await evaluate(someBuf, call(fnBufs, [["0x001122", "0xffaabbcc"]])),
        Status.Ok,
      );
      // First element too short for Slice(1, 3) (Malformed), second matches
      assert.equal(
        await evaluate(someBuf, call(fnBufs, [["0xaa", "0xffaabbcc"]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(someBuf, call(fnBufs, [["0x001122", "0x003344"]])),
        Status.SomeViolation,
      );
    });
  });

  describe("length mismatches and malformed inputs", () => {
    it("returns Malformed when operand lengths differ or are empty", async () => {
      const buf = capture();
      const fn = "function fn(bytes)";

      const twoBytes = await storeScopeConfig({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: bitmask(buf, "0xffff", "0xaabb"),
      });
      assert.equal(
        await evaluate(twoBytes, call(fn, ["0xaa"])),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(twoBytes, call(fn, ["0xaabbcc"])),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(twoBytes, call(fn, ["0x"])),
        Status.Malformed,
      );

      // Captured operands: all empty or mismatched mask vs expected lengths -> Malformed
      const v = capture();
      const m = capture();
      const e = capture();
      const dynamic = await storeScopeConfig({
        shape: calldata(
          tuple(buffer({ as: v }), buffer({ as: m }), buffer({ as: e })),
        ),
        rule: bitmask(v, m, e),
      });
      const fn3 = "function fn(bytes,bytes,bytes)";
      assert.equal(
        await evaluate(dynamic, call(fn3, ["0x", "0x", "0x"])),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(dynamic, call(fn3, ["0xaabb", "0xffff", "0xaa"])),
        Status.Malformed,
      );
    });

    it("returns Malformed on a zero capture in any operand position and lets Or fall through", async () => {
      const a = capture();
      const b = capture();
      const shape = calldata(
        tuple(
          buffer(
            buffer({ leadingBytes: 0 }, tuple(word({ as: a }))),
            buffer({ leadingBytes: 0 }, tuple(word(), word({ as: b }))),
          ),
        ),
      );
      const fn = "function fn(bytes)";

      // Only branch b matches (64 bytes), so `a` is zero capture
      const payload = concat([w32(1), w32(0x142)]);

      for (const rule of [
        bitmask(a, 0xffn, 0x42n),
        bitmask(0x142n, a, 0x42n),
        bitmask(0x142n, 0xffn, a),
      ]) {
        const sc = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(sc, call(fn, [payload])), Status.Malformed);
      }

      // Or falls through from zero capture `a` to matching branch `b`
      const fallback = await storeScopeConfig({
        shape,
        rule: or(bitmask(a, 0xffn, 0x42n), bitmask(b, 0xffn, 0x42n)),
      });
      assert.equal(await evaluate(fallback, call(fn, [payload])), Status.Ok);
    });
  });

  describe("operand sources and composition", () => {
    it("supports Avatar as expected when masking an address packed in a Word", async () => {
      const packed = capture();
      const addrMask = `0x${"00".repeat(12)}${"ff".repeat(20)}` as Hex;
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: packed }))),
        rule: bitmask(packed, addrMask, avatar),
      });
      const fn = "function fn(bytes32)";

      const currentAvatar = (await core.read.avatar()) as Address;
      const avatarHex = currentAvatar.slice(2);
      const withFlags = `0xdeadbeef0011223344556677${avatarHex}` as Hex;
      const otherAddr = `0xdeadbeef0011223344556677${"00".repeat(19)}bb` as Hex;

      assert.equal(
        await evaluate(scopeConfig, call(fn, [withFlags])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [otherAddr])),
        Status.BitmaskViolation,
      );
    });

    it("supports EtherValue as value", async () => {
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word())),
        // Require bit 0 of msg.value to be 0 (even wei amount)
        rule: bitmask(etherValue, 1, 0),
      });
      const fn = "function fn(uint256)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, [0n]), { value: 100n }),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [0n]), { value: 101n }),
        Status.BitmaskViolation,
      );
    });

    it("supports Capture operands for mask and expected", async () => {
      const val = capture();
      const mask = capture();
      const exp = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(
          tuple(word({ as: val }), word({ as: mask }), word({ as: exp })),
        ),
        rule: bitmask(val, mask, exp),
      });
      const fn = "function fn(uint256,uint256,uint256)";

      assert.equal(
        await evaluate(scopeConfig, call(fn, [0b1101n, 0b0101n, 0b0101n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [0b1101n, 0b0111n, 0b0111n])),
        Status.BitmaskViolation,
      );
    });

    it("composes with And, Or, Some, and Every", async () => {
      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, word({ as: item }))));
      const fn = "function fn(uint256[])";

      // Every element has bit 0 set, and some element has bit 1 set
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(
          every(items, bitmask(item, 0b01n, 0b01n)),
          some(items, bitmask(item, 0b10n, 0b10n)),
        ),
      });

      assert.equal(
        await evaluate(scopeConfig, call(fn, [[0b01n, 0b11n, 0b101n]])),
        Status.Ok,
      );
      // Second element misses bit 0 -> BitmaskViolation from Every
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[0b01n, 0b10n]])),
        Status.BitmaskViolation,
      );
      // All have bit 0, none have bit 1 -> SomeViolation
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[0b01n, 0b101n]])),
        Status.SomeViolation,
      );
    });

    it("masks a return word against a literal", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const selEchoUint = toFunctionSelector("function echoUint(uint256)");
      const x = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(word({ as: x }))),
        rule: staticcall(
          target.address,
          selEchoUint,
          [uint(x)],
          bitmask(ret(0), 0x0fn, 0x0an),
        ),
      });
      const fn = "function fn(uint256)";
      assert.equal(
        await evaluate(scopeConfig, call(fn, [0xfaen])),
        Status.BitmaskViolation,
      );
      assert.equal(await evaluate(scopeConfig, call(fn, [0xfan])), Status.Ok);
    });
  });
});
