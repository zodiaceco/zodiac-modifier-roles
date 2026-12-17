import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  concat,
  maxInt256,
  maxUint256,
  minInt256,
  toFunctionSelector,
} from "viem";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, encode, setup, w32 } from "../helpers.ts";
import {
  and,
  eq,
  etherValue,
  every,
  gt,
  int,
  len,
  lt,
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
const { storePermission, evaluate } = await setup(connection);

describe("Operator - Slice", () => {
  after(async () => {
    await connection.close();
  });

  describe("Bytes (Buffer, Word)", () => {
    it("slices [start, end) from an opaque Buffer (1B, multi-byte, 32B, >32B)", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      // 1 byte
      const oneByte = await storePermission({
        shape,
        rule: slice(buf, 0, 1, eq(buf, "0xab")),
      });
      assert.equal(
        await evaluate(oneByte, call(fn, ["0xab000000"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(oneByte, call(fn, ["0xcd000000"])),
        Status.NotEqual,
      );

      // Multi-byte at non-zero offset
      const fourBytes = await storePermission({
        shape,
        rule: slice(buf, 4, 8, eq(buf, "0xdeadbeef")),
      });
      assert.equal(
        await evaluate(fourBytes, call(fn, ["0x00000000deadbeef00000000"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(fourBytes, call(fn, ["0x00000000cafebabe00000000"])),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(fourBytes, call(fn, ["0xdeadbeef0000000000000000"])),
        Status.NotEqual,
      );

      // Full 32 bytes
      const word32 = await storePermission({
        shape,
        rule: slice(buf, 2, 34, eq(buf, w32(12345))),
      });
      assert.equal(
        await evaluate(
          word32,
          call(fn, [concat(["0xaaaa", w32(12345), "0xbbbb"])]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          word32,
          call(fn, [concat(["0xaaaa", w32(12346), "0xbbbb"])]),
        ),
        Status.NotEqual,
      );

      // >32 bytes (40 bytes)
      const forty = `0x${"5a".repeat(40)}` as Hex;
      const longSlice = await storePermission({
        shape,
        rule: slice(buf, 1, 41, eq(buf, forty)),
      });
      assert.equal(
        await evaluate(longSlice, call(fn, [concat(["0xff", forty, "0xee"])])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          longSlice,
          call(fn, [concat(["0xff", `0x${"5a".repeat(39)}5b`, "0xee"])]),
        ),
        Status.NotEqual,
      );
    });

    it("slices [start, len) when end is omitted", async () => {
      const buf = capture();
      const permission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(buf, 4, eq(buf, "0xdeadbeef")),
      });
      const fn = "function fn(bytes)";
      assert.equal(
        await evaluate(permission, call(fn, ["0x11223344deadbeef"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call(fn, ["0x11223344deadbeef00"])),
        Status.NotEqual,
      );
    });

    it("slices a Word (packed sub-fields) and a normal Buffer (incl. leadingBytes)", async () => {
      // Packed uint256 word: bytes [24..28) = 0xdeadbeef, bytes [28..32) = 0x00000064
      const packedWord = capture();
      const wordPermission = await storePermission({
        shape: calldata(tuple(word({ as: packedWord }))),
        rule: and(
          slice(packedWord, 24, 28, eq(packedWord, "0xdeadbeef")),
          slice(packedWord, 28, eq(packedWord, "0x00000064")),
        ),
      });
      const wordVal = BigInt(`0x${"00".repeat(24)}deadbeef00000064`);
      assert.equal(
        await evaluate(wordPermission, call("function fn(uint256)", [wordVal])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          wordPermission,
          call("function fn(uint256)", [wordVal + 1n]),
        ),
        Status.NotEqual,
      );

      // Normal Buffer: root calldata (leadingBytes = 4), slice bytes [0..4) for selector
      const root = capture();
      const arg = capture();
      const innerCall = call("function fn(uint256)", [7n]);
      const selector = innerCall.slice(0, 10) as Hex;
      const normalPermission = await storePermission({
        shape: calldata({ as: root }, tuple(word({ as: arg }))),
        rule: and(slice(root, 0, 4, eq(root, selector)), eq(arg, w32(7))),
      });
      assert.equal(await evaluate(normalPermission, innerCall), Status.Ok);
      assert.equal(
        await evaluate(normalPermission, call("function other(uint256)", [7n])),
        Status.NotEqual,
      );
    });

    it("does not bleed into surrounding bytes or ABI padding", async () => {
      const buf = capture();
      const next = capture();
      const shape = calldata(tuple(buffer({ as: buf }), word({ as: next })));
      const fn = "function fn(bytes,uint256)";

      // Slice 2 bytes in the middle of a 6-byte buffer; surrounding 0xff bytes must not affect gt/lt
      const midPermission = await storePermission({
        shape,
        rule: slice(buf, 2, 4, and(gt(buf, 9n), lt(buf, 11n))),
      });
      assert.equal(
        await evaluate(midPermission, call(fn, ["0xffff000affff", maxUint256])),
        Status.Ok,
      );

      // Slice ending right at payload end does not read trailing ABI padding or next param
      const endPermission = await storePermission({
        shape,
        rule: slice(buf, 2, 4, eq(buf, "0x000a")),
      });
      assert.equal(
        await evaluate(endPermission, call(fn, ["0xffff000a", maxUint256])),
        Status.Ok,
      );
    });

    it("feeds 1..32 byte slices into eq / gt / lt with Interpretation.Uint and Interpretation.Int", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      // Unsigned 4-byte eq, gt & lt
      const unsignedPermission = await storePermission({
        shape,
        rule: slice(buf, 1, 5, and(gt(buf, 100n), lt(buf, 200n))),
      });
      assert.equal(
        await evaluate(unsignedPermission, call(fn, ["0xff00000065ff"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(unsignedPermission, call(fn, ["0xff00000064ff"])),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(unsignedPermission, call(fn, ["0xff000000c8ff"])),
        Status.NotLessThan,
      );

      const unsignedEqPermission = await storePermission({
        shape,
        rule: slice(buf, 1, 2, eq(uint(buf), 254n)),
      });
      assert.equal(
        await evaluate(unsignedEqPermission, call(fn, ["0x00fe00"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(unsignedEqPermission, call(fn, ["0x00ff00"])),
        Status.NotEqual,
      );

      // Signed 1-byte slice: 0xfe = -2, 0x01 = +1
      const signedPermission = await storePermission({
        shape,
        rule: slice(buf, 1, 2, and(gt(int(buf), -5n), lt(int(buf), 0n))),
      });
      assert.equal(
        await evaluate(signedPermission, call(fn, ["0x00fe00"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(signedPermission, call(fn, ["0x000100"])),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(signedPermission, call(fn, ["0x00fb00"])),
        Status.NotGreaterThan,
      );

      const signedEqPermission = await storePermission({
        shape,
        rule: slice(buf, 1, 2, eq(int(buf), -2n)),
      });
      assert.equal(
        await evaluate(signedEqPermission, call(fn, ["0x00fe00"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(signedEqPermission, call(fn, ["0x00ff00"])),
        Status.NotEqual,
      );
    });

    it("fails as Malformed when numeric comparisons read a 0-byte or >32-byte slice", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      const zeroLen = await storePermission({
        shape,
        rule: slice(buf, 2, 2, gt(buf, 0n)),
      });
      assert.equal(
        await evaluate(zeroLen, call(fn, ["0x11223344"])),
        Status.Malformed,
      );

      const over32 = await storePermission({
        shape,
        rule: slice(buf, 0, 33, lt(buf, maxUint256)),
      });
      assert.equal(
        await evaluate(over32, call(fn, [`0x${"00".repeat(33)}`])),
        Status.Malformed,
      );

      const signedOver32 = await storePermission({
        shape,
        rule: slice(buf, 0, 33, gt(int(buf), -1n)),
      });
      assert.equal(
        await evaluate(signedOver32, call(fn, [`0x${"00".repeat(33)}`])),
        Status.Malformed,
      );
    });

    it("allows empty byte slices (start == end) for eq(..., '0x')", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      const midEmpty = await storePermission({
        shape,
        rule: slice(buf, 2, 2, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(midEmpty, call(fn, ["0x11223344"])),
        Status.Ok,
      );

      const endEmpty = await storePermission({
        shape,
        rule: slice(buf, 4, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(endEmpty, call(fn, ["0x11223344"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(endEmpty, call(fn, ["0x1122334455"])),
        Status.NotEqual,
      );
    });
  });

  describe("Arrays", () => {
    it("slices a static array (uint256[]) with Every and Some ([start, end) and open tail)", async () => {
      const xs = capture();
      const x = capture();
      const shape = calldata(tuple(array({ as: xs }, word({ as: x }))));
      const fn = "function fn(uint256[])";

      // Open tail [1, len) with Every (replaces ArrayTailMatches)
      const tailEvery = await storePermission({
        shape,
        rule: slice(xs, 1, every(xs, gt(x, 10n))),
      });
      assert.equal(
        await evaluate(tailEvery, call(fn, [[0n, 11n, 20n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(tailEvery, call(fn, [[0n, 11n, 5n]])),
        Status.NotGreaterThan,
      );

      // Middle window [1, 3) with Some (ignores matching values outside [1, 3))
      const midSome = await storePermission({
        shape,
        rule: slice(xs, 1, 3, some(xs, eq(x, w32(99)))),
      });
      assert.equal(
        await evaluate(midSome, call(fn, [[1n, 2n, 99n, 3n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(midSome, call(fn, [[99n, 2n, 3n, 99n]])),
        Status.SomeViolation,
      );
    });

    it("slices a dynamic array (bytes[], (uint256,bytes)[]) keeping relative head offsets valid", async () => {
      // bytes[]
      const bs = capture();
      const b = capture();
      const bytesPermission = await storePermission({
        shape: calldata(tuple(array({ as: bs }, buffer({ as: b })))),
        rule: slice(bs, 1, 3, every(bs, eq(b, "0xdead"))),
      });
      assert.equal(
        await evaluate(
          bytesPermission,
          call("function fn(bytes[])", [["0x11", "0xdead", "0xdead", "0x22"]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          bytesPermission,
          call("function fn(bytes[])", [
            ["0xdead", "0xdead", "0xbeef", "0xdead"],
          ]),
        ),
        Status.NotEqual,
      );

      // (uint256, bytes)[]
      const items = capture();
      const num = capture();
      const data = capture();
      const tuplePermission = await storePermission({
        shape: calldata(
          tuple(
            array(
              { as: items },
              tuple(word({ as: num }), buffer({ as: data })),
            ),
          ),
        ),
        rule: slice(items, 1, every(items, and(gt(num, 5n), eq(data, "0xaa")))),
      });
      const tupleFn = "function fn((uint256,bytes)[])";
      assert.equal(
        await evaluate(
          tuplePermission,
          call(tupleFn, [
            [
              [0n, "0xff"],
              [6n, "0xaa"],
              [9n, "0xaa"],
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          tuplePermission,
          call(tupleFn, [
            [
              [9n, "0xaa"],
              [6n, "0xaa"],
              [6n, "0xbb"],
            ],
          ]),
        ),
        Status.NotEqual,
      );
    });

    it("slices zipped arrays (matching sliced lengths pass; mismatched return ArrayLengthMismatch)", async () => {
      const xs = capture();
      const x = capture();
      const ys = capture();
      const y = capture();
      const shape = calldata(
        tuple(
          array({ as: xs }, word({ as: x })),
          array({ as: ys }, word({ as: y })),
        ),
      );
      const fn = "function fn(uint256[],uint256[])";

      // Slice xs[1:] (len 2) and ys[0:2] (len 2) from arrays of different original lengths
      const permission = await storePermission({
        shape,
        rule: slice(xs, 1, slice(ys, 0, 2, every([xs, ys], eq(x, y)))),
      });
      assert.equal(
        await evaluate(
          permission,
          call(fn, [
            [999n, 10n, 20n],
            [10n, 20n, 888n, 777n],
          ]),
        ),
        Status.Ok,
      );
      // xs[1:] has len 3, ys[0:2] has len 2 -> ArrayLengthMismatch
      assert.equal(
        await evaluate(
          permission,
          call(fn, [
            [999n, 10n, 20n, 30n],
            [10n, 20n, 30n],
          ]),
        ),
        Status.ArrayLengthMismatch,
      );
    });

    it("empty array slice (e.g. slice([a], 1), slice([a], 0, -1)): Every -> Ok, Some -> SomeViolation", async () => {
      const xs = capture();
      const x = capture();
      const shape = calldata(tuple(array({ as: xs }, word({ as: x }))));
      const fn = "function fn(uint256[])";

      const tailEvery = await storePermission({
        shape,
        rule: slice(xs, 1, every(xs, eq(x, w32(999)))),
      });
      assert.equal(await evaluate(tailEvery, call(fn, [[1n]])), Status.Ok);

      const negEndEvery = await storePermission({
        shape,
        rule: slice(xs, 0, -1, every(xs, eq(x, w32(999)))),
      });
      assert.equal(await evaluate(negEndEvery, call(fn, [[1n]])), Status.Ok);

      const tailSome = await storePermission({
        shape,
        rule: slice(xs, 1, some(xs, eq(x, w32(1)))),
      });
      assert.equal(
        await evaluate(tailSome, call(fn, [[1n]])),
        Status.SomeViolation,
      );
    });

    it("slices an inner array inside outer Every / Some (uint256[][], bytes[][])", async () => {
      const outer = capture();
      const inner = capture();
      const elem = capture();

      const uintPermission = await storePermission({
        shape: calldata(
          tuple(array({ as: outer }, array({ as: inner }, word({ as: elem })))),
        ),
        rule: every(outer, slice(inner, 1, every(inner, gt(elem, 10n)))),
      });
      assert.equal(
        await evaluate(
          uintPermission,
          call("function fn(uint256[][])", [
            [
              [0n, 11n, 12n],
              [0n, 20n],
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          uintPermission,
          call("function fn(uint256[][])", [
            [
              [0n, 11n],
              [0n, 5n],
            ],
          ]),
        ),
        Status.NotGreaterThan,
      );

      const bytesPermission = await storePermission({
        shape: calldata(
          tuple(
            array({ as: outer }, array({ as: inner }, buffer({ as: elem }))),
          ),
        ),
        rule: some(outer, slice(inner, -1, every(inner, eq(elem, "0xaa")))),
      });
      assert.equal(
        await evaluate(
          bytesPermission,
          call("function fn(bytes[][])", [
            [
              ["0xbb", "0xcc"],
              ["0xdd", "0xaa"],
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          bytesPermission,
          call("function fn(bytes[][])", [
            [
              ["0xaa", "0xbb"],
              ["0xaa", "0xcc"],
            ],
          ]),
        ),
        Status.SomeViolation,
      );
    });

    it("slices an element capture (Word / Buffer) inside Every / Some", async () => {
      const bs = capture();
      const b = capture();
      const permission = await storePermission({
        shape: calldata(tuple(array({ as: bs }, buffer({ as: b })))),
        rule: every(bs, slice(b, 0, 2, eq(b, "0xabcd"))),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes[])", [["0xabcd01", "0xabcd9999"]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes[])", [["0xabcd01", "0xabce9999"]]),
        ),
        Status.NotEqual,
      );
    });
  });

  describe("Bounds", () => {
    it("accepts the exact edges: (0, len) is the whole capture, (len) and (len, len) are empty", async () => {
      const buf = capture();
      const bufShape = calldata(tuple(buffer({ as: buf })));
      const bufFn = "function fn(bytes)";

      const wholeBuf = await storePermission({
        shape: bufShape,
        rule: slice(buf, 0, 4, eq(buf, "0x11223344")),
      });
      assert.equal(
        await evaluate(wholeBuf, call(bufFn, ["0x11223344"])),
        Status.Ok,
      );

      const emptyAtEnd = await storePermission({
        shape: bufShape,
        rule: and(
          slice(buf, 4, eq(buf, "0x")),
          slice(buf, 4, 4, eq(buf, "0x")),
        ),
      });
      assert.equal(
        await evaluate(emptyAtEnd, call(bufFn, ["0x11223344"])),
        Status.Ok,
      );

      // Empty buffer with (0), (0, 0)
      const emptyBuf = await storePermission({
        shape: bufShape,
        rule: and(
          slice(buf, 0, eq(buf, "0x")),
          slice(buf, 0, 0, eq(buf, "0x")),
        ),
      });
      assert.equal(await evaluate(emptyBuf, call(bufFn, ["0x"])), Status.Ok);

      // Array exact edges: (0, 3) whole, (3) and (3, 3) empty
      const xs = capture();
      const x = capture();
      const arrShape = calldata(tuple(array({ as: xs }, word({ as: x }))));
      const arrFn = "function fn(uint256[])";
      const arrEdges = await storePermission({
        shape: arrShape,
        rule: and(
          slice(xs, 0, 3, every(xs, gt(x, 0n))),
          slice(xs, 3, every(xs, eq(x, w32(999)))),
          slice(xs, 3, 3, every(xs, eq(x, w32(999)))),
        ),
      });
      assert.equal(
        await evaluate(arrEdges, call(arrFn, [[1n, 2n, 3n]])),
        Status.Ok,
      );
    });

    it("resolves negative start, negative end, and both negative on bytes and arrays", async () => {
      const buf = capture();
      const bufPermission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: and(
          slice(buf, -2, eq(buf, "0x5566")),
          slice(buf, 0, -2, eq(buf, "0x11223344")),
          slice(buf, -4, -2, eq(buf, "0x3344")),
        ),
      });
      assert.equal(
        await evaluate(
          bufPermission,
          call("function fn(bytes)", ["0x112233445566"]),
        ),
        Status.Ok,
      );

      const xs = capture();
      const x = capture();
      const arrPermission = await storePermission({
        shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
        rule: and(
          slice(xs, -1, every(xs, eq(x, w32(50)))),
          slice(xs, 0, -1, every(xs, lt(x, 50n))),
          slice(xs, -3, -1, every(xs, gt(x, 20n))),
        ),
      });
      assert.equal(
        await evaluate(
          arrPermission,
          call("function fn(uint256[])", [[10n, 20n, 30n, 40n, 50n]]),
        ),
        Status.Ok,
      );
    });

    it("rejects out-of-bounds positive indices as Malformed (no clamping: slice([], 1), end = len + 1, truncated buffer under lt)", async () => {
      const xs = capture();
      const x = capture();
      const arrShape = calldata(tuple(array({ as: xs }, word({ as: x }))));
      const arrFn = "function fn(uint256[])";

      // slice([], 1) must be Malformed, never vacuous Every Ok
      const emptyTail = await storePermission({
        shape: arrShape,
        rule: slice(xs, 1, every(xs, eq(x, w32(1)))),
      });
      assert.equal(
        await evaluate(emptyTail, call(arrFn, [[]])),
        Status.Malformed,
      );

      // end = len + 1
      const arrEndOver = await storePermission({
        shape: arrShape,
        rule: slice(xs, 0, 4, every(xs, gt(x, 0n))),
      });
      assert.equal(
        await evaluate(arrEndOver, call(arrFn, [[1n, 2n, 3n]])),
        Status.Malformed,
      );

      // Truncated buffer under lt: 5-byte buffer must not clamp [4, 8) to 1 byte and pass lt(1000)
      const buf = capture();
      const truncated = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(buf, 4, 8, lt(buf, 1000n)),
      });
      assert.equal(
        await evaluate(truncated, call("function fn(bytes)", ["0x0000000001"])),
        Status.Malformed,
      );
    });

    it("rejects out-of-bounds negative indices as Malformed (e.g. slice(arr10, 0, -20))", async () => {
      const xs = capture();
      const x = capture();
      const arrShape = calldata(tuple(array({ as: xs }, word({ as: x }))));
      const arrFn = "function fn(uint256[])";
      const ten = [1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n];

      const negEnd = await storePermission({
        shape: arrShape,
        rule: slice(xs, 0, -20, every(xs, eq(x, w32(999)))),
      });
      assert.equal(
        await evaluate(negEnd, call(arrFn, [ten])),
        Status.Malformed,
      );

      const negStart = await storePermission({
        shape: arrShape,
        rule: slice(xs, -11, every(xs, gt(x, 0n))),
      });
      assert.equal(
        await evaluate(negStart, call(arrFn, [ten])),
        Status.Malformed,
      );

      const buf = capture();
      const bufNegStart = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(buf, -5, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(bufNegStart, call("function fn(bytes)", ["0x11223344"])),
        Status.Malformed,
      );
    });

    it("rejects inverted ranges (start > end, positive or negative) as Malformed", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      const posInverted = await storePermission({
        shape,
        rule: slice(buf, 3, 2, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(posInverted, call(fn, ["0x11223344"])),
        Status.Malformed,
      );

      const negInverted = await storePermission({
        shape,
        rule: slice(buf, -1, -3, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(negInverted, call(fn, ["0x11223344"])),
        Status.Malformed,
      );

      const mixedInverted = await storePermission({
        shape,
        rule: slice(buf, 3, -2, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(mixedInverted, call(fn, ["0x11223344"])),
        Status.Malformed,
      );
    });

    it("rejects extreme int256 bounds (minInt256 / maxInt256) as Malformed without reverting", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      const minStart = await storePermission({
        shape,
        rule: slice(buf, minInt256, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(minStart, call(fn, ["0x11223344"])),
        Status.Malformed,
      );

      const minEnd = await storePermission({
        shape,
        rule: slice(buf, 0, minInt256, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(minEnd, call(fn, ["0x11223344"])),
        Status.Malformed,
      );

      const maxEnd = await storePermission({
        shape,
        rule: slice(buf, 0, maxInt256, eq(buf, "0x")),
      });
      assert.equal(
        await evaluate(maxEnd, call(fn, ["0x11223344"])),
        Status.Malformed,
      );
    });

    it("sign-extends short literal bounds (0x05 is 5, 0xff is -1, 0x00ff is 255)", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      // 0x05 -> +5, 0xff -> -1 on 8-byte buffer -> [5, 7)
      const shortNeg = await storePermission({
        shape,
        rule: slice(buf, "0x05", "0xff", eq(buf, "0x6677")),
      });
      assert.equal(
        await evaluate(shortNeg, call(fn, ["0x1122334455667788"])),
        Status.Ok,
      );

      // 0x00ff -> +255 (2 bytes, top bit 0), so [255, 256) on a 256-byte buffer
      const longBuf = `0x${"00".repeat(255)}ab` as Hex;
      const twoBytePos = await storePermission({
        shape,
        rule: slice(buf, "0x00ff", eq(buf, "0xab")),
      });
      assert.equal(await evaluate(twoBytePos, call(fn, [longBuf])), Status.Ok);
    });

    it("a 1-byte Int bound of 0xff counts back one from the end, while Uint 0xff is +255", async () => {
      const buf = capture();
      const shape = calldata(tuple(buffer({ as: buf })));
      const fn = "function fn(bytes)";

      // Int 0xff -> -1 (last byte of a 4-byte buffer)
      const intNeg = await storePermission({
        shape,
        rule: slice(buf, int("0xff"), eq(buf, "0x44")),
      });
      assert.equal(await evaluate(intNeg, call(fn, ["0x11223344"])), Status.Ok);

      // Uint 0xff -> +255 (out of bounds on 4-byte buffer, last byte of 256-byte buffer)
      const uintPos = await storePermission({
        shape,
        rule: slice(buf, uint("0xff"), eq(buf, "0xab")),
      });
      assert.equal(
        await evaluate(uintPos, call(fn, ["0x11223344"])),
        Status.Malformed,
      );
      const longBuf = `0x${"00".repeat(255)}ab` as Hex;
      assert.equal(await evaluate(uintPos, call(fn, [longBuf])), Status.Ok);
    });
  });

  describe("Dynamic bounds (Capture / context operands)", () => {
    it("slices using a Capture for start, for end, and for both (positive & negative)", async () => {
      const buf = capture();
      const startCap = capture();
      const endCap = capture();
      const shape = calldata(
        tuple(
          buffer({ as: buf }),
          word({ as: startCap }),
          word({ as: endCap }),
        ),
      );
      const fn = "function fn(bytes,int256,int256)";

      const bothCaps = await storePermission({
        shape,
        rule: slice(buf, startCap, endCap, eq(buf, "0xdeadbeef")),
      });
      assert.equal(
        await evaluate(bothCaps, call(fn, ["0x0000deadbeef11", 2n, 6n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(bothCaps, call(fn, ["0x0000deadbeef11", -5n, -1n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(bothCaps, call(fn, ["0x0000deadbeef11", 1n, 5n])),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(bothCaps, call(fn, ["0x0000deadbeef11", 0n, 10n])),
        Status.Malformed,
      );

      // Start only (open end)
      const startOnly = await storePermission({
        shape,
        rule: slice(buf, startCap, eq(buf, "0xbeef")),
      });
      assert.equal(
        await evaluate(startOnly, call(fn, ["0xdeadbeef", 2n, 0n])),
        Status.Ok,
      );

      // End only (literal start)
      const endOnly = await storePermission({
        shape,
        rule: slice(buf, 0, endCap, eq(buf, "0xdead")),
      });
      assert.equal(
        await evaluate(endOnly, call(fn, ["0xdeadbeef", 0n, 2n])),
        Status.Ok,
      );
    });

    it("rejects a 32-byte Uint bound with the top bit set as Malformed instead of wrapping negative", async () => {
      const buf = capture();
      const bound = capture();
      const shape = calldata(tuple(buffer({ as: buf }), word({ as: bound })));
      const fn = "function fn(bytes,uint256)";

      const uintBound = await storePermission({
        shape,
        rule: slice(buf, 0, uint(bound), eq(buf, "0x112233")),
      });
      assert.equal(
        await evaluate(uintBound, call(fn, ["0x11223344", maxUint256])),
        Status.Malformed,
      );
    });

    it("reads a captured Int word with the top bit set as negative (maxUint256 is -1)", async () => {
      const buf = capture();
      const bound = capture();
      const permission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }), word({ as: bound }))),
        rule: slice(buf, 0, bound, eq(buf, "0x112233")),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,uint256)", ["0x11223344", maxUint256]),
        ),
        Status.Ok,
      );
    });

    it("sign-extends a short captured bound (1-byte buffer 0xff is -1)", async () => {
      const buf = capture();
      const bound = capture();
      const permission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }), buffer({ as: bound }))),
        rule: slice(buf, bound, eq(buf, "0x44")),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,bytes)", ["0x11223344", "0xff"]),
        ),
        Status.Ok,
      );
    });

    it("uses an element capture as a bound inside Every (per-element length field)", async () => {
      const items = capture();
      const len = capture();
      const data = capture();
      const permission = await storePermission({
        shape: calldata(
          tuple(
            array(
              { as: items },
              tuple(word({ as: len }), buffer({ as: data })),
            ),
          ),
        ),
        rule: every(items, slice(data, 0, len, eq(data, "0xaa"))),
      });
      const fn = "function fn((uint256,bytes)[])";
      assert.equal(
        await evaluate(
          permission,
          call(fn, [
            [
              [1n, "0xaa1122"],
              [1n, "0xaa"],
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call(fn, [
            [
              [1n, "0xaa1122"],
              [2n, "0xaa11"],
            ],
          ]),
        ),
        Status.NotEqual,
      );
      // Per-element bound exceeding element buffer -> Malformed
      assert.equal(
        await evaluate(permission, call(fn, [[[5n, "0xaa"]]])),
        Status.Malformed,
      );
    });

    it("uses etherValue as a bound", async () => {
      const buf = capture();
      const permission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(buf, 0, etherValue, eq(buf, "0xdead")),
      });
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", ["0xdeadbeef"]), {
          value: 2n,
        }),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", ["0xdeadbeef"]), {
          value: 3n,
        }),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", ["0xdeadbeef"]), {
          value: 10n,
        }),
        Status.Malformed,
      );
    });

    it("fails as Malformed when a bound capture is zero, empty, or >32 bytes", async () => {
      const buf = capture();
      const bound = capture();

      // Empty or >32-byte bound buffer
      const bufBound = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }), buffer({ as: bound }))),
        rule: slice(buf, bound, eq(buf, "0x11")),
      });
      assert.equal(
        await evaluate(
          bufBound,
          call("function fn(bytes,bytes)", ["0x1122", "0x"]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(
          bufBound,
          call("function fn(bytes,bytes)", ["0x1122", `0x${"00".repeat(33)}`]),
        ),
        Status.Malformed,
      );

      // Zero capture bound (from non-matching variant branch)
      const live = capture();
      const deadBound = capture();
      const zeroBound = await storePermission({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(buffer({ as: live }))),
          buffer({ leadingBytes: 4 }, tuple(buffer(), word({ as: deadBound }))),
        ),
        rule: slice(live, deadBound, eq(live, "0x11")),
      });
      assert.equal(
        await evaluate(zeroBound, call("function fn(bytes)", ["0x11"])),
        Status.Malformed,
      );
    });

    it("a bound read from a Call's return word", async () => {
      const target = await viem.deployContract("MockCallTarget");
      const selMulti = toFunctionSelector(
        "function multiWords(uint256,uint256,uint256)",
      );
      const buf = capture();
      const permission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: staticcall(
          target.address,
          selMulti,
          [uint(2n), uint(6n), uint(0n)],
          slice(buf, ret(0), ret(1), eq(buf, "0xdeadbeef")),
        ),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes)", ["0x1122deadbeef3344"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes)", ["0x1122cafebabe3344"]),
        ),
        Status.NotEqual,
      );
    });

    it("a captured bound must be 1..32 bytes, else Malformed", async () => {
      const buf = capture();
      const bound = capture();
      const shape = calldata(tuple(buffer({ as: buf }), buffer({ as: bound })));
      const permission = await storePermission({
        shape,
        rule: slice(buf, uint(bound), eq(buf, "0x3344")),
      });
      const fn = "function fn(bytes,bytes)";
      // 32-byte bound = 2 succeeds
      assert.equal(
        await evaluate(permission, call(fn, ["0x11223344", w32(2)])),
        Status.Ok,
      );
      // 1-byte bound = 2 succeeds, widened to a word
      assert.equal(
        await evaluate(permission, call(fn, ["0x11223344", "0x02"])),
        Status.Ok,
      );
      // Empty bound fails as Malformed
      assert.equal(
        await evaluate(permission, call(fn, ["0x11223344", "0x"])),
        Status.Malformed,
      );
      // 33-byte bound fails as Malformed
      assert.equal(
        await evaluate(
          permission,
          call(fn, ["0x11223344", concat(["0x00", w32(2)])]),
        ),
        Status.Malformed,
      );
    });
  });

  describe("Composition & scope", () => {
    it("restores original span after a passing Slice (sibling slices in And, unsliced check after Slice)", async () => {
      const buf = capture();
      const bufPermission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: and(
          slice(buf, 0, 2, eq(buf, "0x1122")),
          slice(buf, 2, 4, eq(buf, "0x3344")),
          eq(buf, "0x11223344"),
        ),
      });
      assert.equal(
        await evaluate(
          bufPermission,
          call("function fn(bytes)", ["0x11223344"]),
        ),
        Status.Ok,
      );

      const xs = capture();
      const x = capture();
      const arrPermission = await storePermission({
        shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
        rule: and(
          slice(xs, 1, every(xs, gt(x, 10n))),
          some(xs, eq(x, w32(1))),
          eq(xs, encode("uint256[]", [1n, 20n, 30n])),
        ),
      });
      assert.equal(
        await evaluate(
          arrPermission,
          call("function fn(uint256[])", [[1n, 20n, 30n]]),
        ),
        Status.Ok,
      );
    });

    it("restores original span after a failing Slice (next Or branch reads the full capture)", async () => {
      const buf = capture();
      const bufPermission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: or(slice(buf, 0, 2, eq(buf, "0xaaaa")), eq(buf, "0x11223344")),
      });
      assert.equal(
        await evaluate(
          bufPermission,
          call("function fn(bytes)", ["0x11223344"]),
        ),
        Status.Ok,
      );

      const xs = capture();
      const x = capture();
      const arrPermission = await storePermission({
        shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
        rule: or(
          slice(xs, 1, every(xs, eq(x, w32(999)))),
          some(xs, eq(x, w32(1))),
        ),
      });
      assert.equal(
        await evaluate(
          arrPermission,
          call("function fn(uint256[])", [[1n, 2n]]),
        ),
        Status.Ok,
      );
    });

    it("composes nested Slices on bytes and on arrays (relative to active window, restores each level)", async () => {
      // Bytes: [1..7) -> "0x223344556677", then inner [1..-1) -> "0x33445566", then outer sibling still sees [1..7)
      const buf = capture();
      const bufPermission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: slice(
          buf,
          1,
          7,
          and(
            slice(buf, 1, -1, and(eq(len(buf), 4), eq(buf, "0x33445566"))),
            eq(len(buf), 6),
            eq(buf, "0x223344556677"),
          ),
        ),
      });
      assert.equal(
        await evaluate(
          bufPermission,
          call("function fn(bytes)", ["0x1122334455667788"]),
        ),
        Status.Ok,
      );

      // Arrays: [1..5) -> [20, 30, 40, 50], then inner [1..-1) -> [30, 40], then outer sibling still sees [20, 30, 40, 50]
      const xs = capture();
      const x = capture();
      const arrPermission = await storePermission({
        shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
        rule: slice(
          xs,
          1,
          5,
          and(
            slice(
              xs,
              1,
              -1,
              and(eq(len(xs), 2), every(xs, and(gt(x, 25n), lt(x, 45n)))),
            ),
            eq(len(xs), 4),
            some(xs, eq(x, w32(20))),
            some(xs, eq(x, w32(50))),
          ),
        ),
      });
      assert.equal(
        await evaluate(
          arrPermission,
          call("function fn(uint256[])", [[10n, 20n, 30n, 40n, 50n, 60n]]),
        ),
        Status.Ok,
      );
    });

    it("keeps array indices and byte offsets independent across nested slices", async () => {
      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, buffer({ as: item }))));
      const middleByte = slice(item, 1, 2, eq(item, "0xbb"));
      const rule = slice(
        items,
        1,
        4,
        slice(items, 1, -1, some(items, middleByte)),
      );
      const permission = await storePermission({ shape, rule });

      const data = (third: Hex) =>
        call("function fn(bytes[])", [["0x", "0x1122", third, "0x3344"]]);
      assert.equal(await evaluate(permission, data("0xaabbcc")), Status.Ok);
      assert.equal(
        await evaluate(permission, data("0xbbccdd")),
        Status.SomeViolation,
      );
    });

    it("compares two independently sliced captures against each other", async () => {
      const a = capture();
      const b = capture();
      const permission = await storePermission({
        shape: calldata(tuple(buffer({ as: a }), buffer({ as: b }))),
        rule: slice(a, 1, 5, slice(b, 2, 6, eq(a, b))),
      });
      const fn = "function fn(bytes,bytes)";
      assert.equal(
        await evaluate(
          permission,
          call(fn, ["0x00deadbeef99", "0x1122deadbeef33"]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call(fn, ["0x00deadbeef99", "0x1122cafebabe33"]),
        ),
        Status.NotEqual,
      );
    });

    it("propagates child violation statuses (NotEqual, NotGreaterThan, NotLessThan, OrViolation, SomeViolation)", async () => {
      const buf = capture();
      const bufShape = calldata(tuple(buffer({ as: buf })));
      const bufFn = "function fn(bytes)";

      assert.equal(
        await evaluate(
          await storePermission({
            shape: bufShape,
            rule: slice(buf, 0, 2, eq(buf, "0xffff")),
          }),
          call(bufFn, ["0x0001"]),
        ),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(
          await storePermission({
            shape: bufShape,
            rule: slice(buf, 0, 2, gt(buf, 10n)),
          }),
          call(bufFn, ["0x000a"]),
        ),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(
          await storePermission({
            shape: bufShape,
            rule: slice(buf, 0, 2, lt(buf, 10n)),
          }),
          call(bufFn, ["0x000a"]),
        ),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(
          await storePermission({
            shape: bufShape,
            rule: slice(buf, 0, 2, or(eq(buf, "0xaaaa"), eq(buf, "0xbbbb"))),
          }),
          call(bufFn, ["0x0001"]),
        ),
        Status.OrViolation,
      );

      const xs = capture();
      const x = capture();
      assert.equal(
        await evaluate(
          await storePermission({
            shape: calldata(tuple(array({ as: xs }, word({ as: x })))),
            rule: slice(xs, 1, some(xs, eq(x, w32(99)))),
          }),
          call("function fn(uint256[])", [[99n, 1n, 2n]]),
        ),
        Status.SomeViolation,
      );
    });
  });

  describe("Variants & zero captures", () => {
    it("fails as Malformed on a zero capture (bytes and arrays; never vacuous Every Ok)", async () => {
      const deadBuf = capture();
      const deadArr = capture();
      const deadElem = capture();
      const live = capture();

      const bufPermission = await storePermission({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
          buffer({ leadingBytes: 4 }, tuple(word(), buffer({ as: deadBuf }))),
        ),
        rule: slice(deadBuf, 0, 0, eq(deadBuf, "0x")),
      });
      assert.equal(
        await evaluate(bufPermission, call("function fn(uint256)", [1n])),
        Status.Malformed,
      );

      const arrPermission = await storePermission({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
          buffer(
            { leadingBytes: 4 },
            tuple(word(), array({ as: deadArr }, word({ as: deadElem }))),
          ),
        ),
        rule: slice(deadArr, 0, every(deadArr, eq(deadElem, w32(1)))),
      });
      assert.equal(
        await evaluate(arrPermission, call("function fn(uint256)", [1n])),
        Status.Malformed,
      );
    });

    it("lets enclosing Or pass on another branch when Slice fails (zero capture or out-of-bounds)", async () => {
      // Zero capture in first Or branch, valid second branch
      const branchA = capture();
      const branchB = capture();
      const variantPermission = await storePermission({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(word(), buffer({ as: branchA }))),
          buffer({ leadingBytes: 4 }, tuple(buffer({ as: branchB }))),
        ),
        rule: or(
          slice(branchA, 0, 2, eq(branchA, "0xdead")),
          slice(branchB, 0, 2, eq(branchB, "0xbeef")),
        ),
      });
      assert.equal(
        await evaluate(
          variantPermission,
          call("function fn(bytes)", ["0xbeef00"]),
        ),
        Status.Ok,
      );

      // Out-of-bounds Slice in first Or branch, valid shorter Slice in second branch
      const buf = capture();
      const oobOrPermission = await storePermission({
        shape: calldata(tuple(buffer({ as: buf }))),
        rule: or(
          slice(buf, 0, 10, eq(buf, `0x${"aa".repeat(10)}`)),
          slice(buf, 0, 2, eq(buf, "0xdead")),
        ),
      });
      assert.equal(
        await evaluate(oobOrPermission, call("function fn(bytes)", ["0xdead"])),
        Status.Ok,
      );
    });

    it("slices captures inside a matching variant branch", async () => {
      const a = capture();
      const b = capture();
      const x = capture();
      const permission = await storePermission({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(buffer({ as: a }))),
          buffer(
            { leadingBytes: 4 },
            tuple(word(), array({ as: b }, word({ as: x }))),
          ),
        ),
        rule: or(
          slice(a, 1, 3, eq(a, "0xdead")),
          slice(b, 1, every(b, gt(x, 10n))),
        ),
      });
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", ["0x00dead00"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256,uint256[])", [0n, [1n, 20n, 30n]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256,uint256[])", [0n, [1n, 5n, 30n]]),
        ),
        Status.OrViolation,
      );
    });
  });
});
