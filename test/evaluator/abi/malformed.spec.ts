import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, maxUint256 } from "viem";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, encode, setup, tail, w32 } from "../helpers.ts";
import { and, eq, or, type Rule } from "../rule.ts";
import {
  array,
  buffer,
  calldata,
  capture,
  tuple,
  word,
  type Shape,
  type Capture,
} from "../shape.ts";

const connection = await network.create();
const { storeCondition, evaluate, evaluateResult } = await setup(connection);

/** Every capture bound in `shape`. */
const capturesOf = (shape: Shape): Capture[] => [
  ...(shape.as ? [shape.as] : []),
  ...(shape.children ?? []).flatMap(capturesOf),
];

/**
 * The packer only records captures referenced by the rule. Put the root
 * first so a successful scan short-circuits the Or before a missing
 * descendant can turn the result into Malformed.
 */
const scan = async (shape: Shape, data: Hex) => {
  const root = { ...shape, as: shape.as ?? capture() };
  const permission = await storeCondition({
    shape: root,
    rule: or(...capturesOf(root).map((c) => eq(c, c))),
  });
  return evaluate(permission, data);
};

const zeros = (count: number): Hex => `0x${"00".repeat(count)}`;

describe("AbiScanner - malformed calldata", () => {
  after(async () => {
    await connection.close();
  });

  it("returns no consumptions on a failed scan even if the rule would pass", async () => {
    const permission = await storeCondition({
      shape: calldata(tuple(word())),
      rule: eq(1n, 1n),
    });
    const result = await evaluateResult(permission, "0xaabbccdd", {
      consumptions: [{ allowanceKey: w32(1), balance: 10n, consumed: 2n }],
    });
    assert.deepEqual(result, { status: Status.Malformed, consumptions: [] });
  });

  describe("Containment", () => {
    it("bounds a nested buffer's static fields to its length", async () => {
      // fn(bytes inner, uint256 decoy): inner declares 32 bytes, and reads two
      // words. The decoy follows it in calldata
      const shape = calldata(
        tuple(buffer({ leadingBytes: 0 }, tuple(word(), word())), word()),
      );
      assert.equal(
        await scan(
          shape,
          concat(["0xaabbccdd", w32(0x40), w32(2), w32(32), w32(1), w32(2)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          shape,
          concat(["0xaabbccdd", w32(0x40), w32(2), w32(64), w32(1), w32(2)]),
        ),
        Status.Ok,
      );
    });

    it("bounds a nested buffer's dynamic offsets to its length", async () => {
      // The offset inside inner points past its 32 bytes, onto the decoy
      const shape = calldata(
        tuple(buffer({ leadingBytes: 0 }, tuple(buffer())), buffer()),
      );
      assert.equal(
        await scan(
          shape,
          concat([
            "0xaabbccdd",
            w32(0x40),
            w32(0x80),
            w32(32),
            w32(0x40),
            w32(4),
            "0xdeadbeef",
            zeros(28),
          ]),
        ),
        Status.Malformed,
      );
    });

    it("rejects leadingBytes beyond the payload", async () => {
      const shape = calldata(
        tuple(buffer({ leadingBytes: 4 }, tuple(word())), word()),
      );
      assert.equal(
        await scan(
          shape,
          concat([
            "0xaabbccdd",
            w32(0x40),
            w32(0),
            w32(2),
            "0xaabb",
            zeros(30),
          ]),
        ),
        Status.Malformed,
      );
    });

    it("rejects leadingBytes beyond an empty payload when the lengths wrap around", async () => {
      // inner is empty, and skips 64 bytes. Reading on from there finds a
      // tuple whose size wraps to the same -64 as what is left of inner
      const shape = calldata(
        tuple(buffer({ leadingBytes: 64 }, tuple(buffer())), buffer()),
      );
      assert.equal(
        await scan(
          shape,
          concat([
            "0xaabbccdd",
            w32(0x40),
            w32(0x60),
            w32(0),
            w32(0x80),
            w32(1),
            w32(0x20),
            w32(maxUint256 - 127n),
            w32(0),
          ]),
        ),
        Status.Malformed,
      );
    });

    it("rejects a tuple head beyond the payload, without reverting on a length that wraps", async () => {
      // inner declares 32 bytes, and its tuple has a 64-byte head. The bytes
      // offset is good, but the length it leads to is in the next parameter
      const shape = (as?: Capture) =>
        calldata(
          tuple(
            buffer({ leadingBytes: 0 }, tuple({ as }, buffer(), word())),
            buffer(),
          ),
        );
      const data = concat([
        "0xaabbccdd",
        w32(0x40),
        w32(0x80),
        w32(32),
        w32(0x40),
        w32(0x40),
        w32(maxUint256 - 63n),
        w32(0),
      ]);
      assert.equal(await scan(shape(capture()), data), Status.Malformed);
      assert.equal(await scan(shape(), data), Status.Malformed);
    });

    it("rejects empty calldata under a normal root", async () => {
      assert.equal(await scan(calldata(tuple(word())), "0x"), Status.Malformed);
      assert.equal(
        await scan(calldata(tuple(word())), "0xaabb"),
        Status.Malformed,
      );
    });
  });

  describe("Head & tail bounds", () => {
    it("rejects calldata one byte short of a static slot", async () =>
      assert.equal(
        await scan(calldata(tuple(word())), concat(["0xaabbccdd", zeros(31)])),
        Status.Malformed,
      ));

    it("accepts exactly 32 bytes for a static parameter", async () =>
      assert.equal(
        await scan(calldata(tuple(word())), concat(["0xaabbccdd", w32(0)])),
        Status.Ok,
      ));

    it("rejects calldata one byte short of an offset slot", async () =>
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", zeros(31)]),
        ),
        Status.Malformed,
      ));

    it("rejects a truncated second offset slot", async () =>
      assert.equal(
        await scan(
          calldata(tuple(buffer(), buffer())),
          concat(["0xaabbccdd", w32(0x40), zeros(16)]),
        ),
        Status.Malformed,
      ));

    it("rejects an offset beyond the calldata", async () =>
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0x40)]),
        ),
        Status.Malformed,
      ));

    it("rejects calldata that ends where a valid offset points", async () => {
      const missing = concat(["0xaabbccdd", w32(0x20)]);
      assert.equal(
        await scan(calldata(tuple(buffer())), missing),
        Status.Malformed,
      );
      assert.equal(
        await scan(calldata(tuple(array(word()))), missing),
        Status.Malformed,
      );
      // The same, one tuple further in
      const missingInTuple = concat(["0xaabbccdd", w32(0x20), w32(0x20)]);
      const inTuple = (as?: Capture) =>
        calldata(tuple(tuple({ as }, buffer())));
      assert.equal(
        await scan(inTuple(capture()), missingInTuple),
        Status.Malformed,
      );
      assert.equal(await scan(inTuple(), missingInTuple), Status.Malformed);
    });

    it("rejects an offset pointing backwards", async () =>
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0), w32(0)]),
        ),
        Status.Malformed,
      ));

    it("rejects an offset inside its own slot", async () =>
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0x1f), w32(0)]),
        ),
        Status.Malformed,
      ));

    it("rejects a truncated buffer length word", async () =>
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0x20), zeros(16)]),
        ),
        Status.Malformed,
      ));

    it("rejects a buffer length beyond the calldata", async () => {
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0x20), w32(64), w32(0)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0x20), w32(33), w32(0)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0x20), w32(32), w32(0)]),
        ),
        Status.Ok,
      );
    });

    it("rejects an array count larger than its heads", async () => {
      const words = calldata(tuple(array(word())));
      assert.equal(
        await scan(words, concat(["0xaabbccdd", w32(0x20), w32(2), w32(1)])),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          words,
          concat(["0xaabbccdd", w32(0x20), w32(2), w32(1), w32(2)]),
        ),
        Status.Ok,
      );

      // Two-word elements: three words hold two slots of 32, not of 64
      const pairs = calldata(tuple(array(tuple(word(), word()))));
      assert.equal(
        await scan(
          pairs,
          concat(["0xaabbccdd", w32(0x20), w32(2), w32(1), w32(2), w32(3)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          pairs,
          concat([
            "0xaabbccdd",
            w32(0x20),
            w32(2),
            w32(1),
            w32(2),
            w32(3),
            w32(4),
          ]),
        ),
        Status.Ok,
      );

      // Offset slots
      const buffers = calldata(tuple(array(buffer())));
      assert.equal(
        await scan(
          buffers,
          concat(["0xaabbccdd", w32(0x20), w32(2), w32(0x40)]),
        ),
        Status.Malformed,
      );
    });

    it("rejects uint256.max as offset, length and count", async () => {
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(maxUint256)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0x20), w32(maxUint256)]),
        ),
        Status.Malformed,
      );
      // Would overflow `length + 31`
      assert.equal(
        await scan(
          calldata(tuple(buffer())),
          concat(["0xaabbccdd", w32(0x20), w32(maxUint256 - 30n)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          calldata(tuple(array(word()))),
          concat(["0xaabbccdd", w32(0x20), w32(maxUint256)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          calldata(tuple(array(buffer()))),
          concat(["0xaabbccdd", w32(0x20), w32(maxUint256)]),
        ),
        Status.Malformed,
      );
    });

    it("rejects the same overflow words inside a captured tuple and array", async () => {
      const inTuple = calldata(
        tuple(tuple({ as: capture() }, word(), buffer())),
      );
      assert.equal(
        await scan(
          inTuple,
          concat([
            "0xaabbccdd",
            w32(0x20),
            w32(1),
            w32(0x40),
            w32(maxUint256 - 30n),
          ]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          inTuple,
          concat(["0xaabbccdd", w32(0x20), w32(1), w32(maxUint256)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          calldata(tuple(array({ as: capture() }, word()))),
          concat(["0xaabbccdd", w32(0x20), w32(maxUint256)]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(
          calldata(tuple(array({ as: capture() }, buffer()))),
          concat(["0xaabbccdd", w32(0x20), w32(maxUint256)]),
        ),
        Status.Malformed,
      );
    });
  });

  describe("Array elements", () => {
    const shape = calldata(tuple(array(buffer())));

    it("rejects an uncaptured array with an out-of-bounds element offset", async () =>
      assert.equal(
        await scan(shape, concat(["0xaabbccdd", w32(0x20), w32(1), w32(0x40)])),
        Status.Malformed,
      ));

    it("rejects an array that ends where its element offset points", async () => {
      const missing = concat(["0xaabbccdd", w32(0x20), w32(1), w32(0x20)]);
      const captured = calldata(tuple(array({ as: capture() }, buffer())));
      assert.equal(await scan(captured, missing), Status.Malformed);
      assert.equal(await scan(shape, missing), Status.Malformed);
    });

    it("rejects an uncaptured array with a backwards element offset", async () =>
      assert.equal(
        await scan(
          shape,
          concat(["0xaabbccdd", w32(0x20), w32(1), w32(0), w32(0)]),
        ),
        Status.Malformed,
      ));

    it("rejects an uncaptured array whose element buffer overruns", async () =>
      assert.equal(
        await scan(
          shape,
          concat(["0xaabbccdd", w32(0x20), w32(1), w32(0x20), w32(64), w32(0)]),
        ),
        Status.Malformed,
      ));

    it("rejects a bad element after good ones", async () =>
      assert.equal(
        await scan(
          shape,
          concat([
            "0xaabbccdd",
            w32(0x20),
            w32(2),
            w32(0x40),
            w32(0xffff),
            tail("0xaa"),
          ]),
        ),
        Status.Malformed,
      ));

    it("rejects a bad nested parameter list inside an element", async () => {
      // Each element is a buffer holding two words
      const nested = calldata(
        tuple(array(buffer({ leadingBytes: 0 }, tuple(word(), word())))),
      );
      const element = (payload: Hex) =>
        concat(["0xaabbccdd", w32(0x20), w32(1), w32(0x20), tail(payload)]);
      assert.equal(
        await scan(nested, element(concat([w32(1), w32(2)]))),
        Status.Ok,
      );
      assert.equal(await scan(nested, element(w32(1))), Status.Malformed);
      // Also when the array is captured: its encoding is canonical
      const captured = calldata(
        tuple(
          array(
            { as: capture() },
            buffer({ leadingBytes: 0 }, tuple(word(), word())),
          ),
        ),
      );
      assert.equal(
        await scan(captured, element(concat([w32(1), w32(2)]))),
        Status.Ok,
      );
      assert.equal(await scan(captured, element(w32(1))), Status.Malformed);
    });

    it("accepts an uncaptured array of words on the count check alone", async () =>
      assert.equal(
        await scan(
          calldata(tuple(array(word()))),
          concat(["0xaabbccdd", w32(0x20), w32(2), w32(1), w32(2)]),
        ),
        Status.Ok,
      ));
  });

  describe("Canonical encoding", () => {
    const twoBytes = (as?: Capture) =>
      calldata(tuple(tuple({ as }, buffer(), buffer())));
    const bytesArray = (as?: Capture) =>
      calldata(tuple(array({ as }, buffer())));

    // (bytes, bytes): a at 0x40, 32 bytes of nothing, b at 0xa0
    const gappedTuple = concat([
      "0xaabbccdd",
      w32(0x20),
      w32(0x40),
      w32(0xa0),
      tail("0xaa"),
      w32(0),
      tail("0xbb"),
    ]);
    const gappedArray = concat([
      "0xaabbccdd",
      w32(0x20),
      w32(2),
      w32(0x40),
      w32(0xa0),
      tail("0xaa"),
      w32(0),
      tail("0xbb"),
    ]);
    const sharedTuple = concat([
      "0xaabbccdd",
      w32(0x20),
      w32(0x40),
      w32(0x40),
      tail("0xaa"),
    ]);
    const sharedArray = concat([
      "0xaabbccdd",
      w32(0x20),
      w32(2),
      w32(0x40),
      w32(0x40),
      tail("0xaa"),
    ]);
    const reorderedTuple = concat([
      "0xaabbccdd",
      w32(0x20),
      w32(0x80),
      w32(0x40),
      tail("0xbb"),
      tail("0xaa"),
    ]);
    const reorderedArray = concat([
      "0xaabbccdd",
      w32(0x20),
      w32(2),
      w32(0x80),
      w32(0x40),
      tail("0xbb"),
      tail("0xaa"),
    ]);

    it("accepts the canonical encoding of a tuple and array", async () => {
      assert.equal(
        await scan(
          twoBytes(capture()),
          call("function fn((bytes,bytes))", [["0xaa", "0xbb"]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await scan(
          bytesArray(capture()),
          call("function fn(bytes[])", [["0xaa", "0xbb"]]),
        ),
        Status.Ok,
      );
    });

    it("rejects a gap between tails in a tuple", async () => {
      assert.equal(
        await scan(twoBytes(capture()), gappedTuple),
        Status.Malformed,
      );
      assert.equal(await scan(twoBytes(), gappedTuple), Status.Malformed);
    });

    it("rejects a gap between tails in an array", async () => {
      assert.equal(
        await scan(bytesArray(capture()), gappedArray),
        Status.Malformed,
      );
      assert.equal(await scan(bytesArray(), gappedArray), Status.Malformed);
    });

    it("rejects an offset that skips its own tail for the next one", async () => {
      // Both tails are in place, so the size adds up: only the first offset is
      // off. The target would read 0xbb where the rule reads 0xaa
      const skippedTuple = concat([
        "0xaabbccdd",
        w32(0x20),
        w32(0x80),
        w32(0x80),
        tail("0xaa"),
        tail("0xbb"),
      ]);
      const skippedArray = concat([
        "0xaabbccdd",
        w32(0x20),
        w32(2),
        w32(0x80),
        w32(0x80),
        tail("0xaa"),
        tail("0xbb"),
      ]);
      assert.equal(
        await scan(twoBytes(capture()), skippedTuple),
        Status.Malformed,
      );
      assert.equal(await scan(twoBytes(), skippedTuple), Status.Malformed);
      assert.equal(
        await scan(bytesArray(capture()), skippedArray),
        Status.Malformed,
      );
      assert.equal(await scan(bytesArray(), skippedArray), Status.Malformed);

      // fn(bytes a, bytes b), with a rule on `a`
      const a = capture();
      const permission = await storeCondition({
        shape: calldata(tuple(buffer({ as: a }), buffer())),
        rule: eq(a, "0xaa"),
      });
      const withFirstOffset = (offset: number) =>
        concat([
          "0xaabbccdd",
          w32(offset),
          w32(0x80),
          tail("0xaa"),
          tail("0xbb"),
        ]);
      assert.equal(
        await evaluate(permission, withFirstOffset(0x40)),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, withFirstOffset(0x80)),
        Status.Malformed,
      );
    });

    it("rejects shared tails in a tuple and array", async () => {
      assert.equal(
        await scan(twoBytes(capture()), sharedTuple),
        Status.Malformed,
      );
      assert.equal(await scan(twoBytes(), sharedTuple), Status.Malformed);
      assert.equal(
        await scan(bytesArray(capture()), sharedArray),
        Status.Malformed,
      );
      assert.equal(await scan(bytesArray(), sharedArray), Status.Malformed);
    });

    it("rejects out-of-order tails in a tuple and array", async () => {
      assert.equal(
        await scan(twoBytes(capture()), reorderedTuple),
        Status.Malformed,
      );
      assert.equal(await scan(twoBytes(), reorderedTuple), Status.Malformed);
      assert.equal(
        await scan(bytesArray(capture()), reorderedArray),
        Status.Malformed,
      );
      assert.equal(await scan(bytesArray(), reorderedArray), Status.Malformed);
    });

    it("rejects an offset short of the heads end in a tuple", async () => {
      // (bytes, uint256): the offset lands on the uint256
      const data = concat(["0xaabbccdd", w32(0x20), w32(0x20), w32(0)]);
      assert.equal(
        await scan(
          calldata(tuple(tuple({ as: capture() }, buffer(), word()))),
          data,
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(calldata(tuple(tuple(buffer(), word()))), data),
        Status.Malformed,
      );
    });

    it("rejects a truncated dynamic tuple head", async () => {
      const data = concat(["0xaabbccdd", w32(0x20), w32(1)]);
      assert.equal(
        await scan(
          calldata(tuple(tuple({ as: capture() }, word(), buffer()))),
          data,
        ),
        Status.Malformed,
      );
      assert.equal(
        await scan(calldata(tuple(tuple(word(), buffer()))), data),
        Status.Malformed,
      );
    });

    describe("buffer padding", () => {
      const inTuple = (as?: Capture) =>
        calldata(tuple(tuple({ as }, word(), buffer())));
      const tupleWith = (...bufferTail: Hex[]) =>
        concat(["0xaabbccdd", w32(0x20), w32(1), w32(0x40), ...bufferTail]);
      const inArray = (as?: Capture) =>
        calldata(tuple(array({ as }, buffer())));
      const arrayWith = (...bufferTail: Hex[]) =>
        concat(["0xaabbccdd", w32(0x20), w32(1), w32(0x20), ...bufferTail]);

      const five = "0xaabbccddee" as Hex;
      const dirtyFirst = [w32(5), five, "0x01", zeros(26)] as Hex[];
      const dirtyLast = [w32(5), five, zeros(26), "0x01"] as Hex[];

      it("rejects a dirty first or last padding byte inside a tuple", async () => {
        assert.equal(
          await scan(inTuple(capture()), tupleWith(w32(5), five, zeros(27))),
          Status.Ok,
        );
        assert.equal(
          await scan(inTuple(capture()), tupleWith(...dirtyFirst)),
          Status.Malformed,
        );
        assert.equal(
          await scan(inTuple(capture()), tupleWith(...dirtyLast)),
          Status.Malformed,
        );
      });

      it("rejects a dirty first or last padding byte inside an array", async () => {
        assert.equal(
          await scan(inArray(capture()), arrayWith(w32(5), five, zeros(27))),
          Status.Ok,
        );
        assert.equal(
          await scan(inArray(capture()), arrayWith(...dirtyFirst)),
          Status.Malformed,
        );
        assert.equal(
          await scan(inArray(capture()), arrayWith(...dirtyLast)),
          Status.Malformed,
        );
      });

      it("rejects dirty padding in the second word of a 33-byte buffer", async () => {
        const payload = `0x${"ab".repeat(33)}` as Hex;
        assert.equal(
          await scan(
            inTuple(capture()),
            tupleWith(w32(33), payload, zeros(31)),
          ),
          Status.Ok,
        );
        assert.equal(
          await scan(
            inTuple(capture()),
            tupleWith(w32(33), payload, "0x01", zeros(30)),
          ),
          Status.Malformed,
        );
        assert.equal(
          await scan(
            inTuple(capture()),
            tupleWith(w32(33), payload, zeros(30), "0x01"),
          ),
          Status.Malformed,
        );
      });

      it("does not treat a full last word as padding", async () =>
        assert.equal(
          await scan(
            inTuple(capture()),
            tupleWith(w32(32), `0x${"ff".repeat(32)}`),
          ),
          Status.Ok,
        ));

      it("accepts an empty buffer, which has no payload word at all", async () =>
        assert.equal(
          await scan(inTuple(capture()), tupleWith(w32(0))),
          Status.Ok,
        ));

      it("rejects missing padding on the last buffer of a tuple or array", async () => {
        assert.equal(
          await scan(inTuple(capture()), tupleWith(w32(5), five)),
          Status.Malformed,
        );
        assert.equal(
          await scan(inArray(capture()), arrayWith(w32(5), five)),
          Status.Malformed,
        );
      });

      it("rejects dirty and missing padding even when uncaptured", async () => {
        assert.equal(
          await scan(inTuple(), tupleWith(...dirtyFirst)),
          Status.Malformed,
        );
        assert.equal(
          await scan(inTuple(), tupleWith(...dirtyLast)),
          Status.Malformed,
        );
        assert.equal(
          await scan(inTuple(), tupleWith(w32(5), five)),
          Status.Malformed,
        );
        assert.equal(
          await scan(inArray(), arrayWith(...dirtyLast)),
          Status.Malformed,
        );
        const buf = capture();
        const shape = calldata(tuple(buffer({ as: buf })));
        const rule = eq(buf, five);
        const permission = await storeCondition({ shape, rule });
        assert.equal(
          await evaluate(
            permission,
            concat(["0xaabbccdd", w32(0x20), ...dirtyLast]),
          ),
          Status.Malformed,
        );
        assert.equal(
          await evaluate(
            permission,
            concat(["0xaabbccdd", w32(0x20), w32(5), five]),
          ),
          Status.Malformed,
        );
      });
    });

    describe("how far it reaches", () => {
      it("covers an array inside a tuple, captured or not", async () => {
        const shape = (as?: Capture) =>
          calldata(tuple(tuple({ as }, array(buffer()))));
        const shared = concat([
          "0xaabbccdd",
          w32(0x20),
          w32(0x20),
          w32(2),
          w32(0x40),
          w32(0x40),
          tail("0xaa"),
        ]);
        assert.equal(await scan(shape(capture()), shared), Status.Malformed);
        assert.equal(await scan(shape(), shared), Status.Malformed);
      });

      it("covers a nested tuple, captured or not", async () => {
        const shape = (as?: Capture) =>
          calldata(tuple(tuple({ as }, tuple(buffer(), buffer()))));
        const shared = concat([
          "0xaabbccdd",
          w32(0x20),
          w32(0x20),
          w32(0x40),
          w32(0x40),
          tail("0xaa"),
        ]);
        assert.equal(await scan(shape(capture()), shared), Status.Malformed);
        assert.equal(await scan(shape(), shared), Status.Malformed);
      });

      it("covers dirty padding below a nested tuple, captured or not", async () => {
        const shape = (as?: Capture) =>
          calldata(tuple(tuple({ as }, tuple(buffer()))));
        const dirty = concat([
          "0xaabbccdd",
          w32(0x20),
          w32(0x20),
          w32(0x20),
          w32(1),
          "0xaa",
          zeros(30),
          "0x01",
        ]);
        assert.equal(await scan(shape(capture()), dirty), Status.Malformed);
        assert.equal(await scan(shape(), dirty), Status.Malformed);
      });

      it("covers a parameter list decoded inside a normal buffer, but leaves opaque payloads alone", async () => {
        // Non-canonical (bytes, bytes) sharing its tails inside a buffer payload
        const payload = concat([w32(0x40), w32(0x40), tail("0xaa")]);
        const data = concat([
          "0xaabbccdd",
          w32(0x20),
          w32(0x20),
          tail(payload),
        ]);

        // Normal buffer decodes the payload, so the inner tuple must be canonical
        const outer = capture();
        const a = capture();
        const b = capture();
        const normal = calldata(
          tuple(
            tuple(
              { as: outer },
              buffer(
                { leadingBytes: 0 },
                tuple(buffer({ as: a }), buffer({ as: b })),
              ),
            ),
          ),
        );
        let rule = and(
          eq(outer, concat([w32(0x20), tail(payload)])),
          eq(a, "0xaa"),
          eq(b, "0xaa"),
        );
        let permission = await storeCondition({ shape: normal, rule });
        assert.equal(await evaluate(permission, data), Status.Malformed);

        // Opaque buffer does not inspect its payload
        const raw = capture();
        const opaque = calldata(
          tuple(tuple({ as: outer }, buffer({ as: raw }))),
        );

        rule = and(
          eq(outer, concat([w32(0x20), tail(payload)])),
          eq(raw, payload),
        );
        permission = await storeCondition({ shape: opaque, rule });
        assert.equal(await evaluate(permission, data), Status.Ok);
      });
    });

    describe("trailing bytes", () => {
      it("rejects trailing bytes after the parameter list", async () => {
        const data = concat([call("function fn(uint256)", [7n]), "0xdeadbeef"]);
        const x = capture();
        let shape = calldata(tuple(word({ as: x })));
        let rule = eq(x, w32(7));
        let permission = await storeCondition({ shape, rule });
        assert.equal(await evaluate(permission, data), Status.Malformed);
        const withTuple = concat([
          call("function fn((uint256,bytes))", [[7n, "0xaa"]]),
          "0xdeadbeef",
        ]);

        const tup = capture();
        shape = calldata(tuple(tuple({ as: tup }, word(), buffer())));
        rule = eq(tup, encode("(uint256,bytes)", [7n, "0xaa"]));
        permission = await storeCondition({ shape, rule });
        assert.equal(await evaluate(permission, withTuple), Status.Malformed);
      });

      it("rejects trailing bytes inside a nested normal buffer", async () => {
        const inner = concat([w32(7), "0xdeadbeef"]);
        const data = call("function fn(bytes)", [inner]);
        const x = capture();
        const shape = calldata(
          tuple(buffer({ leadingBytes: 0 }, tuple(word({ as: x })))),
        );
        const rule = eq(x, w32(7));
        const permission = await storeCondition({ shape, rule });
        assert.equal(await evaluate(permission, data), Status.Malformed);
      });
    });
  });

  describe("Inside a variant", () => {
    const other = capture();
    /** `fn(bytes)` read as `branch`, or as raw bytes. */
    const variant = (branch: Shape) =>
      calldata(tuple(buffer(branch, buffer({ as: other }))));

    /**
     * The branch is dead: each `dead` rule reads zero (Malformed), poisons an
     * `And` with the surviving branch (Malformed), and falls through an `Or`
     * to the surviving branch (Ok).
     */
    async function expectZeroed(branch: Shape, payload: Hex, dead: Rule[]) {
      const data = call("function fn(bytes)", [payload]);
      const variantShape = variant(branch);
      const live = eq(other, payload);

      for (const rule of dead) {
        for (const [combined, expected] of [
          [rule, Status.Malformed],
          [and(live, rule), Status.Malformed],
          [or(rule, live), Status.Ok],
        ] as const) {
          const permission = await storeCondition({
            shape: variantShape,
            rule: combined,
          });
          assert.equal(await evaluate(permission, data), expected);
        }
      }

      const permission = await storeCondition({
        shape: variantShape,
        rule: live,
      });
      assert.equal(await evaluate(permission, data), Status.Ok);
    }

    it("zeroes a field captured before a later field overflows its offset", async () => {
      const a = capture();
      const b = capture();
      const branch = buffer(
        { leadingBytes: 0 },
        tuple(word({ as: a }), buffer({ as: b })),
      );

      // Sanity: the field is captured when the branch fits
      const good = concat([w32(7), w32(0x40), tail("0xaa")]);
      const rule = eq(a, w32(7));
      const permission = await storeCondition({
        shape: variant(branch),
        rule,
      });
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", [good])),
        Status.Ok,
      );

      // The word is recorded first, then the bytes offset points out of bounds
      await expectZeroed(branch, concat([w32(7), w32(0xffff)]), [
        eq(a, w32(7)),
        eq(b, "0x"),
      ]);
      await expectZeroed(branch, concat([w32(7), w32(maxUint256)]), [
        eq(a, w32(7)),
        eq(b, "0x"),
      ]);
    });

    it("zeroes a branch whose buffer length overruns", async () => {
      const a = capture();
      const b = capture();
      const branch = buffer(
        { leadingBytes: 0 },
        tuple(word({ as: a }), buffer({ as: b })),
      );
      await expectZeroed(branch, concat([w32(7), w32(0x40), w32(64), w32(0)]), [
        eq(a, w32(7)),
        eq(b, "0x"),
      ]);
      await expectZeroed(
        branch,
        concat([w32(7), w32(0x40), w32(maxUint256 - 30n)]),
        [eq(a, w32(7)), eq(b, "0x")],
      );
    });

    it("zeroes a branch whose array count overruns", async () => {
      const a = capture();
      const arr = capture();
      const branch = buffer(
        { leadingBytes: 0 },
        tuple(word({ as: a }), array({ as: arr }, word())),
      );
      await expectZeroed(branch, concat([w32(7), w32(0x40), w32(3), w32(1)]), [
        eq(a, w32(7)),
        eq(arr, w32(0)),
      ]);
      await expectZeroed(branch, concat([w32(7), w32(0x40), w32(maxUint256)]), [
        eq(a, w32(7)),
        eq(arr, w32(0)),
      ]);
    });

    it("zeroes a branch with dirty or missing buffer padding", async () => {
      const a = capture();
      const b = capture();
      const branch = buffer(
        { leadingBytes: 0 },
        tuple(word({ as: a }), buffer({ as: b })),
      );
      const five = "0xaabbccddee" as Hex;
      await expectZeroed(
        branch,
        concat([w32(7), w32(0x40), w32(5), five, zeros(26), "0x01"]),
        [eq(a, w32(7)), eq(b, five)],
      );
      await expectZeroed(branch, concat([w32(7), w32(0x40), w32(5), five]), [
        eq(a, w32(7)),
        eq(b, five),
      ]);
    });

    it("zeroes a branch with trailing bytes past its parameter list", async () => {
      const a = capture();
      const branch = buffer({ leadingBytes: 0 }, tuple(word({ as: a })));
      await expectZeroed(branch, concat([w32(7), "0xdeadbeef"]), [
        eq(a, w32(7)),
      ]);
    });

    it("zeroes a captured tuple when a buffer nested in it misfits", async () => {
      // The tuple is canonical, so it is recorded. Then the parameter list
      // inside its bytes wants two words
      const tup = capture();
      const innerWord = capture();
      const branch = buffer(
        { leadingBytes: 0 },
        tuple(
          tuple(
            { as: tup },
            word(),
            buffer({ leadingBytes: 0 }, tuple(word({ as: innerWord }), word())),
          ),
        ),
      );
      const payload = (inner: Hex) =>
        concat([w32(0x20), w32(5), w32(0x40), tail(inner)]);
      const captured = (inner: Hex) => concat([w32(5), w32(0x40), tail(inner)]);

      const good = concat([w32(1), w32(2)]);
      const rule = and(eq(tup, captured(good)), eq(innerWord, w32(1)));
      const permission = await storeCondition({
        shape: variant(branch),
        rule,
      });
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", [payload(good)])),
        Status.Ok,
      );

      const short = w32(1);
      await expectZeroed(branch, payload(short), [
        eq(tup, captured(short)),
        eq(innerWord, w32(1)),
      ]);
    });

    it("zeroes its own payload capture with it", async () => {
      const a = capture();
      const raw = capture();
      const branch = buffer(
        { as: raw, leadingBytes: 0 },
        tuple(word({ as: a }), word()),
      );
      await expectZeroed(branch, w32(7), [
        eq(a, w32(7)),
        eq(raw, concat([w32(7), w32(0)])),
      ]);
    });

    it("a non-canonical captured tuple zeroes only its branch", async () => {
      const a = capture();
      const tup = capture();
      const branch = buffer(
        { leadingBytes: 0 },
        tuple(word({ as: a }), tuple({ as: tup }, buffer(), buffer())),
      );
      const shared = concat([
        w32(7),
        w32(0x40),
        w32(0x40),
        w32(0x40),
        tail("0xaa"),
      ]);
      await expectZeroed(branch, shared, [
        eq(a, w32(7)),
        eq(tup, concat([w32(0x40), w32(0x40), tail("0xaa")])),
      ]);
    });

    it("a bad array element zeroes only its branch", async () => {
      const a = capture();
      const branch = buffer(
        { leadingBytes: 0 },
        tuple(word({ as: a }), array(buffer())),
      );
      await expectZeroed(
        branch,
        concat([w32(7), w32(0x40), w32(1), w32(0x40)]),
        [eq(a, w32(7))],
      );
    });

    it("still fails the whole evaluation for a misfit outside the variant", async () => {
      // fn(bytes, uint256) with the uint256 cut off
      const raw = capture();
      const shape = calldata(
        tuple(
          buffer(
            buffer({ leadingBytes: 0 }, tuple(word())),
            buffer({ as: raw }),
          ),
          word(),
        ),
      );
      const data = concat(["0xaabbccdd", w32(0x40), zeros(16)]);
      const rule = eq(raw, "0x");
      const permission = await storeCondition({ shape, rule });
      assert.equal(await evaluate(permission, data), Status.Malformed);
    });
  });
});
