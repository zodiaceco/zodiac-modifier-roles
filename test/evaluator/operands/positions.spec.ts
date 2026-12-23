import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, w32 } from "../helpers.ts";
import { eq, every, gt, int, lt, or, some, uint } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeCondition, evaluate } = await setup(connection);

describe("Operands - positions", () => {
  after(async () => {
    await connection.close();
  });

  describe("Literal on the left", () => {
    const x = capture();
    const shape = calldata(tuple(word({ as: x })));

    it("gt(literal, capture) passes when the literal is larger", async () => {
      const permission = await storeCondition({ shape, rule: gt(100n, x) });
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [99n])),
        Status.Ok,
      );
    });

    it("gt(literal, capture) fails as NotGreaterThan when it is not", async () => {
      const permission = await storeCondition({ shape, rule: gt(100n, x) });
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [100n])),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [101n])),
        Status.NotGreaterThan,
      );
    });

    it("lt(literal, capture) mirrors gt(capture, literal)", async () => {
      const permission = await storeCondition({ shape, rule: lt(100n, x) });
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [101n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [100n])),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [99n])),
        Status.NotLessThan,
      );
    });

    it("signed gt / lt with a negative literal on the left", async () => {
      const sgtPermission = await storeCondition({
        shape,
        rule: gt(-10n, int(x)),
      });
      assert.equal(
        await evaluate(sgtPermission, call("function fn(int256)", [-11n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(sgtPermission, call("function fn(int256)", [-10n])),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(sgtPermission, call("function fn(int256)", [0n])),
        Status.NotGreaterThan,
      );

      const sltPermission = await storeCondition({
        shape,
        rule: lt(-10n, int(x)),
      });
      assert.equal(
        await evaluate(sltPermission, call("function fn(int256)", [-9n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(sltPermission, call("function fn(int256)", [0n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(sltPermission, call("function fn(int256)", [-10n])),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(sltPermission, call("function fn(int256)", [-11n])),
        Status.NotLessThan,
      );
    });

    it("eq(literal, capture) equals eq(capture, literal)", async () => {
      const permission = await storeCondition({
        shape,
        rule: eq(w32(42), x),
      });
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [42n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [43n])),
        Status.NotEqual,
      );
    });
  });

  describe("Capture against capture", () => {
    const a = capture();
    const b = capture();
    const twoWords = calldata(tuple(word({ as: a }), word({ as: b })));

    it("eq passes for two words holding the same value", async () => {
      const permission = await storeCondition({
        shape: twoWords,
        rule: eq(a, b),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256,uint256)", [7n, 7n]),
        ),
        Status.Ok,
      );
    });

    it("eq fails as NotEqual for two words that differ", async () => {
      const permission = await storeCondition({
        shape: twoWords,
        rule: eq(a, b),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256,uint256)", [7n, 8n]),
        ),
        Status.NotEqual,
      );
    });

    it("eq compares two buffers of different lengths as NotEqual", async () => {
      const bufA = capture();
      const bufB = capture();
      const shape = calldata(tuple(buffer({ as: bufA }), buffer({ as: bufB })));
      const permission = await storeCondition({
        shape,
        rule: eq(bufA, bufB),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,bytes)", ["0xdead", "0xdeadbeef"]),
        ),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,bytes)", ["0x01", "0x0001"]),
        ),
        Status.NotEqual,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,bytes)", ["0xdead", "0xdead"]),
        ),
        Status.Ok,
      );
    });

    it("gt / lt order two words", async () => {
      const gtPermission = await storeCondition({
        shape: twoWords,
        rule: gt(a, b),
      });
      assert.equal(
        await evaluate(
          gtPermission,
          call("function fn(uint256,uint256)", [10n, 5n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          gtPermission,
          call("function fn(uint256,uint256)", [5n, 5n]),
        ),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(
          gtPermission,
          call("function fn(uint256,uint256)", [5n, 10n]),
        ),
        Status.NotGreaterThan,
      );

      const ltPermission = await storeCondition({
        shape: twoWords,
        rule: lt(a, b),
      });
      assert.equal(
        await evaluate(
          ltPermission,
          call("function fn(uint256,uint256)", [5n, 10n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          ltPermission,
          call("function fn(uint256,uint256)", [5n, 5n]),
        ),
        Status.NotLessThan,
      );
      assert.equal(
        await evaluate(
          ltPermission,
          call("function fn(uint256,uint256)", [10n, 5n]),
        ),
        Status.NotLessThan,
      );
    });

    it("signed gt / lt order two words of opposite sign", async () => {
      const sgtPermission = await storeCondition({
        shape: twoWords,
        rule: gt(int(a), int(b)),
      });
      assert.equal(
        await evaluate(
          sgtPermission,
          call("function fn(int256,int256)", [1n, -1n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          sgtPermission,
          call("function fn(int256,int256)", [-1n, 1n]),
        ),
        Status.NotGreaterThan,
      );

      const sltPermission = await storeCondition({
        shape: twoWords,
        rule: lt(int(a), int(b)),
      });
      assert.equal(
        await evaluate(
          sltPermission,
          call("function fn(int256,int256)", [-1n, 1n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          sltPermission,
          call("function fn(int256,int256)", [1n, -1n]),
        ),
        Status.NotLessThan,
      );
    });

    it("eq with Interpretation.Uint and Interpretation.Int compares captures across widths in both positions", async () => {
      const small = capture();
      const full = capture();
      const shape = calldata(tuple(buffer({ as: small }), word({ as: full })));

      const eqUintLR = await storeCondition({
        shape,
        rule: eq(uint(small), uint(full)),
      });
      const eqUintRL = await storeCondition({
        shape,
        rule: eq(uint(full), uint(small)),
      });
      assert.equal(
        await evaluate(
          eqUintLR,
          call("function fn(bytes,uint256)", ["0xff", 255n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          eqUintRL,
          call("function fn(bytes,uint256)", ["0xff", 255n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          eqUintLR,
          call("function fn(bytes,uint256)", ["0xff", 254n]),
        ),
        Status.NotEqual,
      );

      const eqIntLR = await storeCondition({
        shape,
        rule: eq(int(small), int(full)),
      });
      const eqIntRL = await storeCondition({
        shape,
        rule: eq(int(full), int(small)),
      });
      assert.equal(
        await evaluate(
          eqIntLR,
          call("function fn(bytes,int256)", ["0xff", -1n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          eqIntRL,
          call("function fn(bytes,int256)", ["0xff", -1n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          eqIntLR,
          call("function fn(bytes,int256)", ["0x00ff", 255n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          eqIntLR,
          call("function fn(bytes,int256)", ["0xff", 255n]),
        ),
        Status.NotEqual,
      );
    });

    it("gt compares a 1-byte buffer against a word", async () => {
      const small = capture();
      const full = capture();
      const shape = calldata(tuple(buffer({ as: small }), word({ as: full })));
      const permission = await storeCondition({
        shape,
        rule: gt(small, full),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,uint256)", ["0xff", 254n]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,uint256)", ["0xff", 255n]),
        ),
        Status.NotGreaterThan,
      );
    });

    it("eq(x, x) passes", async () => {
      const x = capture();
      const permission = await storeCondition({
        shape: calldata(tuple(word({ as: x }))),
        rule: eq(x, x),
      });
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [123n])),
        Status.Ok,
      );
    });

    it("gt(x, x) fails as NotGreaterThan", async () => {
      const x = capture();
      const permission = await storeCondition({
        shape: calldata(tuple(word({ as: x }))),
        rule: gt(x, x),
      });
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [123n])),
        Status.NotGreaterThan,
      );
    });
  });

  describe("Zero captures", () => {
    const live = capture();
    const dead = capture();
    // Single-word calldata fits the first branch (`live`) and kills the second (`dead`)
    const shape = buffer(
      buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
      buffer({ leadingBytes: 4 }, tuple(word(), word({ as: dead }))),
    );
    const oneWord = concat(["0xaabbccdd", w32(7)]);

    it("fails as Malformed when only the left capture is zero", async () => {
      for (const rule of [eq(dead, live), gt(dead, live), lt(dead, 100n)]) {
        const permission = await storeCondition({ shape, rule });
        assert.equal(await evaluate(permission, oneWord), Status.Malformed);
      }
    });

    it("fails as Malformed when only the right capture is zero", async () => {
      for (const rule of [
        eq(live, dead),
        gt(live, dead),
        eq(w32(0xaa), dead),
      ]) {
        const permission = await storeCondition({ shape, rule });
        assert.equal(await evaluate(permission, oneWord), Status.Malformed);
      }
    });

    it("lets an enclosing Or pass on the other variant", async () => {
      const permission = await storeCondition({
        shape,
        rule: or(eq(live, dead), eq(live, w32(7))),
      });
      assert.equal(await evaluate(permission, oneWord), Status.Ok);
    });
  });

  describe("Oversized and empty captures", () => {
    const a = capture();
    const b = capture();
    const shape = calldata(tuple(buffer({ as: a }), buffer({ as: b })));
    const longBuf = `0x${"01".repeat(33)}` as const;

    it("gt fails as Malformed with a 33-byte buffer on the left", async () => {
      const permission = await storeCondition({ shape, rule: gt(a, b) });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,bytes)", [longBuf, "0x01"]),
        ),
        Status.Malformed,
      );
    });

    it("gt fails as Malformed with a 33-byte buffer on the right", async () => {
      const permission = await storeCondition({ shape, rule: gt(a, b) });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,bytes)", ["0xff", longBuf]),
        ),
        Status.Malformed,
      );
    });

    it("gt fails as Malformed with an empty buffer on the left or right", async () => {
      const permission = await storeCondition({ shape, rule: gt(a, b) });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,bytes)", ["0x", "0x01"]),
        ),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes,bytes)", ["0x01", "0x"]),
        ),
        Status.Malformed,
      );
    });
  });

  describe("Inside Some / Every", () => {
    it("compares an element against a top-level capture", async () => {
      const cap = capture();
      const items = capture();
      const item = capture();
      const shape = calldata(
        tuple(word({ as: cap }), array({ as: items }, word({ as: item }))),
      );
      const permission = await storeCondition({
        shape,
        rule: every(items, lt(item, cap)),
      });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256,uint256[])", [100n, [10n, 50n, 99n]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256,uint256[])", [100n, [10n, 100n]]),
        ),
        Status.NotLessThan,
      );
    });

    it("compares elements of two zipped arrays against each other", async () => {
      const mins = capture();
      const min = capture();
      const actuals = capture();
      const actual = capture();
      const shape = calldata(
        tuple(
          array({ as: mins }, word({ as: min })),
          array({ as: actuals }, word({ as: actual })),
        ),
      );
      const everyPermission = await storeCondition({
        shape,
        rule: every([mins, actuals], gt(actual, min)),
      });
      assert.equal(
        await evaluate(
          everyPermission,
          call("function fn(uint256[],uint256[])", [
            [10n, 20n],
            [11n, 25n],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          everyPermission,
          call("function fn(uint256[],uint256[])", [
            [10n, 20n],
            [11n, 20n],
          ]),
        ),
        Status.NotGreaterThan,
      );

      const somePermission = await storeCondition({
        shape,
        rule: some([mins, actuals], eq(actual, min)),
      });
      assert.equal(
        await evaluate(
          somePermission,
          call("function fn(uint256[],uint256[])", [
            [10n, 20n],
            [11n, 20n],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          somePermission,
          call("function fn(uint256[],uint256[])", [
            [10n, 20n],
            [11n, 21n],
          ]),
        ),
        Status.SomeViolation,
      );
    });
  });
});
