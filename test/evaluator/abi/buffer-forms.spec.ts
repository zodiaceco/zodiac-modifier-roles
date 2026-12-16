import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat, encodeAbiParameters, parseAbiParameters } from "viem";
import type { Hex } from "viem";

import { network } from "../../network.ts";
import { Status, call, setup, tail, w32 } from "../helpers.ts";
import { and, eq, or } from "../rule.ts";
import { buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

describe("AbiScanner - buffer forms", () => {
  after(async () => {
    await connection.close();
  });

  describe("Opaque", () => {
    it("root captures the whole calldata, selector included", async () => {
      const data = call("function fn(uint256)", [7n]);
      const raw = capture();
      const shape = buffer({ as: raw });
      let rule = eq(raw, data);
      let scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);

      rule = eq(raw, w32(7));
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.NotEqual);
    });

    it("root captures empty calldata, and it is not a zero capture", async () => {
      const raw = capture();
      const shape = buffer({ as: raw });
      let rule = eq(raw, "0x");
      let scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.Ok);

      rule = eq(raw, "0x00");
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, "0x"), Status.NotEqual);
    });

    it("nested captures its raw payload", async () => {
      // Not ABI: nothing reads inside
      const payload = "0xdeadbeef00112233445566778899" as Hex;
      const raw = capture();
      const shape = calldata(tuple(buffer({ as: raw })));
      const rule = eq(raw, payload);
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", [payload])),
        Status.Ok,
      );
    });
  });

  describe("Normal", () => {
    it("root reads the parameter list after 4 leading bytes", async () => {
      const x = capture();
      const shape = buffer({ leadingBytes: 4 }, tuple(word({ as: x })));
      const rule = eq(x, w32(7));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
        Status.Ok,
      );
    });

    it("root reads the parameter list with no leading bytes", async () => {
      const x = capture();
      const shape = buffer({ leadingBytes: 0 }, tuple(word({ as: x })));
      const rule = eq(x, w32(7));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, w32(7)), Status.Ok);
      // With a selector prepended, the 4 extra bytes do not fit a single word
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
        Status.Malformed,
      );
    });

    it("nested reads an inner call, selector skipped", async () => {
      const inner = call("function g(uint256,bytes)", [7n, "0xaabb"]);
      const x = capture();
      const b = capture();
      const shape = calldata(
        tuple(
          buffer(
            { leadingBytes: 4 },
            tuple(word({ as: x }), buffer({ as: b })),
          ),
        ),
      );
      const rule = and(eq(x, w32(7)), eq(b, "0xaabb"));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", [inner])),
        Status.Ok,
      );
    });

    it("nested reads plain abi.encode data, no leading bytes", async () => {
      const inner = encodeAbiParameters(parseAbiParameters("uint256,bytes"), [
        7n,
        "0xaabb",
      ]);
      const x = capture();
      const b = capture();
      const shape = calldata(
        tuple(
          buffer(
            { leadingBytes: 0 },
            tuple(word({ as: x }), buffer({ as: b })),
          ),
        ),
      );
      const rule = and(eq(x, w32(7)), eq(b, "0xaabb"));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", [inner])),
        Status.Ok,
      );
    });

    it("captures its own payload, leading bytes included, alongside a field", async () => {
      const inner = call("function g(uint256)", [7n]);
      const field = capture();
      const outer = capture();
      const shape = calldata(
        tuple(
          buffer({ as: outer, leadingBytes: 4 }, tuple(word({ as: field }))),
        ),
      );
      const rule = and(eq(field, w32(7)), eq(outer, inner));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", [inner])),
        Status.Ok,
      );
    });

    it("reads a single Word directly without a Tuple wrapper", async () => {
      const x = capture();

      // Root with 4 leading bytes
      let scopeConfig = await storeScopeConfig({
        shape: calldata(word({ as: x })),
        rule: eq(x, w32(7)),
      });
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(8)])),
        Status.NotEqual,
      );
      // Short or trailing bytes are malformed
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", "0x0007"])),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7), "0x00"])),
        Status.Malformed,
      );

      // Nested with no leading bytes
      scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ leadingBytes: 0 }, word({ as: x })))),
        rule: eq(x, w32(42)),
      });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", [w32(42)])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [concat([w32(42), w32(0)])]),
        ),
        Status.Malformed,
      );
    });

    it("skips the leading bytes ahead of a single nested Word", async () => {
      const x = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(tuple(buffer({ leadingBytes: 3 }, word({ as: x })))),
        rule: eq(x, w32(9)),
      });
      const fn = "function fn(bytes)";
      assert.equal(
        await evaluate(scopeConfig, call(fn, [concat(["0x112233", w32(9)])])),
        Status.Ok,
      );
      // No leading bytes, or nothing behind them
      assert.equal(
        await evaluate(scopeConfig, call(fn, [w32(9)])),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, ["0x112233"])),
        Status.Malformed,
      );
    });
  });

  describe("Variant", () => {
    // Two readings of a payload: selector and two words, or one bare word
    const first = capture();
    const second = capture();
    const twoBranch = capture();
    const single = capture();
    const oneBranch = capture();
    const whole = capture();

    const twoWords = buffer(
      { as: twoBranch, leadingBytes: 4 },
      tuple(word({ as: first }), word({ as: second })),
    );
    const oneWord = buffer(
      { as: oneBranch, leadingBytes: 0 },
      tuple(word({ as: single })),
    );
    const shape = calldata(tuple(buffer({ as: whole }, twoWords, oneWord)));

    it("captures in the only branch that fits", async () => {
      const payload = w32(7);
      const data = call("function fn(bytes)", [payload]);
      let rule = eq(single, w32(7));
      let scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);

      rule = eq(first, w32(7));
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Malformed);

      rule = eq(second, w32(7));
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Malformed);
    });

    it("captures in both branches when both fit, each with its leadingBytes", async () => {
      // Both branches span 64 bytes: two bare words, or 32 leading bytes + one word
      const a = capture();
      const b = capture();
      const branchA = capture();
      const c = capture();
      const branchB = capture();
      const shape = calldata(
        tuple(
          buffer(
            buffer(
              { as: branchA, leadingBytes: 0 },
              tuple(word({ as: a }), word({ as: b })),
            ),
            buffer({ as: branchB, leadingBytes: 32 }, tuple(word({ as: c }))),
          ),
        ),
      );
      const payload = concat([w32(1), w32(2)]);
      const data = call("function fn(bytes)", [payload]);
      const rule = and(
        eq(a, w32(1)),
        eq(b, w32(2)),
        eq(c, w32(2)),
        eq(branchA, payload),
        eq(branchB, payload),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);
    });

    it("captures in no branch when none fit, and still fits", async () => {
      const data = call("function fn(bytes)", ["0x1234"]);
      let rule = eq(first, w32(7));
      let scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Malformed);

      rule = eq(single, w32(7));
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Malformed);

      rule = or(eq(first, w32(7)), eq(single, w32(7)));
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.OrViolation);
    });

    it("captures the variant's own payload when no branch fits", async () => {
      const rule = eq(whole, "0x1234");
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", ["0x1234"])),
        Status.Ok,
      );
    });

    it("captures a branch's own payload only when that branch fits", async () => {
      const payload = w32(7);
      const data = call("function fn(bytes)", [payload]);
      let rule = eq(oneBranch, payload);
      let scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);

      rule = eq(twoBranch, payload);
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Malformed);
    });

    it("accepts an opaque branch next to a normal one", async () => {
      const raw = capture();
      const x = capture();
      const shape = calldata(
        tuple(
          buffer(
            buffer({ as: raw }),
            buffer({ leadingBytes: 0 }, tuple(word({ as: x }))),
          ),
        ),
      );
      const data = call("function fn(bytes)", ["0x1234"]);
      let rule = eq(raw, "0x1234");
      let scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);

      rule = eq(x, w32(7));
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Malformed);
    });

    it("reads the root as a variant", async () => {
      const a = capture();
      const b = capture();
      const c = capture();
      const shape = buffer(
        buffer({ leadingBytes: 4 }, tuple(word({ as: a }), word({ as: b }))),
        buffer({ leadingBytes: 4 }, tuple(word({ as: c }))),
      );
      const data = concat(["0xaabbccdd", w32(7)]);
      let rule = eq(c, w32(7));
      let scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);

      rule = eq(a, w32(7));
      scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, data), Status.Malformed);
    });

    it("compares against a variant whose branch is a single static Word", async () => {
      const a = capture();
      const b = capture();
      const singleWord = capture();
      const shape = calldata(
        tuple(
          buffer(
            buffer(
              { leadingBytes: 4 },
              tuple(word({ as: a }), word({ as: b })),
            ),
            buffer({ leadingBytes: 0 }, word({ as: singleWord })),
          ),
        ),
      );
      const rule = or(
        and(eq(a, w32(1)), eq(b, w32(2))),
        eq(singleWord, w32(7)),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });

      // Matches the single-Word branch
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", [w32(7)])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call("function fn(bytes)", [w32(8)])),
        Status.OrViolation,
      );

      // Matches the Tuple branch (Word branch gets zeroed despite starting with 7)
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes)", [concat(["0xaabbccdd", w32(1), w32(2)])]),
        ),
        Status.Ok,
      );
      const wordOnly = await storeScopeConfig({
        shape,
        rule: eq(singleWord, w32(7)),
      });
      assert.equal(
        await evaluate(
          wordOnly,
          call("function fn(bytes)", [concat([w32(7), w32(2)])]),
        ),
        Status.Malformed,
      );
    });

    describe("nested", () => {
      // Outer branch: (uint256, bytes, bytes), whose first bytes is a variant
      const head = capture();
      const innerA = capture();
      const innerB = capture();
      const innerRaw = capture();
      const outerRaw = capture();
      const tailBytes = capture();

      const inner = buffer(
        buffer(
          { leadingBytes: 0 },
          tuple(word({ as: innerA }), word({ as: innerB })),
        ),
        buffer({ as: innerRaw }),
      );
      const shape = calldata(
        tuple(
          buffer(
            buffer(
              { leadingBytes: 0 },
              tuple(word({ as: head }), inner, buffer({ as: tailBytes })),
            ),
            buffer({ as: outerRaw }),
          ),
        ),
      );

      it("a misfit in an inner branch leaves the outer branch's captures", async () => {
        const payload = encodeAbiParameters(
          parseAbiParameters("uint256,bytes,bytes"),
          [9n, "0x1234", "0xaa"],
        );
        const data = call("function fn(bytes)", [payload]);
        let rule = and(
          eq(head, w32(9)),
          eq(innerRaw, "0x1234"),
          eq(tailBytes, "0xaa"),
          eq(outerRaw, payload),
        );
        let scopeConfig = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(scopeConfig, data), Status.Ok);
        // The inner branch of two words did not fit two bytes

        rule = eq(innerA, w32(0));
        scopeConfig = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(scopeConfig, data), Status.Malformed);

        rule = eq(innerB, w32(0));
        scopeConfig = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(scopeConfig, data), Status.Malformed);
      });

      it("a misfit outside the inner variant zeroes the whole outer branch", async () => {
        // The last bytes is out of bounds, after everything else was captured
        const payload = concat([
          w32(9),
          w32(0x60),
          w32(0xffff),
          tail("0x1234"),
        ]);
        const data = call("function fn(bytes)", [payload]);
        let rule = eq(head, w32(9));
        let scopeConfig = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(scopeConfig, data), Status.Malformed);

        rule = eq(innerRaw, "0x1234");
        scopeConfig = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(scopeConfig, data), Status.Malformed);

        rule = eq(tailBytes, "0x");
        scopeConfig = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(scopeConfig, data), Status.Malformed);

        rule = eq(outerRaw, payload);
        scopeConfig = await storeScopeConfig({ shape, rule });
        assert.equal(await evaluate(scopeConfig, data), Status.Ok);
      });
    });
  });
});
