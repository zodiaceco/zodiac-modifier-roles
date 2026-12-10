import assert from "node:assert/strict";
import { after, describe, it } from "node:test";

import { concat } from "viem";

import { network } from "../../network.ts";
import { Status, call, encode, setup, w32 } from "../helpers.ts";
import { and, eq, gt, lt, or, some } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const ADDR_A = "0x00000000000000000000000000000000000000aa";
const ADDR_B = "0x00000000000000000000000000000000000000bb";

describe("Operator - Some", () => {
  after(async () => {
    await connection.close();
  });

  describe("Matching", () => {
    const fn = "function fn(uint256[])";
    const items = capture();
    const item = capture();
    const shape = calldata(tuple(array({ as: items }, word({ as: item }))));
    const rule = some(items, eq(item, w32(5)));

    it("passes when the first element matches", async () => {
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[5n, 1n, 2n]])),
        Status.Ok,
      );
    });

    it("passes when a middle element matches", async () => {
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 5n, 2n]])),
        Status.Ok,
      );
    });

    it("passes when the last element matches", async () => {
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n, 5n]])),
        Status.Ok,
      );
    });

    it("fails with SomeViolation when no element matches", async () => {
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n, 3n]])),
        Status.SomeViolation,
      );
    });

    it("fails with SomeViolation on an empty array", async () => {
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[]])),
        Status.SomeViolation,
      );
    });
  });

  describe("Element shapes", () => {
    it("static tuples ((uint256, address)[])", async () => {
      const fn = "function fn((uint256,address)[])";
      const items = capture();
      const pair = capture();
      const amount = capture();
      const addr = capture();
      const shape = calldata(
        tuple(
          array(
            { as: items },
            tuple({ as: pair }, word({ as: amount }), word({ as: addr })),
          ),
        ),
      );
      const rule = some(
        items,
        and(
          gt(amount, 10),
          eq(addr, encode("address", ADDR_B)),
          eq(pair, encode("(uint256,address)", [20n, ADDR_B])),
        ),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [5n, ADDR_A],
              [20n, ADDR_B],
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [20n, ADDR_A],
              [5n, ADDR_B],
            ],
          ]),
        ),
        Status.SomeViolation,
      );
    });

    it("buffers (bytes[]), opaque and decoded normal buffer", async () => {
      const fn = "function fn(bytes[])";
      const items = capture();
      const item = capture();

      // Opaque bytes[]
      let shape = calldata(tuple(array({ as: items }, buffer({ as: item }))));
      let scopeConfig = await storeScopeConfig({
        shape,
        rule: some(items, eq(item, "0xdeadbeef")),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [["0x", "0xaa", "0xdeadbeef"]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [["0x", "0xaa"]])),
        Status.SomeViolation,
      );

      // Normal buffer decoding an inner parameter list per element
      const innerWord = capture();
      shape = calldata(
        tuple(
          array(
            { as: items },
            buffer({ leadingBytes: 4 }, tuple(word({ as: innerWord }))),
          ),
        ),
      );
      scopeConfig = await storeScopeConfig({
        shape,
        rule: some(items, eq(innerWord, w32(42))),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              call("function inner(uint256)", [1n]),
              call("function inner(uint256)", [42n]),
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [[call("function inner(uint256)", [1n])]]),
        ),
        Status.SomeViolation,
      );
    });

    it("dynamic tuples ((uint256, bytes)[])", async () => {
      const fn = "function fn((uint256,bytes)[])";
      const items = capture();
      const pair = capture();
      const amount = capture();
      const payload = capture();
      const shape = calldata(
        tuple(
          array(
            { as: items },
            tuple({ as: pair }, word({ as: amount }), buffer({ as: payload })),
          ),
        ),
      );
      const rule = some(items, and(eq(amount, w32(2)), eq(payload, "0xbbbb")));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [1n, "0xaa"],
              [2n, "0xbbbb"],
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [2n, "0xaa"],
              [1n, "0xbbbb"],
            ],
          ]),
        ),
        Status.SomeViolation,
      );
    });
  });

  describe("Zip (multiple arrays)", () => {
    it("matches two arrays in lockstep (fails if only cross-index matches)", async () => {
      const fn = "function fn(uint256[],uint256[])";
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
      const rule = some([xs, ys], and(eq(x, w32(10)), eq(y, w32(20))));
      const scopeConfig = await storeScopeConfig({ shape, rule });

      // Index 1 matches both
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [1n, 10n],
            [2n, 20n],
          ]),
        ),
        Status.Ok,
      );
      // 10 is at index 0, 20 is at index 1 — must not match across indices
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [10n, 1n],
            [2n, 20n],
          ]),
        ),
        Status.SomeViolation,
      );
    });

    it("matches three arrays in lockstep", async () => {
      const fn = "function fn(bytes[],bytes[],bytes[])";
      const xs = capture();
      const x = capture();
      const ys = capture();
      const y = capture();
      const zs = capture();
      const z = capture();
      const shape = calldata(
        tuple(
          array({ as: xs }, buffer({ as: x })),
          array({ as: ys }, buffer({ as: y })),
          array({ as: zs }, buffer({ as: z })),
        ),
      );
      const rule = some(
        [xs, ys, zs],
        and(eq(x, "0xaa"), eq(y, "0xbb"), eq(z, "0xcc")),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            ["0x01", "0xaa"],
            ["0x02", "0xbb"],
            ["0x03", "0xcc"],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            ["0x01", "0xaa"],
            ["0x02", "0xbb"],
            ["0xcc", "0x03"],
          ]),
        ),
        Status.SomeViolation,
      );
    });

    it("mixes static and dynamic arrays", async () => {
      const fn = "function fn((uint256,bytes)[],uint256[])";
      const tuples = capture();
      const amount = capture();
      const data = capture();
      const scores = capture();
      const score = capture();
      const shape = calldata(
        tuple(
          array(
            { as: tuples },
            tuple(word({ as: amount }), buffer({ as: data })),
          ),
          array({ as: scores }, word({ as: score })),
        ),
      );
      const rule = some(
        [tuples, scores],
        and(eq(amount, w32(1)), eq(data, "0xff"), gt(score, 50)),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [1n, "0x00"],
              [1n, "0xff"],
            ],
            [10n, 100n],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [1n, "0x00"],
              [1n, "0xff"],
            ],
            [100n, 10n],
          ]),
        ),
        Status.SomeViolation,
      );
    });

    it("fails with SomeViolation on empty zipped arrays", async () => {
      const fn = "function fn(uint256[],uint256[])";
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
      const rule = some([xs, ys], and(eq(x, w32(1)), eq(y, w32(2))));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[], []])),
        Status.SomeViolation,
      );
    });

    it("fails with ArrayLengthMismatch when lengths differ", async () => {
      const fn2 = "function fn(uint256[],uint256[])";
      const xs = capture();
      const x = capture();
      const ys = capture();
      const y = capture();
      let shape = calldata(
        tuple(
          array({ as: xs }, word({ as: x })),
          array({ as: ys }, word({ as: y })),
        ),
      );
      let scopeConfig = await storeScopeConfig({
        shape,
        rule: some([xs, ys], eq(x, w32(1))),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn2, [[1n, 2n], [1n]])),
        Status.ArrayLengthMismatch,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn2, [[], [1n]])),
        Status.ArrayLengthMismatch,
      );

      // Third array differs
      const fn3 = "function fn(uint256[],uint256[],uint256[])";
      const zs = capture();
      const z = capture();
      shape = calldata(
        tuple(
          array({ as: xs }, word({ as: x })),
          array({ as: ys }, word({ as: y })),
          array({ as: zs }, word({ as: z })),
        ),
      );
      scopeConfig = await storeScopeConfig({
        shape,
        rule: some([xs, ys, zs], eq(x, w32(1))),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn3, [[1n], [1n], [1n, 2n]])),
        Status.ArrayLengthMismatch,
      );
    });
  });

  describe("Nesting & scope", () => {
    it("skips an element whose inner zipped arrays differ in length", async () => {
      const fn = "function fn(uint256[][],uint256[][])";
      const rowsA = capture();
      const rowA = capture();
      const cellA = capture();
      const rowsB = capture();
      const rowB = capture();
      const cellB = capture();
      const shape = calldata(
        tuple(
          array({ as: rowsA }, array({ as: rowA }, word({ as: cellA }))),
          array({ as: rowsB }, array({ as: rowB }, word({ as: cellB }))),
        ),
      );
      const rule = some(
        [rowsA, rowsB],
        some([rowA, rowB], and(eq(cellA, w32(7)), eq(cellB, w32(8)))),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      // Element 0's inner arrays mismatch in length; element 1 matches
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [[1n, 2n], [7n]],
            [[1n], [8n]],
          ]),
        ),
        Status.Ok,
      );
      // Every outer element mismatches in inner length -> SomeViolation
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [1n, 2n],
              [7n, 9n],
            ],
            [[1n], [8n]],
          ]),
        ),
        Status.SomeViolation,
      );
    });

    it("nests Some inside Some (uint256[][], bytes[][])", async () => {
      // uint256[][]
      const rows = capture();
      const row = capture();
      const cell = capture();
      let shape = calldata(
        tuple(array({ as: rows }, array({ as: row }, word({ as: cell })))),
      );
      let scopeConfig = await storeScopeConfig({
        shape,
        rule: some(rows, some(row, eq(cell, w32(7)))),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256[][])", [[[1n, 2n], [], [3n, 7n]]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256[][])", [[[1n], []]]),
        ),
        Status.SomeViolation,
      );

      // bytes[][]
      shape = calldata(
        tuple(array({ as: rows }, array({ as: row }, buffer({ as: cell })))),
      );
      scopeConfig = await storeScopeConfig({
        shape,
        rule: some(rows, some(row, eq(cell, "0xbeef"))),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes[][])", [[["0xaa"], ["0x", "0xbeef"]]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes[][])", [[["0xaa"], ["0xbb"]]]),
        ),
        Status.SomeViolation,
      );
    });

    it("reads outer captures alongside element captures", async () => {
      const fn = "function fn(uint256,uint256[])";
      const header = capture();
      const items = capture();
      const item = capture();
      const shape = calldata(
        tuple(word({ as: header }), array({ as: items }, word({ as: item }))),
      );
      const rule = some(items, and(eq(header, w32(99)), eq(item, w32(5))));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [99n, [1n, 5n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [1n, [1n, 5n]])),
        Status.SomeViolation,
      );
    });

    it("runs two Some checks over the same array in an And", async () => {
      const fn = "function fn(uint256[])";
      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, word({ as: item }))));
      const rule = and(
        some(items, eq(item, w32(1))),
        some(items, eq(item, w32(2))),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[2n, 1n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 3n]])),
        Status.SomeViolation,
      );
    });

    it("does not leak variant captures from element 0 into element 1", async () => {
      const fn = "function fn(bytes[])";
      const items = capture();
      const wordBranch = capture();
      const rawBranch = capture();
      const shape = calldata(
        tuple(
          array(
            { as: items },
            buffer(
              buffer({ leadingBytes: 0 }, tuple(word({ as: wordBranch }))),
              buffer({ as: rawBranch }),
            ),
          ),
        ),
      );
      // Element 0 (32 bytes) populates wordBranch = 10 and fails rawBranch == 0xdead;
      // element 1 (0xdead) passes rawBranch == 0xdead and must find wordBranch cleared
      const rule = some(
        items,
        and(eq(wordBranch, w32(10)), eq(rawBranch, "0xdead")),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[w32(10), "0xdead"]])),
        Status.SomeViolation,
      );
    });
  });

  describe("Variants & zero captures", () => {
    it("fails with Malformed on a zero array capture (single and zipped)", async () => {
      // Variant: branch 1 expects uint256[], branch 2 expects one word
      const items = capture();
      const item = capture();
      const fallback = capture();
      let shape = buffer(
        buffer(
          { leadingBytes: 4 },
          tuple(array({ as: items }, word({ as: item }))),
        ),
        buffer({ leadingBytes: 4 }, tuple(word({ as: fallback }))),
      );
      let scopeConfig = await storeScopeConfig({
        shape,
        rule: some(items, eq(item, w32(1))),
      });
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
        Status.Malformed,
      );

      // Zipped: first array captured, second array in a missed variant branch
      const otherItems = capture();
      const otherItem = capture();
      shape = calldata(
        tuple(
          array({ as: items }, word({ as: item })),
          buffer(
            buffer(
              { leadingBytes: 0 },
              tuple(array({ as: otherItems }, word({ as: otherItem }))),
            ),
            buffer({ leadingBytes: 0 }, tuple(word({ as: fallback }))),
          ),
        ),
      );
      scopeConfig = await storeScopeConfig({
        shape,
        rule: some([items, otherItems], eq(item, w32(1))),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256[],bytes)", [[1n], w32(7)]),
        ),
        Status.Malformed,
      );
    });

    it("allows Or to fall through a zero array capture to a surviving variant", async () => {
      const items = capture();
      const item = capture();
      const fallback = capture();
      const shape = buffer(
        buffer(
          { leadingBytes: 4 },
          tuple(array({ as: items }, word({ as: item }))),
        ),
        buffer({ leadingBytes: 4 }, tuple(word({ as: fallback }))),
      );
      const rule = or(some(items, eq(item, w32(1))), eq(fallback, w32(7)));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, concat(["0xaabbccdd", w32(7)])),
        Status.Ok,
      );
    });

    it("iterates an array captured inside a variant branch that fits", async () => {
      const items = capture();
      const item = capture();
      const fallback = capture();
      const shape = buffer(
        buffer(
          { leadingBytes: 4 },
          tuple(array({ as: items }, word({ as: item }))),
        ),
        buffer({ leadingBytes: 4 }, tuple(word({ as: fallback }))),
      );
      const rule = or(some(items, eq(item, w32(9))), eq(fallback, w32(7)));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256[])", [[1n, 9n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256[])", [[1n, 2n]])),
        Status.OrViolation,
      );
    });

    it("skips elements failing as Malformed on an inner variant and matches a later element", async () => {
      const fn = "function fn(bytes[])";
      const items = capture();
      const a1 = capture();
      const a2 = capture();
      const b1 = capture();
      const shape = calldata(
        tuple(
          array(
            { as: items },
            buffer(
              buffer(
                { leadingBytes: 4 },
                tuple(word({ as: a1 }), word({ as: a2 })),
              ),
              buffer({ leadingBytes: 4 }, tuple(word({ as: b1 }))),
            ),
          ),
        ),
      );
      const rule = some(items, and(eq(a1, w32(1)), lt(a2, 5)));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              call("function one(uint256)", [9n]),
              call("function two(uint256,uint256)", [1n, 3n]),
            ],
          ]),
        ),
        Status.Ok,
      );
    });
  });
});
