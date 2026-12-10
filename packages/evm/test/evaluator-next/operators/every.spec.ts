import assert from "node:assert/strict";
import { after, describe, it } from "node:test";

import { concat } from "viem";

import { network } from "../../network.ts";
import { Status, call, encode, setup, w32 } from "../helpers.ts";
import { and, eq, every, gt, lt, or, some } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

const ADDR_A = "0x00000000000000000000000000000000000000aa";
const ADDR_B = "0x00000000000000000000000000000000000000bb";

describe("Operator - Every", () => {
  after(async () => {
    await connection.close();
  });

  describe("Matching", () => {
    const fn = "function fn(uint256[])";
    const items = capture();
    const item = capture();
    const shape = calldata(tuple(array({ as: items }, word({ as: item }))));
    const rule = every(items, gt(item, 10));

    it("passes when all elements match", async () => {
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[11n, 20n, 100n]])),
        Status.Ok,
      );
    });

    it("passes on an empty array", async () => {
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, call(fn, [[]])), Status.Ok);
    });

    it("fails on the first, middle, or last mismatch and propagates child status", async () => {
      const scopeConfig = await storeScopeConfig({ shape, rule });
      for (const arr of [
        [5n, 20n, 30n],
        [20n, 10n, 30n],
        [20n, 30n, 0n],
      ]) {
        assert.equal(
          await evaluate(scopeConfig, call(fn, [arr])),
          Status.NotGreaterThan,
        );
      }
    });

    it("propagates OrViolation from a failing element", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: every(items, or(eq(item, w32(1)), eq(item, w32(2)))),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 3n]])),
        Status.OrViolation,
      );
    });

    it("reports the first failure's status when later elements fail differently", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: every(items, and(gt(item, 10), lt(item, 20))),
      });
      // Element 0 fails gt (5 <= 10), element 1 fails lt (25 >= 20)
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[5n, 25n]])),
        Status.NotGreaterThan,
      );
      // Reversed order reports NotLessThan
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[25n, 5n]])),
        Status.NotLessThan,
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
      const rule = every(
        items,
        and(gt(amount, 0), eq(addr, encode("address", ADDR_A))),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [1n, ADDR_A],
              [2n, ADDR_A],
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
              [1n, ADDR_A],
              [2n, ADDR_B],
            ],
          ]),
        ),
        Status.NotEqual,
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
        rule: every(items, eq(item, "0xaa")),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [["0xaa", "0xaa"]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [["0xaa", "0xbb"]])),
        Status.NotEqual,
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
        rule: every(items, gt(innerWord, 10)),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              call("function inner(uint256)", [11n]),
              call("function inner(uint256)", [42n]),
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
              call("function inner(uint256)", [11n]),
              call("function inner(uint256)", [5n]),
            ],
          ]),
        ),
        Status.NotGreaterThan,
      );
    });

    it("dynamic tuples ((uint256, bytes)[])", async () => {
      const fn = "function fn((uint256,bytes)[])";
      const items = capture();
      const amount = capture();
      const payload = capture();
      const shape = calldata(
        tuple(
          array(
            { as: items },
            tuple(word({ as: amount }), buffer({ as: payload })),
          ),
        ),
      );
      const rule = every(items, and(gt(amount, 0), eq(payload, "0xaa")));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [1n, "0xaa"],
              [2n, "0xaa"],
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
              [1n, "0xaa"],
              [2n, "0xbb"],
            ],
          ]),
        ),
        Status.NotEqual,
      );
    });
  });

  describe("Zip (multiple arrays)", () => {
    it("checks two arrays in lockstep (fails if only cross-index matches)", async () => {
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
      const rule = every(
        [xs, ys],
        or(
          and(eq(x, w32(1)), eq(y, w32(10))),
          and(eq(x, w32(2)), eq(y, w32(20))),
        ),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [1n, 2n],
            [10n, 20n],
          ]),
        ),
        Status.Ok,
      );
      // Swapped in the second array
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [1n, 2n],
            [20n, 10n],
          ]),
        ),
        Status.OrViolation,
      );
    });

    it("checks three arrays in lockstep", async () => {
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
      const rule = every(
        [xs, ys, zs],
        and(eq(x, "0xaa"), eq(y, "0xbb"), eq(z, "0xcc")),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            ["0xaa", "0xaa"],
            ["0xbb", "0xbb"],
            ["0xcc", "0xcc"],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            ["0xaa", "0xaa"],
            ["0xbb", "0xbb"],
            ["0xcc", "0xdd"],
          ]),
        ),
        Status.NotEqual,
      );
    });

    it("mixes static and dynamic arrays", async () => {
      const fn = "function fn((uint256,bytes)[],uint256[])";
      const tuples = capture();
      const amount = capture();
      const data = capture();
      const limits = capture();
      const limit = capture();
      const shape = calldata(
        tuple(
          array(
            { as: tuples },
            tuple(word({ as: amount }), buffer({ as: data })),
          ),
          array({ as: limits }, word({ as: limit })),
        ),
      );
      const rule = every(
        [tuples, limits],
        and(gt(amount, 0), eq(data, "0xff"), lt(limit, 100)),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [1n, "0xff"],
              [2n, "0xff"],
            ],
            [10n, 99n],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              [1n, "0xff"],
              [2n, "0xff"],
            ],
            [10n, 100n],
          ]),
        ),
        Status.NotLessThan,
      );
    });

    it("passes on empty zipped arrays", async () => {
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
      const rule = every([xs, ys], and(eq(x, w32(1)), eq(y, w32(2))));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(await evaluate(scopeConfig, call(fn, [[], []])), Status.Ok);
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
        rule: every([xs, ys], gt(x, 0)),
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
        rule: every([xs, ys, zs], gt(x, 0)),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn3, [[1n], [1n], [1n, 2n]])),
        Status.ArrayLengthMismatch,
      );
    });
  });

  describe("Nesting & scope", () => {
    it("nests Every inside Every and Some inside Every (uint256[][], bytes[][], zipped [][])", async () => {
      // Every(Every) on uint256[][]
      const rows = capture();
      const row = capture();
      const cell = capture();
      let shape = calldata(
        tuple(array({ as: rows }, array({ as: row }, word({ as: cell })))),
      );
      let scopeConfig = await storeScopeConfig({
        shape,
        rule: every(rows, every(row, gt(cell, 0))),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256[][])", [[[1n, 2n], [], [3n]]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256[][])", [[[1n], [0n]]]),
        ),
        Status.NotGreaterThan,
      );

      // Every(Some) on bytes[][] — empty inner array fails SomeViolation
      shape = calldata(
        tuple(array({ as: rows }, array({ as: row }, buffer({ as: cell })))),
      );
      scopeConfig = await storeScopeConfig({
        shape,
        rule: every(rows, some(row, eq(cell, "0xaa"))),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes[][])", [[["0x00", "0xaa"], ["0xaa"]]]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(bytes[][])", [[["0xaa"], []]]),
        ),
        Status.SomeViolation,
      );

      // Zipped uint256[][], uint256[][] with nested zipped Every
      const rowsA = capture();
      const rowA = capture();
      const cellA = capture();
      const rowsB = capture();
      const rowB = capture();
      const cellB = capture();
      shape = calldata(
        tuple(
          array({ as: rowsA }, array({ as: rowA }, word({ as: cellA }))),
          array({ as: rowsB }, array({ as: rowB }, word({ as: cellB }))),
        ),
      );
      scopeConfig = await storeScopeConfig({
        shape,
        rule: every(
          [rowsA, rowsB],
          every([rowA, rowB], and(gt(cellA, 0), lt(cellB, 10))),
        ),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256[][],uint256[][])", [
            [[1n, 2n], [3n]],
            [[5n, 6n], [7n]],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256[][],uint256[][])", [
            [[1n, 2n], [3n]],
            [[5n], [7n]],
          ]),
        ),
        Status.ArrayLengthMismatch,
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
      const rule = every(items, and(eq(header, w32(99)), gt(item, 0)));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [99n, [1n, 2n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [1n, [1n, 2n]])),
        Status.NotEqual,
      );
    });

    it("combines Every and Some over the same array in an And", async () => {
      const fn = "function fn(uint256[])";
      const items = capture();
      const item = capture();
      const shape = calldata(tuple(array({ as: items }, word({ as: item }))));
      const rule = and(
        every(items, gt(item, 0)),
        some(items, eq(item, w32(5))),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 5n, 2n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[0n, 5n]])),
        Status.NotGreaterThan,
      );
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[1n, 2n]])),
        Status.SomeViolation,
      );
    });
  });

  describe("Variants & zero captures", () => {
    it("fails with Malformed on a zero array capture (never vacuous Ok), single and zipped", async () => {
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
        rule: every(items, gt(item, 0)),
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
        rule: every([items, otherItems], gt(item, 0)),
      });
      assert.equal(
        await evaluate(
          scopeConfig,
          call("function fn(uint256[],bytes)", [[1n], w32(7)]),
        ),
        Status.Malformed,
      );
    });

    it("clears inner variant captures between elements (element 0 fits A, element 1 fits B)", async () => {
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
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: every(items, eq(a1, w32(1))),
      });
      // Element 0 sets a1 = 1; element 1 misses branch A so a1 must be zero
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              call("function two(uint256,uint256)", [1n, 2n]),
              call("function one(uint256)", [9n]),
            ],
          ]),
        ),
        Status.Malformed,
      );
    });

    it("passes when each element matches a different variant branch under Or", async () => {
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
      const rule = every(items, or(eq(a1, w32(1)), eq(b1, w32(9))));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [
            [
              call("function two(uint256,uint256)", [1n, 2n]),
              call("function one(uint256)", [9n]),
            ],
          ]),
        ),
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
      const rule = or(every(items, gt(item, 5)), eq(fallback, w32(7)));
      const scopeConfig = await storeScopeConfig({ shape, rule });
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256[])", [[6n, 9n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(scopeConfig, call("function fn(uint256[])", [[6n, 2n]])),
        Status.OrViolation,
      );
    });
  });
});
