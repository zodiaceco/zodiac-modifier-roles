import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import { concat } from "viem";

import { network } from "../../network.ts";
import { Status, call, encode, setup, w32 } from "../helpers.ts";
import { and, eq, every, gt, or, slice, some, uint } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { storeScopeConfig, evaluate } = await setup(connection);

/**
 * What a rule reads at each element of an iterated Array: the pointers
 * `AbiScanner.scanArrayElement` packs, compared byte for byte with the
 * element's own ABI encoding.
 */
describe("AbiScanner - element captures", () => {
  after(async () => {
    await connection.close();
  });

  describe("Static elements", () => {
    it("maps the element and its fields in place", async () => {
      const fn = "function fn(uint256,(uint256,(uint256,uint256))[])";
      const items = capture();
      const item = capture();
      const head = capture();
      const pair = capture();
      const last = capture();
      const shape = calldata(
        tuple(
          word(),
          array(
            { as: items },
            tuple(
              { as: item },
              word({ as: head }),
              tuple({ as: pair }, word(), word({ as: last })),
            ),
          ),
        ),
      );
      const at = (a: bigint, b: bigint, c: bigint) =>
        some(
          items,
          and(
            eq(item, encode("(uint256,(uint256,uint256))", [a, [b, c]])),
            eq(head, w32(a)),
            eq(pair, encode("(uint256,uint256)", [b, c])),
            eq(last, w32(c)),
          ),
        );
      const data = call(fn, [
        9n,
        [
          [1n, [2n, 3n]],
          [4n, [5n, 6n]],
          [7n, [8n, 9n]],
        ],
      ]);

      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(at(1n, 2n, 3n), at(4n, 5n, 6n), at(7n, 8n, 9n)),
      });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);

      // No element mixes fields of two neighbours
      const mixed = await storeScopeConfig({ shape, rule: at(1n, 5n, 6n) });
      assert.equal(await evaluate(mixed, data), Status.SomeViolation);
    });
  });

  describe("Dynamic elements", () => {
    const type = "(bytes,uint256,uint256[],bytes,(uint256,bytes))";
    const fn = `function fn(${type}[],uint256)`;
    const items = capture();
    const item = capture();
    const first = capture();
    const amount = capture();
    const numbers = capture();
    const second = capture();
    const nested = capture();
    const nestedBytes = capture();
    const shape = calldata(
      tuple(
        array(
          { as: items },
          tuple(
            { as: item },
            buffer({ as: first }),
            word({ as: amount }),
            array({ as: numbers }, word()),
            buffer({ as: second }),
            tuple({ as: nested }, word(), buffer({ as: nestedBytes })),
          ),
        ),
        word(),
      ),
    );

    type Element = readonly [
      `0x${string}`,
      bigint,
      readonly bigint[],
      `0x${string}`,
      readonly [bigint, `0x${string}`],
    ];
    // Tails of every length, so that no two elements share a layout
    const elements: Element[] = [
      ["0x", 1n, [], "0xaa", [10n, "0x"]],
      [`0x${"11".repeat(33)}`, 2n, [7n, 8n, 9n], "0x", [20n, "0xbbcc"]],
      ["0xdd", 3n, [5n], `0x${"22".repeat(64)}`, [30n, `0x${"33".repeat(32)}`]],
    ];
    const data = call(fn, [elements, 99n]);

    /** Passes if some element has every capture equal to those of `element`. */
    const at = (element: Element) =>
      some(
        items,
        and(
          eq(item, encode(type, element)),
          eq(first, element[0]),
          eq(amount, w32(element[1])),
          eq(numbers, encode("uint256[]", element[2])),
          eq(second, element[3]),
          eq(nested, encode("(uint256,bytes)", element[4])),
          eq(nestedBytes, element[4][1]),
        ),
      );

    it("maps every field of the first, a middle, and the last element", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(...elements.map(at)),
      });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);
    });

    it("maps a single element, which ends where the array does", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: every(items, eq(item, encode(type, elements[1]))),
      });
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[elements[1]], 99n])),
        Status.Ok,
      );
    });

    it("no element mixes fields of two neighbours", async () => {
      const [a, b] = elements;
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: at([a[0], a[1], b[2], a[3], a[4]]),
      });
      assert.equal(await evaluate(scopeConfig, data), Status.SomeViolation);
    });

    it("maps the elements of a sliced window", async () => {
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(
          slice(items, 1, every(items, gt(amount, 1n))),
          slice(items, 1, 2, every(items, eq(item, encode(type, elements[1])))),
          slice(items, -1, every(items, eq(second, elements[2][3]))),
        ),
      });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);
    });

    it("reads an element's fields after iterating the array inside it", async () => {
      const number = capture();
      const inner = calldata(
        tuple(
          array(
            { as: items },
            tuple(
              buffer({ as: first }),
              array({ as: numbers }, word({ as: number })),
              buffer({ as: second }),
            ),
          ),
        ),
      );
      const scopeConfig = await storeScopeConfig({
        shape: inner,
        rule: every(
          items,
          and(
            every(numbers, gt(number, 4n)),
            eq(first, "0xaa"),
            eq(second, "0xbbbb"),
          ),
        ),
      });
      const innerFn = "function fn((bytes,uint256[],bytes)[])";
      assert.equal(
        await evaluate(
          scopeConfig,
          call(innerFn, [
            [
              ["0xaa", [5n, 6n], "0xbbbb"],
              ["0xaa", [], "0xbbbb"],
              ["0xaa", [7n], "0xbbbb"],
            ],
          ]),
        ),
        Status.Ok,
      );
      assert.equal(
        await evaluate(
          scopeConfig,
          call(innerFn, [
            [
              ["0xaa", [5n, 6n], "0xbbbb"],
              ["0xaa", [7n, 4n], "0xbbbb"],
            ],
          ]),
        ),
        Status.NotGreaterThan,
      );
    });
  });

  describe("Nested arrays", () => {
    it("keeps each inner array's exact encoding when the outer array is sliced", async () => {
      const outer = capture();
      const inner = capture();
      const rows = [["0xaa", "0x"], [], ["0xbbcc"]] as const;
      const scopeConfig = await storeScopeConfig({
        shape: calldata(
          tuple(array({ as: outer }, array({ as: inner }, buffer())), buffer()),
        ),
        rule: and(
          ...rows.map((row, i) =>
            slice(
              outer,
              i,
              i + 1,
              every(outer, eq(inner, encode("bytes[]", row))),
            ),
          ),
        ),
      });

      const data = call("function fn(bytes[][],bytes)", [rows, "0xff"]);
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);
    });

    it("maps the elements of an array of dynamic arrays of dynamic tuples", async () => {
      const fn = "function fn((uint256,bytes)[][])";
      const outer = capture();
      const inner = capture();
      const entry = capture();
      const payload = capture();
      const shape = calldata(
        tuple(
          array(
            { as: outer },
            array(
              { as: inner },
              tuple({ as: entry }, word(), buffer({ as: payload })),
            ),
          ),
        ),
      );
      const rows = [
        [
          [1n, "0xaa"],
          [2n, "0xbbbb"],
        ],
        [],
        [[3n, `0x${"cc".repeat(40)}`]],
      ] as const;
      const data = call(fn, [rows]);

      const has = (row: number, n: bigint, bytes: `0x${string}`) =>
        some(
          outer,
          and(
            eq(inner, encode("(uint256,bytes)[]", rows[row])),
            some(
              inner,
              and(
                eq(entry, encode("(uint256,bytes)", [n, bytes])),
                eq(payload, bytes),
              ),
            ),
          ),
        );
      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(
          has(0, 1n, "0xaa"),
          has(0, 2n, "0xbbbb"),
          has(2, 3n, `0x${"cc".repeat(40)}`),
        ),
      });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);

      // An entry is not found in a row it does not belong to
      const misplaced = await storeScopeConfig({
        shape,
        rule: has(0, 3n, `0x${"cc".repeat(40)}`),
      });
      assert.equal(await evaluate(misplaced, data), Status.SomeViolation);
    });
  });

  describe("Buffers inside an element", () => {
    it("maps the parameters of a normal buffer", async () => {
      const fn = "function fn((uint256,bytes)[])";
      const items = capture();
      const callBytes = capture();
      const to = capture();
      const memo = capture();
      const shape = calldata(
        tuple(
          array(
            { as: items },
            tuple(
              word(),
              buffer(
                { as: callBytes, leadingBytes: 4 },
                tuple(word({ as: to }), buffer({ as: memo })),
              ),
            ),
          ),
        ),
      );
      const send = (n: bigint, bytes: `0x${string}`) =>
        call("function send(uint256,bytes)", [n, bytes]);
      const data = call(fn, [
        [
          [0n, send(1n, "0xaa")],
          [0n, send(2n, `0x${"bb".repeat(33)}`)],
        ],
      ]);
      const at = (n: bigint, bytes: `0x${string}`) =>
        some(
          items,
          and(eq(callBytes, send(n, bytes)), eq(to, w32(n)), eq(memo, bytes)),
        );

      const scopeConfig = await storeScopeConfig({
        shape,
        rule: and(at(1n, "0xaa"), at(2n, `0x${"bb".repeat(33)}`)),
      });
      assert.equal(await evaluate(scopeConfig, data), Status.Ok);
    });

    it("iterates an array inside the variant branch each element fits", async () => {
      const fn = "function fn(bytes[])";
      const items = capture();
      const whole = capture();
      const numbers = capture();
      const number = capture();
      const single = capture();
      const shape = calldata(
        tuple(
          array(
            { as: items },
            buffer(
              { as: whole },
              buffer(
                { leadingBytes: 4 },
                tuple(array({ as: numbers }, word({ as: number }))),
              ),
              buffer({ leadingBytes: 4 }, tuple(word({ as: single }))),
            ),
          ),
        ),
      );
      const many = (values: bigint[]) =>
        call("function many(uint256[])", [values]);
      const one = (v: bigint) => call("function one(uint256)", [v]);
      const rule = every(
        items,
        or(every(numbers, gt(number, 5n)), eq(single, w32(1))),
      );
      const scopeConfig = await storeScopeConfig({ shape, rule });

      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [[many([6n, 7n]), one(1n), many([8n]), one(1n)]]),
        ),
        Status.Ok,
      );
      // The array of the first element is gone once the second misses its
      // branch: nothing is left over to pass the check on its behalf
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[many([6n, 7n]), one(2n)]])),
        Status.OrViolation,
      );
      // The second element fits the first branch and fails its check
      assert.equal(
        await evaluate(
          scopeConfig,
          call(fn, [[many([6n, 7n]), many([6n, 5n])]]),
        ),
        Status.OrViolation,
      );

      // The variant's own payload is mapped whichever branch fits
      const payloads = await storeScopeConfig({
        shape,
        rule: and(
          some(items, eq(whole, many([6n, 7n]))),
          some(items, eq(whole, one(1n))),
        ),
      });
      assert.equal(
        await evaluate(payloads, call(fn, [[many([6n, 7n]), one(1n)]])),
        Status.Ok,
      );
    });

    it("maps the single Word of a normal buffer", async () => {
      const fn = "function fn(bytes[])";
      const items = capture();
      const x = capture();
      const shape = calldata(
        tuple(
          array({ as: items }, buffer({ leadingBytes: 0 }, word({ as: x }))),
        ),
      );

      const all = await storeScopeConfig({
        shape,
        rule: every(items, gt(uint(x), 5n)),
      });
      assert.equal(
        await evaluate(all, call(fn, [[w32(6), w32(7), w32(8)]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(all, call(fn, [[w32(6), w32(5), w32(8)]])),
        Status.NotGreaterThan,
      );
      assert.equal(await evaluate(all, call(fn, [[]])), Status.Ok);

      // An element that is not exactly one word
      assert.equal(
        await evaluate(all, call(fn, [[w32(6), concat([w32(7), "0x00"])]])),
        Status.Malformed,
      );
      assert.equal(
        await evaluate(all, call(fn, [[w32(6), "0x07"]])),
        Status.Malformed,
      );

      const any = await storeScopeConfig({
        shape,
        rule: some(items, eq(x, w32(8))),
      });
      assert.equal(
        await evaluate(any, call(fn, [[w32(6), w32(7), w32(8)]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(any, call(fn, [[w32(6), w32(7)]])),
        Status.SomeViolation,
      );
    });

    it("a Word branch and a Tuple branch of a variant do not leak from one element to the next", async () => {
      const fn = "function fn(bytes[])";
      const items = capture();
      const single = capture();
      const first = capture();
      const scopeConfig = await storeScopeConfig({
        shape: calldata(
          tuple(
            array(
              { as: items },
              buffer(
                buffer({ leadingBytes: 0 }, word({ as: single })),
                buffer({ leadingBytes: 4 }, tuple(word({ as: first }), word())),
              ),
            ),
          ),
        ),
        rule: every(items, or(eq(single, w32(7)), eq(first, w32(1)))),
      });
      const asTuple = (value: bigint) =>
        concat(["0xaabbccdd", w32(value), w32(2)]);

      assert.equal(
        await evaluate(scopeConfig, call(fn, [[w32(7), asTuple(1n), w32(7)]])),
        Status.Ok,
      );
      // The second element fits the Tuple branch only: `single` from the
      // first element is gone
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[w32(7), asTuple(9n)]])),
        Status.OrViolation,
      );
      // The second element fits the Word branch only: `first` from the
      // first element is gone
      assert.equal(
        await evaluate(scopeConfig, call(fn, [[asTuple(1n), w32(8)]])),
        Status.OrViolation,
      );
    });
  });
});
