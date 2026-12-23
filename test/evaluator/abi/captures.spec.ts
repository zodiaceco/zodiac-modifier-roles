import assert from "node:assert/strict";
import { after, describe, it } from "node:test";
import {
  concat,
  encodeAbiParameters,
  parseAbiParameters,
  stringToHex,
} from "viem";

import { network } from "../../network.ts";
import { Status, call, encode, setup, w32 } from "../helpers.ts";
import { and, eq, every, from, len, or, to, uint, value } from "../rule.ts";
import { array, buffer, calldata, capture, tuple, word } from "../shape.ts";

const connection = await network.create();
const { core, storeCondition, evaluate } = await setup(connection);

describe("AbiScanner - captures", () => {
  after(async () => {
    await connection.close();
  });

  describe("Word", () => {
    const fn = "function fn(uint256,uint256,uint256)";
    const data = call(fn, [1n, 2n, 3n]);

    it("captures the first parameter", async () => {
      const a = capture();
      const shape = calldata(tuple(word({ as: a }), word(), word()));
      const rule = eq(a, w32(1));
      const permission = await storeCondition({ shape, rule });
      assert.equal(await evaluate(permission, data), Status.Ok);
    });

    it("captures a middle parameter", async () => {
      const b = capture();
      const shape = calldata(tuple(word(), word({ as: b }), word()));
      const rule = eq(b, w32(2));
      const permission = await storeCondition({ shape, rule });
      assert.equal(await evaluate(permission, data), Status.Ok);
    });

    it("captures the last parameter", async () => {
      const c = capture();
      const shape = calldata(tuple(word(), word(), word({ as: c })));
      const rule = eq(c, w32(3));
      const permission = await storeCondition({ shape, rule });
      assert.equal(await evaluate(permission, data), Status.Ok);
    });

    it("captures a word inside a static tuple", async () => {
      const inner = capture();
      const outer = capture();
      const shape = calldata(
        tuple(tuple(word(), word({ as: inner })), word({ as: outer })),
      );
      const rule = and(eq(inner, w32(2)), eq(outer, w32(3)));
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn((uint256,uint256),uint256)", [[1n, 2n], 3n]),
        ),
        Status.Ok,
      );
    });

    it("captures a word inside a dynamic tuple", async () => {
      const inner = capture();
      const outer = capture();
      const shape = calldata(
        tuple(tuple(buffer(), word({ as: inner })), word({ as: outer })),
      );
      const rule = and(eq(inner, w32(2)), eq(outer, w32(3)));
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn((bytes,uint256),uint256)", [["0xaabb", 2n], 3n]),
        ),
        Status.Ok,
      );
    });
  });

  describe("Tuple", () => {
    it("keeps the full width of an uncaptured static subtree", async () => {
      const group = capture();
      const last = capture();
      const memo = capture();
      const shape = calldata(
        tuple(
          tuple({ as: group }, tuple(word(), word()), word({ as: last })),
          buffer({ as: memo }),
        ),
      );
      const encoded = encode("((uint256,uint256),uint256)", [[1n, 2n], 3n]);
      const rule = and(eq(group, encoded), eq(last, w32(3)), eq(memo, "0xaa"));
      const permission = await storeCondition({ shape, rule });

      const data = call("function fn(((uint256,uint256),uint256),bytes)", [
        [[1n, 2n], 3n],
        "0xaa",
      ]);
      assert.equal(await evaluate(permission, data), Status.Ok);
    });

    it("captures a static tuple in place", async () => {
      const pair = capture();
      const shape = calldata(
        tuple(word(), tuple({ as: pair }, word(), word()), word()),
      );
      const rule = eq(pair, encode("(uint256,uint256)", [2n, 3n]));
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256,(uint256,uint256),uint256)", [
            1n,
            [2n, 3n],
            4n,
          ]),
        ),
        Status.Ok,
      );
    });

    it("captures a dynamic tuple, heads and tails", async () => {
      const pair = capture();
      const shape = calldata(
        tuple(tuple({ as: pair }, word(), buffer()), word()),
      );
      const rule = eq(pair, encode("(uint256,bytes)", [1n, "0xdeadbeef"]));
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn((uint256,bytes),uint256)", [
            [1n, "0xdeadbeef"],
            2n,
          ]),
        ),
        Status.Ok,
      );
    });

    it("captures nested tuples, static and dynamic, inside a tuple", async () => {
      const stat = capture();
      const dyn = capture();
      const outer = capture();
      const shape = calldata(
        tuple(
          tuple(
            { as: outer },
            tuple({ as: stat }, word(), word()),
            buffer(),
            tuple({ as: dyn }, buffer(), word()),
          ),
        ),
      );
      const rule = and(
        eq(stat, encode("(uint256,uint256)", [1n, 2n])),
        eq(dyn, encode("(bytes,uint256)", ["0xbbbb", 3n])),
        eq(
          outer,
          encode("((uint256,uint256),bytes,(bytes,uint256))", [
            [1n, 2n],
            "0xaa",
            ["0xbbbb", 3n],
          ]),
        ),
      );
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(((uint256,uint256),bytes,(bytes,uint256)))", [
            [[1n, 2n], "0xaa", ["0xbbbb", 3n]],
          ]),
        ),
        Status.Ok,
      );
    });

    it("captures a tuple and one of its fields at once", async () => {
      const a = capture();
      const b = capture();
      const whole = capture();
      const shape = calldata(
        tuple(tuple({ as: whole }, word({ as: a }), buffer({ as: b }))),
      );
      const rule = and(
        eq(a, w32(7)),
        eq(b, "0xdeadbeef"),
        eq(whole, encode("(uint256,bytes)", [7n, "0xdeadbeef"])),
      );
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn((uint256,bytes))", [[7n, "0xdeadbeef"]]),
        ),
        Status.Ok,
      );
    });
  });

  describe("Array", () => {
    it("captures an array of words from the count word on", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, word()), word()));
      const rule = eq(xs, encode("uint256[]", [1n, 2n, 3n]));
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256[],uint256)", [[1n, 2n, 3n], 4n]),
        ),
        Status.Ok,
      );
    });

    it("captures an array of static tuples", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, tuple(word(), word()))));
      const rule = eq(
        xs,
        encode("(uint256,uint256)[]", [
          [1n, 2n],
          [3n, 4n],
        ]),
      );
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn((uint256,uint256)[])", [
            [
              [1n, 2n],
              [3n, 4n],
            ],
          ]),
        ),
        Status.Ok,
      );
    });

    it("captures an array of bytes, heads and tails", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, buffer()), word()));
      const rule = eq(xs, encode("bytes[]", ["0xaa", "0x", "0xbbbb"]));
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes[],uint256)", [["0xaa", "0x", "0xbbbb"], 4n]),
        ),
        Status.Ok,
      );
    });

    it("captures an array of dynamic tuples", async () => {
      const xs = capture();
      const shape = calldata(tuple(array({ as: xs }, tuple(word(), buffer()))));
      const rule = eq(
        xs,
        encode("(uint256,bytes)[]", [
          [1n, "0xaa"],
          [2n, "0xbbbb"],
        ]),
      );
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn((uint256,bytes)[])", [
            [
              [1n, "0xaa"],
              [2n, "0xbbbb"],
            ],
          ]),
        ),
        Status.Ok,
      );
    });

    it("captures an empty array", async () => {
      const xs = capture();
      let shape = calldata(tuple(array({ as: xs }, word()), word()));
      const rule = eq(xs, w32(0));
      let permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(uint256[],uint256)", [[], 4n]),
        ),
        Status.Ok,
      );

      shape = calldata(tuple(array({ as: xs }, buffer()), word()));
      permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(bytes[],uint256)", [[], 4n]),
        ),
        Status.Ok,
      );
    });
  });

  describe("Buffer", () => {
    const fn = "function fn(bytes,uint256)";
    const payload = capture();
    const shape = calldata(tuple(buffer({ as: payload }), word()));

    it("captures the payload without length word or padding", async () => {
      const rule = eq(payload, "0xdeadbeef");
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(permission, call(fn, ["0xdeadbeef", 1n])),
        Status.Ok,
      );
    });

    it("captures an empty payload", async () => {
      const rule = eq(payload, "0x");
      const permission = await storeCondition({ shape, rule });
      assert.equal(await evaluate(permission, call(fn, ["0x", 1n])), Status.Ok);
    });

    it("captures a 32-byte payload", async () => {
      const rule = eq(payload, `0x${"ab".repeat(32)}`);
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(permission, call(fn, [`0x${"ab".repeat(32)}`, 1n])),
        Status.Ok,
      );
    });

    it("captures a 33-byte payload", async () => {
      const rule = eq(payload, `0x${"ab".repeat(33)}`);
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(permission, call(fn, [`0x${"ab".repeat(33)}`, 1n])),
        Status.Ok,
      );
    });

    it("captures a payload longer than 65,535 bytes, and one that starts after it", async () => {
      const long = capture();
      const after = capture();
      const permission = await storeCondition({
        shape: calldata(tuple(buffer({ as: long }), buffer({ as: after }))),
        rule: and(eq(len(long), 70_000n), eq(after, "0xbb")),
      });
      const longFn = "function fn(bytes,bytes)";
      const filler = (size: number) => `0x${"cc".repeat(size)}` as const;
      assert.equal(
        await evaluate(permission, call(longFn, [filler(70_000), "0xbb"])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call(longFn, [filler(70_000), "0xcc"])),
        Status.NotEqual,
      );
      // 65,536 bytes fewer
      assert.equal(
        await evaluate(permission, call(longFn, [filler(4_464), "0xbb"])),
        Status.NotEqual,
      );
    });

    it("captures a string", async () => {
      const rule = eq(payload, stringToHex("hello"));
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call("function fn(string,uint256)", ["hello", 1n]),
        ),
        Status.Ok,
      );
    });
  });

  describe("Parent → child", () => {
    it("Tuple → Word, static Tuple, dynamic Tuple, Array, Buffer", async () => {
      const w = capture();
      const st = capture();
      const dt = capture();
      const arr = capture();
      const buf = capture();
      const shape = calldata(
        tuple(
          tuple(
            word({ as: w }),
            tuple({ as: st }, word(), word()),
            tuple({ as: dt }, word(), buffer()),
            array({ as: arr }, word()),
            buffer({ as: buf }),
          ),
        ),
      );
      const rule = and(
        eq(w, w32(1)),
        eq(st, encode("(uint256,uint256)", [2n, 3n])),
        eq(dt, encode("(uint256,bytes)", [4n, "0xaa"])),
        eq(arr, encode("uint256[]", [5n, 6n])),
        eq(buf, "0xbbbb"),
      );
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call(
            "function fn((uint256,(uint256,uint256),(uint256,bytes),uint256[],bytes))",
            [[1n, [2n, 3n], [4n, "0xaa"], [5n, 6n], "0xbbbb"]],
          ),
        ),
        Status.Ok,
      );
    });

    it("Array → Word, static Tuple, dynamic Tuple, Array, Buffer", async () => {
      const a1 = capture();
      const a2 = capture();
      const a3 = capture();
      const a4 = capture();
      const a5 = capture();
      const shape = calldata(
        tuple(
          array({ as: a1 }, word()),
          array({ as: a2 }, tuple(word(), word())),
          array({ as: a3 }, tuple(word(), buffer())),
          array({ as: a4 }, array(word())),
          array({ as: a5 }, buffer()),
        ),
      );
      const rule = and(
        eq(a1, encode("uint256[]", [1n])),
        eq(a2, encode("(uint256,uint256)[]", [[2n, 3n]])),
        eq(a3, encode("(uint256,bytes)[]", [[4n, "0xaa"]])),
        eq(a4, encode("uint256[][]", [[5n], [6n, 7n]])),
        eq(a5, encode("bytes[]", ["0xbbbb"])),
      );
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call(
            "function fn(uint256[],(uint256,uint256)[],(uint256,bytes)[],uint256[][],bytes[])",
            [[1n], [[2n, 3n]], [[4n, "0xaa"]], [[5n], [6n, 7n]], ["0xbbbb"]],
          ),
        ),
        Status.Ok,
      );
    });

    it("Buffer → Tuple → Word, static Tuple, dynamic Tuple, Array, Buffer", async () => {
      const inner = encodeAbiParameters(
        parseAbiParameters(
          "uint256,(uint256,uint256),(uint256,bytes),uint256[],bytes",
        ),
        [1n, [2n, 3n], [4n, "0xaa"], [5n, 6n], "0xbbbb"],
      );
      const w = capture();
      const st = capture();
      const dt = capture();
      const arr = capture();
      const buf = capture();
      const whole = capture();
      const shape = calldata(
        tuple(
          buffer(
            { as: whole, leadingBytes: 0 },
            tuple(
              word({ as: w }),
              tuple({ as: st }, word(), word()),
              tuple({ as: dt }, word(), buffer()),
              array({ as: arr }, word()),
              buffer({ as: buf }),
            ),
          ),
        ),
      );
      const rule = and(
        eq(w, w32(1)),
        eq(st, encode("(uint256,uint256)", [2n, 3n])),
        eq(dt, encode("(uint256,bytes)", [4n, "0xaa"])),
        eq(arr, encode("uint256[]", [5n, 6n])),
        eq(buf, "0xbbbb"),
        eq(whole, inner),
      );
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(permission, call("function fn(bytes)", [inner])),
        Status.Ok,
      );
    });
  });

  describe("Several captures", () => {
    const fn = "function fn(address,uint256,bytes,uint256[],(uint256,bytes))";
    const address = "0x00000000000000000000000000000000000000aa";

    it("captures every parameter of a mixed signature", async () => {
      const addr = capture();
      const num = capture();
      const data = capture();
      const arr = capture();
      const tup = capture();
      const shape = calldata(
        tuple(
          word({ as: addr }),
          word({ as: num }),
          buffer({ as: data }),
          array({ as: arr }, word()),
          tuple({ as: tup }, word(), buffer()),
        ),
      );
      const rule = and(
        eq(addr, concat([`0x${"00".repeat(12)}`, address])),
        eq(num, w32(2)),
        eq(data, "0xaa"),
        eq(arr, encode("uint256[]", [3n, 4n])),
        eq(tup, encode("(uint256,bytes)", [5n, "0xbbbb"])),
      );
      const permission = await storeCondition({ shape, rule });
      assert.equal(
        await evaluate(
          permission,
          call(fn, [address, 2n, "0xaa", [3n, 4n], [5n, "0xbbbb"]]),
        ),
        Status.Ok,
      );
    });

    it("leaves uncaptured parameters unread by the rule", async () => {
      const num = capture();
      const shape = calldata(
        tuple(
          word(),
          word({ as: num }),
          buffer(),
          array(word()),
          tuple(word(), buffer()),
        ),
      );
      const rule = eq(num, w32(2));
      const permission = await storeCondition({ shape, rule });
      for (const args of [
        [address, 2n, "0xaa", [3n, 4n], [5n, "0xbbbb"]],
        [address, 2n, "0x", [], [0n, "0x"]],
        [address, 2n, "0xffffff", [9n], [9n, "0x99"]],
      ]) {
        assert.equal(await evaluate(permission, call(fn, args)), Status.Ok);
      }
    });
  });

  describe("Capture slots", () => {
    it("a shape with no captures evaluates a rule of context operands only", async () => {
      const currentAvatar = await core.read.avatar();
      const permission = await storeCondition({
        shape: buffer(),
        rule: and(eq(to, from), eq(uint(value), 5n)),
      });
      assert.equal(
        await evaluate(permission, "0x", { to: currentAvatar, value: 5n }),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, "0x", { to: currentAvatar, value: 6n }),
        Status.NotEqual,
      );
    });

    it("255 captures: the last one is read", async () => {
      const caps = Array.from({ length: 255 }, () => capture());
      const [firstWord, ...restWords] = caps.map((c) => word({ as: c }));
      const shape = calldata(tuple(firstWord, ...restWords));
      const permission = await storeCondition({
        shape,
        rule: and(eq(caps[0], w32(1)), eq(caps[254], w32(255))),
      });
      const data = concat([
        "0x11223344",
        ...Array.from({ length: 255 }, (_, i) => w32(i + 1)),
      ]);
      assert.equal(await evaluate(permission, data), Status.Ok);

      const badData = concat([
        "0x11223344",
        ...Array.from({ length: 254 }, (_, i) => w32(i + 1)),
        w32(256),
      ]);
      assert.equal(await evaluate(permission, badData), Status.NotEqual);
    });

    it("a capture inside an array element is bound per element", async () => {
      const xs = capture();
      const elem = capture();
      const permission = await storeCondition({
        shape: calldata(tuple(array({ as: xs }, word({ as: elem })))),
        rule: every(xs, eq(elem, w32(7))),
      });
      assert.equal(
        await evaluate(permission, call("function fn(uint256[])", [[7n, 7n]])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call("function fn(uint256[])", [[7n, 8n]])),
        Status.NotEqual,
      );
    });

    it("a capture sits in a failed variant branch, other captures still read", async () => {
      const live = capture();
      const dead = capture();
      const permission = await storeCondition({
        shape: buffer(
          buffer({ leadingBytes: 4 }, tuple(word({ as: live }))),
          buffer({ leadingBytes: 4 }, tuple(word(), word({ as: dead }))),
        ),
        rule: or(eq(dead, w32(42)), eq(live, w32(42))),
      });
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [42n])),
        Status.Ok,
      );
      assert.equal(
        await evaluate(permission, call("function fn(uint256)", [43n])),
        Status.OrViolation,
      );
    });
  });
});
