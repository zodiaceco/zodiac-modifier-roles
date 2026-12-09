# Condition integrity

The rules a `Condition` must satisfy to be packed by `Evaluator.pack`.
A condition has two flat trees: `shapes` (`Shape[]`) and `rule` (`Rule[]`).

A violation in `shapes` (its layout in §1, and §2) reverts with
`IllFormedShape()`. A violation in `rule` (its layout in §1, and §3 to §5)
reverts with `IllFormedRule()`.

## 1. Layout

- **Node counts.** Both `shapes` and `rule` have `1` to `65,535` nodes (`uint16`).
- **Breadth-first order.** In both trees, every node `i > 0` has `parent < i`,
  and every node `i > 1` has `parent >= nodes[i - 1].parent`.
- **Operand and literal limits.**
  - A rule node has at most `255` operands (`uint8`).
  - The whole rule has at most `65,535` operands (`uint16`).
  - A `Literal` operand has at most `65,535` bytes (`uint16`), and its byte offset in the packed literal pool fits in `uint16` (`<= 65,535`).

## 2. Shape (`Shape`)

- **Root.** Node `0` is a `Buffer`.
- **Children by encoding.**

| Encoding | Children                                                                                |
| -------- | --------------------------------------------------------------------------------------- |
| `Word`   | none                                                                                    |
| `Tuple`  | `1+`                                                                                    |
| `Array`  | `1` (the element shape)                                                                 |
| `Buffer` | `0` (opaque), `1` `Tuple` or `Word` (normal), or `2+` opaque/normal `Buffer`s (variant) |

- **Arrays.** `shapes` has at most `256` `Array`s.

## 3. Operands

Two value kinds appear across operators:

- **Byte operand:** `Interpretation.Raw`, and not a sliced `Array`.
- **Word operand:** not a `Tuple` or an `Array`.

Both describe what a `Calldata` operand reads. Every other source is one
`32`-byte word (or the bytes of a `Literal`), so it is a word operand, and a
byte operand with `Raw`.

- **`Length` operand:** its `index` is the position of an `Array` or a
  `Buffer` in `shapes`. It reads the element count of the `Array`, or the
  byte length of the `Buffer`, as one `32`-byte word.

## 4. Operators (`Rule`)

| Operator                           | Operands   | Children |
| ---------------------------------- | ---------- | -------- |
| `And`, `Or`                        | none       | `1+`     |
| `Some`, `Every`                    | `1+`       | `1`      |
| `Slice`                            | `2` or `3` | `1`      |
| `Equal`, `GreaterThan`, `LessThan` | `2`        | none     |
| `Bitmask`                          | `3`        | none     |
| `WithinRatio`                      | `4`        | none     |
| `WithinAllowance`                  | `2`        | none     |
| `Call`                             | `2+`       | `1`      |
| `Add`, `Sub`, `Mul`, `DivUp`       | `2`        | `1`      |
| `Abs`                              | `1`        | `1`      |
| `Price`                            | `2`        | `1`      |

- **`Some`, `Every`:** each operand is a `Calldata` operand (`Raw`) of an `Array` shape.
- **`Slice` (`[target, start]` or `[target, start, end]`):**
  - `target` is a `Calldata` operand (`Raw`) of a `Word`, `Buffer`, or `Array`.
  - `start` and `end` are word operands with `Uint` or `Int`. Only `Int`
    bounds may be negative (counting back from the length); a `Uint` bound
    with the top bit set fails evaluation as `Malformed`.
- **`Equal`, `GreaterThan`, `LessThan` (`[left, right]`):**
  - `left` and `right` have the same `Interpretation`.
  - `GreaterThan` and `LessThan` use `Uint` or `Int`.
  - With `Raw` (`Equal`), both are byte operands; with `Uint` or `Int`, both
    are word operands.
- **`Bitmask` (`[value, mask, expected]`):** all 3 are byte operands.
- **`WithinRatio` (`[ref, rel, minRatio, maxRatio]`):**
  - All 4 are word operands with `Uint`.
  - A bound of `0` is disabled. When `minRatio` and `maxRatio` are both
    `Literal`, at least one is non-zero.
- **`WithinAllowance` (`[allowanceKey, amount]`):**
  - `allowanceKey` is a word operand with `Raw`.
  - `amount` is a word operand with `Uint`.
- **`Call`:**
  - `target` (`operands[0]`) is a word operand with `Uint` or `Raw`.
  - `2` operands (`[target, callData]`): `callData` is a byte operand.
  - `3+` operands (`[target, selector, arg0, ...]`): `selector` is a `4`-byte
    `Literal` (`Raw`); each `arg` is either a byte operand (`Raw`, dynamic
    `bytes`) or a word operand (`Uint` or `Int`, static word).
- **`Add`, `Mul`, `DivUp` (`[a, b]`):**
  - `a` and `b` are word operands with `Uint`.
  - When the `b` of a `DivUp` is a `Literal`, it is non-zero.
- **`Sub` (`[a, b]`):** `a` and `b` are word operands with `Uint` or `Int`,
  in any mix.
- **`Abs` (`[value]`):** `value` is a word operand with `Int`.
- **`Price` (`[adapter, params]`):**
  - `adapter` is a `Literal` (`Raw`) of `20` bytes.
  - `params` is a byte operand.

`Add`, `Sub`, `Mul`, `DivUp`, `Abs`, and `Price` are the value operators:
each computes one `32`-byte word and binds it for its child (§5).

## 5. Scope

Scope flows down the rule tree. The root receives the top-level scope: nothing
iterated, nothing sliced, no return data, no locals. A node's operands are
checked in the scope the node receives. `Some`, `Every`, `Slice`, `Call`, and
the value operators then extend that scope for their child (`children[0]`) and
the whole subtree below it. `And` and `Or` pass their scope to every child
unchanged.

- **Shape index.** The `index` of every `Calldata` and `Length` operand is the
  position of a shape in `shapes`. Any shape can be read, the root included.
- **Array elements.** A shape inside an `Array` is only in scope inside `Some`
  or `Every` over that `Array` (and each outer `Array` around it), for
  `Calldata` and `Length` operands alike. An `Array` being iterated by `Some`
  or `Every` cannot be iterated again or sliced inside its child.
- **Sliced arrays.** Inside a `Slice` over an `Array`, a `Calldata` operand of
  that `Array` can only be passed to `Some` or `Every`, or as `target` of a
  nested `Slice`. A `Length` operand of it is not restricted, and reads the
  element count of the slice.
- **Return data.** `ReturnData` operands are only in scope inside a `Call`'s
  child, and read the return of the nearest enclosing `Call`. Their `index` is
  a zero-based word index into that return, not a position in `shapes`.
- **Locals.** Each value operator binds one local for its child. A `Local`
  operand reads the local of a value operator around its node: its `index`
  counts those value operators from the outermost (`0`), and is below their
  number. A value operator's own operands cannot read the local it binds.

## 6. Left to evaluation

These depend on calldata or return data, so they are not integrity rules, even
when the operand is a `Literal`. `pack` accepts them and evaluation reports
`Status.Malformed`.

- **Word widths.** A word operand is exactly `32` bytes with `Raw`, and `1` to
  `32` bytes with `Uint` or `Int`.
- **`Bitmask` lengths.** `value`, `mask`, and `expected` have the same non-zero
  length.
- **Return index.** A `ReturnData` index is below the number of words the
  `Call` returned.

The value operators leave these to evaluation too, each with its own status:

- **Value ranges.** The result of an `Add` or a `Mul` fits `uint256`. The
  result of a `Sub` is not below zero and fits `uint256` when either operand
  is `Uint`, and fits `int256` when both are `Int`. Evaluation reports
  `Status.ValueOutOfRange` otherwise.
- **Divisor.** The `b` of a `DivUp` that is not a `Literal` is non-zero.
  Evaluation reports `Status.DivisionByZero` otherwise.
