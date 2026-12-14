# Evaluate: the rule engine of `evaluator-next`

What `Engine` does with a condition once `AbiScanner` has recorded where
the calldata's components are: the rule walk (`And`, `Or`, `Some`,
`Every`, `Slice`, `Call`), every operator, operand reading, consumption
threading and panics. Built on `DecoderFaithfulness` (the scanner, the ABI
spec, `scan_locations`, `scanElement_good`) and `Allowance` (`Units`,
`WithinAllowance._consume`).

```
cd formal
lake build Evaluate            # proofs
lake build evaluate-model      # differential-testing driver (DiffEvaluate.lean)
cd .. && bun test test/formal/evaluate.spec.ts
```

Transcribed from `contracts-v3-next` at `cad7518b`. Every theorem below
depends on at most `propext`, `Classical.choice` and `Quot.sound` (checked
with `#print axioms`; no `sorry`).

## The model

| File             | Transcribes                                                                                                                                                                |
| ---------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Types.lean`     | `Status`, `Operator`, `Source`, `Interpretation`, the flat rule array and the tree `Packer` lays out (`buildR`), the environment (`Env`: call context, keccak256, oracles) |
| `Operand.lean`   | `OperandValue` (`asBytes`, `asWord`, `asUint`, `asInt`, `asAddress`, `asBytes4`)                                                                                           |
| `Leaves.lean`    | `_compare`, `_bitmask`, `Units.align` / `_price`, `WithinRatio`, `WithinAllowance` (with `Allowance.consume`), `Call.execute` / `_encode`, the bounds of `Slice.narrow`    |
| `Engine.lean`    | `Engine.evaluate`, `_evaluate`, `_logical`, `_iterate`, `_slice`, `_call`, `Slice.narrow`, `scanArrayElement`, `Evaluator.evaluate`                                        |
| `Integrity.lean` | `Integrity._rule`, `_node`, `_match`, `_is`, `_inScope` (`rulesOK`, `integrityOK`)                                                                                         |
| `Spec.lean`      | not a transcription: the same walk reading the ABI **value** (`compAt`, `evaluateSpec`)                                                                                    |

The walk is written once over an abstract location table (`Mem`): the
contract's (`engine`: the `Loc` the scanner fills for the shapes the rules
read, `Slice` narrowing a slot
in place, `scanArrayElement` overwriting element slots) and the
specification's (`spec`: element bindings and `Slice` windows over the
value). `none` is a panic, which reverts the whole evaluation.

Deviations (each file lists its own):

- **The rule tree, not the packed bytes.** Rules, operands and literals are
  the tree `Packer` flattens (`buildR`, as `DecoderFaithfulness.build` for
  shapes); that the packed buffer reads back as that tree (child blocks,
  operand blocks, literals) is proven in `ConditionPacking` (`read_rule`,
  `read_operand`), and the differential test runs the real `Packer`.
- **External calls are oracles** (`Env`): `code` (code size non-zero),
  `staticcall` (`none` when it reverts), `accruedAllowance` (a balance; Core's
  never reverts). keccak256 is a parameter.
- **`asWord` is a function of `asBytes`** (the contract reads the same slot,
  literal or word directly; tested).
- **Sets for bitmasks** in `Integrity`'s scope (`iterated`, `sliced`,
  `arrays`); one bit per Array, at most 256 (tested against `pack`).
- A node `Integrity` rejects can make the contract read past its operands or
  recurse into itself (`firstChild` of a leaf); the model reads a missing
  operand as failed and a missing child as a revert.
- The call context is given: `ConditionPacking.read_header` proves the
  header and that `HAS_FROM` is set exactly when a rule reads the avatar;
  the `avatar()` call itself is not modelled.

## What is proven

**Faithful evaluation and rule scoping** (`Faithful.lean`, with
`Scope`, `Slots`, `Link`, `Relate`, `Unique`)

| Theorem                      | Statement                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
| ---------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `evaluate_faithful`          | **The engine reads the current value.** For every condition `Integrity` accepts and every calldata that is the content of a value `v` the shapes describe, `Engine.evaluate` returns exactly what the walk returns on `v` itself (`evaluateSpec`): same status, same records, panics alike. There, a `Calldata` operand on node `j` reads `bytesOf` the component of `v` at `j` (`compAt`: its ABI encoding, or the content of a `bytes` value / nested calldata), at the element each enclosing `Some` / `Every` is at (absolute index: window start + iteration index), cut to the open `Slice` window; a `Length` operand that component's element count or byte length (the window's under a `Slice`); a cleared variant branch reads nothing (`Malformed`). So no operand ever reads a stale element slot of another iteration, an element of an Array no enclosing `Some` / `Every` iterates, or an unset slot other than a cleared variant branch. |
| `evaluate_malformed`         | Calldata that encodes no value the shapes describe is `Malformed` (`strict_reading`).                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     |
| `enc_inj`, `content_inj`     | **ABI decoding is unique**: two values a shape describes with the same encoding (a `Buffer`: the same content) are equal. Makes "the value of the calldata", and which value a fitting variant branch reads, well defined.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| `elem_rel`                   | `scanArrayElement` on an in-scope Array not yet iterated records, for the element's nodes, the element the specification binds (`scanElement_good`), and leaves every other in-scope slot alone.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          |
| `scope_elem`, `inScope_tree` | `Integrity._inScope` (every enclosing Array iterated) puts a node in the tree's scope; an in-scope node below an Array means that Array is iterated.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |

The proof uses of `Integrity` exactly: `_inScope` for every `Calldata` /
`Length` operand, and for `Some` / `Every` operands "an Array, not already
iterated" (`c`). Nothing else (`TreeT`, derived from `rulesOK` by
`treeT_of_ok`).

**Operators** (`Operators.lean`), in terms of the bytes their operands read

| Theorem                                   | Statement                                                                                                                                                                                                                                                                            |
| ----------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `wordOf_raw`, `wordOf_uint`, `wordOf_int` | A `Raw` word is the value of exactly 32 bytes; a `Uint` operand of 1..32 bytes their big-endian value; an `Int` operand of 1..32 bytes their two's-complement value (`sval`). A short slice and a padded literal compare as the same number.                                         |
| `compare_raw`, `compare_word`             | `Equal` `Raw` passes iff both read and keccak256 agree; `Uint` / `Int` iff both read as words and compare (signed by the left operand's interpretation).                                                                                                                             |
| `bitmask_ok`                              | `Bitmask` passes iff all three read, share one non-zero length, and `value[i] & mask[i] = expected[i]` bytewise (`bitmaskLoop_eq`: the contract's loop over 32-byte words computes that).                                                                                            |
| `bounds_ok`, `narrow_plain`, `narrow_arr` | `Slice` bounds: signed `start` / `end` (default: the length), negative ones counted back from the length, `0 ≤ start ≤ end ≤ length`, else `Malformed`; the narrowed slot reads bytes `[start, end)` of what it read, or element range `[start0 + start, start0 + end)` of an Array. |
| `length_reads`                            | `Length` reads the element count / byte length as one word.                                                                                                                                                                                                                          |
| `lengths_ok`                              | Zipped Arrays: `Some` / `Every` reach their child only when every Array operand has a slot of one length.                                                                                                                                                                            |
| `iterate_every_ok`, `iterate_some_ok`     | `Every` passes only if its child passed on every element, in order, records threaded; `Some` only if it passed on some element, from the incoming records.                                                                                                                           |

**Consumption threading** (`Threading.lean`; `EndToEnd/Consume.lean`)

| Theorem                                   | Statement                                                                                                                                                                                                                                              |
| ----------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `withinAllowance_spec`                    | A passing `WithinAllowance` node (≤ 6 operands) is `Allowance.withinAllowance` on the key and spend it read (`spendOf`).                                                                                                                               |
| `eval_steps`                              | When a rule passes, its records are the incoming ones after `Allowance.consumeAll` over the spends of the passing path: `And` / `Every` thread, each `Or` branch / `Some` element restarts from the node's incoming records. For every location table. |
| `evaluate_steps`, `evaluate_consumptions` | For conditions `Integrity` accepts: the same for `Engine.evaluate`, and so (`Allowance.consumeAll_ok`) one record per key, none overdrawn, each key's record the accrued balance at the first touch plus the sum of that key's charges.                |

**Panics** (`Panics.lean`)

| Theorem                                                                           | Statement                                                                                                                                                                                                                               |
| --------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `evaluate_panic`                                                                  | On a condition `Integrity` accepts and records not overdrawn (Core's), evaluation reverts only at a `WithinRatio` or `WithinAllowance` node, by an overflow.                                                                            |
| `align_panic`, `scaleDecimals_none`, `withinRatio_panic`, `withinAllowance_panic` | Exactly which products: `10 ** gap` for a decimal gap ≥ 78, the scaled amount, the amount times its price, the other side times `1e18` or its price; `relativeAmount * 10000` against `referenceAmount * bound` when that bound is set. |
| `logical_panic`                                                                   | A panic in a branch is not caught by `Or` (nor `Some`): it reverts the whole evaluation.                                                                                                                                                |
| `eval_records_wf`                                                                 | Evaluation keeps records not overdrawn, on every outcome.                                                                                                                                                                               |

`Call` targets and pricing adapters without code, reverting, or returning
the wrong size give a status (`callExec`, `priceOf` return `Except Status`),
never a revert.

## Contract behaviour worth knowing

No disagreement between the model and the contract was found. Two
behaviours the proofs make explicit (both intended, fail-closed):

- **Overflow panics escape `Or` / `Some`.** `Or[WithinRatio(ref = 1,
rel = 2^243, minRatio = 5000, maxRatio = 0), Equal(...)]`:
  `rel * 10000 ≥ 2^256` panics and reverts the call even when the second
  branch would pass. Likewise decimals with a gap ≥ 78 (any amount, even 0),
  and the `Units.align` cases in the `Allowance` README.
- `Integrity` accepts `Some` / `Every` over the same Array twice
  (`[A, A]`); both scan the same element (proven harmless: `elem_rel` does
  not need the Arrays to differ).

## Tests

`test/formal/evaluate.spec.ts` (generator `test/formal/evaluate-gen.ts`,
`MockEvalEcho` as a `Call` target):

1. Random conditions `Integrity` accepts: random shapes, and a third of the
   cases calldata with Arrays at the top (half of those a `Slice` window
   iterated at once); rules over `And` / `Or`, `Some` / `Every` (zipped,
   over sliced Arrays), `Slice` (negative and out-of-range bounds), `Call`
   (echo, reverting, wrong-size, no-code targets; raw calldata or
   selector + arguments), comparisons in all interpretations, `Bitmask`,
   `WithinRatio` and `WithinAllowance` (decimals, `MockPricing` adapters at
   several prices including 0, reverting / wrong-size / no-code adapters,
   the unpriced literal). Literals are drawn from what the calldata holds
   (scan and every array element), so comparisons pass as often as they
   fail. Each condition is stored with the real `Evaluator.pack` and
   evaluated through `MockCore` on its canonical calldata, a corruption of
   it and another canonical calldata, with random allowances and incoming
   records; compared: status, returned records, panic.
2. `Integrity` (through `Evaluator.pack`) against `integrityOK`, on each
   generated condition and on a one-field mutation of it.

With `EVALUATE_SEEDS=4 EVALUATE_CASES=400`: 1,537 stored conditions,
6,148 evaluations, 0 differences. Every status was reached (`Ok` 752,
`Malformed` 3,455, each of the other 18 at least 3 times) and 126 panics.
3,200 `Integrity` comparisons (1,076 rejected), 0 differences. The default
(3 × 120) runs in a few seconds.

A planted change in the model (`Slice` on an Array not shifting the
window's start) was caught (`contract 0 … / lean 7`, `SomeViolation`), and
reverted.

## Not covered

- **The packed buffer** is `ConditionPacking`'s; here the tree is taken as
  `Packer` lays it out. Not covered anywhere: the `avatar()` call,
  `PointerWithoutCode` / `UnsupportedVersion`, and the empty-buffer
  pass-through of `Evaluator.evaluate`.
- **Oracles are oracles.** What a `Call` target, a pricing adapter or
  `accruedAllowance` return is taken as given (a manipulable price is out
  of scope, see `Allowance`).
- **Gas.** Out-of-gas reverts, memory growth.
- **Values within a word** (as in `DecoderFaithfulness`): a `Word`
  describes any 32 bytes.
