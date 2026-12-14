# Typing: the integrity spec, and well-typed conditions don't go wrong

Two questions about `Integrity`, the check `Evaluator.pack` runs before a
condition is stored:

1. Does the contract implement `specs/integrity.md`? **Yes, exactly**:
   the spec, transcribed on its own, accepts the same conditions as the
   contract's transcription `Evaluate.integrityOK` (`integrity_spec`).
2. What can still go wrong at evaluation? On calldata that encodes a value
   the shapes describe, a condition the spec accepts fails as `Malformed`
   only through a data-dependent case (`malformed_cause`), and a decidable
   static check on the condition alone rules all of them out
   (`static_never_malformed`).

Built on `Evaluate` (`integrityOK`, the value-level walk `evaluateSpec`,
`evaluate_faithful`, the scope lemmas) and `DecoderFaithfulness` (`Desc`,
`integrity_wf`).

```
cd formal
lake build Typing              # proofs
lake build typing-model        # differential-testing driver (DiffTyping.lean)
cd .. && bun test test/formal/typing.spec.ts
```

Every theorem below depends on at most `propext`, `Classical.choice` and
`Quot.sound` (checked with `#print axioms`; no `sorry`).

## The spec (`Spec.lean`)

`IntegritySpec ns rs` is `specs/integrity.md` written from its text, not
from `Integrity.sol`: sets instead of bitmasks, scope from a node's
ancestors (`Anc`) instead of a scope array filled top-down, one clause per
row of the operator table with operand positions instead of the pattern
strings of `_match`, the children of a `Buffer` from the parent's side.
Section by section: `BFS` and the counts (§1), `ShapeNode` / `ShapesSpec`
(§2), `ByteOperand`, `WordOperand`, the `Length` rule (§3), `NodeSpec` (§4),
`Iterated`, `Sliced`, `InCall`, `OperandInScope` (§5), and the literal pool
offsets (§1, in `Packer`'s order).

Readings the text leaves open, and how the transcription reads them:

- "When `minRatio` and `maxRatio` are both `Literal`, at least one is
  non-zero": a literal is zero when all its bytes are zero, the empty
  literal included (`ZeroLiteral`).
- "An `Array` being iterated … cannot be iterated again or sliced inside its
  child": the `Some` / `Every` operands and the `Slice` target must not be
  an Array an ancestor iterates. Two operands of one `Some` over the same
  Array (`[A, A]`) are allowed (not "inside its child").
- A variant's "opaque/normal `Buffer`s": `Buffer`s with at most one child;
  a normal one's child is then held to its own row (`Tuple` or `Word`).

## What is proven

| Theorem                                             | Statement                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
| --------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `integrity_spec`                                    | **The contract implements the spec.** `integrityOK ns rs ↔ IntegritySpec ns rs`. Pieces: `shapes_iff` (§1, §2), `rules_iff` (§1, §3–§5, given the shapes in BFS order), `scope_iff` (the scope `_rule` hands node `i` is its ancestors' iterations, slices and calls), `encl_iff` (`_shapes`' `arrays` bits are the Arrays among a shape's ancestors), `node_iff` (one node), `match_*` (each pattern string as operand counts and positions), `isKind_*` (each kind letter of `_is`).                                                  |
| `malformed_cause`, `evaluate_malformed_cause`       | **Progress.** For a condition `Integrity` accepts and a value `v` its shapes describe: if the rules on `v` (`evaluateSpec`; `Engine.evaluate` on `v`'s calldata, by `evaluate_faithful`) end in `Malformed`, then some node of the rule tree, reached with its scope and open `Slice`s (`At`), at a table where every iterated Array is bound in range and every window ends inside its component (`Inv`), and with non-empty return data inside a `Call`, meets a data-dependent case (`SpecFault`, below).                            |
| `local_fault`                                       | On a node `Integrity` accepts, a `Malformed` of the node's own step (`LocalMal`: a leaf, the length check of `Some` / `Every`, the bounds of `Slice`, the operands of `Call`) is a `Fault` of what its operands read. Stated on the specification's table, for any state and any value (no `Desc`); the operator lemmas it rests on (`compare_mal`, `bitmask_mal`, `align_mal`, `withinRatio_mal`, `withinAllowance_mal`, `callExec_mal`, `lengths_mal`) are about the operands' reads alone, so they hold on the contract's table too. |
| `eval_mal`                                          | `Malformed` is made by a node's own step and only passed on: `And`, `Every`, `Slice`, `Call` pass a child's on; `Or` and `Some` turn it into `OrViolation` / `SomeViolation`. Finds the node and what it saw (`Found`).                                                                                                                                                                                                                                                                                                                 |
| `comp_or_cleared`                                   | **Missing components are cleared branches.** With the Array bindings on the way in range, node `j`'s component of the value exists, or a variant `Buffer` on the way has a branch holding `j` whose bytes are no value that branch describes (`ClearedAt`).                                                                                                                                                                                                                                                                             |
| `inv_init`, `inv_keep`, `inv_narrow`, `inv_scanAll` | The walk keeps `Inv`: `Some` / `Every` bind each Array below its (window's) element count, `Slice` opens windows inside the length it read, and what a child evaluation leaves (`spec_frame`) changes nothing in scope.                                                                                                                                                                                                                                                                                                                 |
| `static_never_malformed`                            | **Well-typed conditions don't go wrong.** For a condition `Integrity` accepts and `staticOK` accepts, and calldata encoding a value the shapes describe, `Engine.evaluate` never returns `Malformed`: for every environment (`Call` targets, adapters, allowances, keccak256, `to`, `value`, avatar) and every incoming records. `ex_static` / `ex_wide`: `Equal(Uint)` of a `uint256` argument and a literal passes the check; the same reading the whole calldata as a `Uint` does not.                                               |

### The data-dependent cases (`Fault.lean`, `Progress.lean`)

`SpecFault` (on the value) and `Fault` (on what a node reads, `Reads`):

| Disjunct                    | Case                                                                                             | In `specs/integrity.md` §6 |
| --------------------------- | ------------------------------------------------------------------------------------------------ | -------------------------- |
| `ClearedOperand` / `Unread` | a `Calldata` / `Length` operand on a node below a variant branch that does not fit (`ClearedAt`) | "Variant branches" (added) |
| `BadReturnIndex`            | a `ReturnData` index at or past the words the `Call` returned                                    | "Return index"             |
| `BadWidth`                  | a `Uint` / `Int` operand not 1 to 32 bytes; the `Raw` allowance key not 32 bytes                 | "Word widths"              |
| `BadAddress`                | a `Call` target or pricing adapter word at or above `2^160`                                      | "Addresses"                |
| `BadSelector`               | the `selector` of a `Call` (3+ operands) not 4 bytes                                             | "Selector width"           |
| `BadBitmask`                | `value`, `mask`, `expected` not of one non-zero length                                           | "`Bitmask` lengths"        |
| `BadBounds`                 | `Slice` bounds outside the length they cut, or a `Uint` bound with the top bit set               | "`Slice` bounds" (added)   |

Each is decidable on the node's reads (the driver decides them).

### The static check (`Static.lean`)

`staticOK ns rs` (a `Bool`) runs down the rule tree with `W`, the nodes a
`Slice` above narrows, and asks of each node:

- no `Calldata` / `Length` operand on a node inside a branch of a variant
  `Buffer` (`varAbove`);
- every `Uint` / `Int` operand, and the `Raw` allowance key, has a static
  width (`staticLen`) of 1..32 bytes (32 for the key): a `Literal`, a
  `Calldata` `Word` no `Slice` above narrows, or a 32-byte source;
- `Call` targets and pricing adapters are `Literal`s below `2^160`; a word
  from calldata can carry upper bytes even in canonical calldata;
- the `Call` selector is a 4-byte `Literal`;
- the three `Bitmask` operands have one non-zero static length;
- `ReturnData` operands read word 0 (a `Call` that passes returns at least
  one word);
- a `Slice` cuts a `Word` no `Slice` above narrows, with literal bounds
  that fit its 32 bytes.

It is sufficient, not necessary: a `Slice` of a `Buffer` or an `Array`
(its length is data), a variant-branch read, or a calldata address fail it
even when they would not go wrong on the calldata at hand.

## Spec and code

- **`Integrity.sol` and the spec agree** (`integrity_spec`), with the
  readings above. Nothing found that the contract accepts and the spec
  forbids, or the reverse.
- Examples for two of the `Malformed` cases §6 lists, both on canonical
  calldata of a condition `pack` accepts:
  - _A cleared variant branch._ Shapes: root variant `Buffer` with two
    normal branches, `(lead 4, Word)` and `(lead 4, Tuple(Word, Word))`;
    rule `Equal(Uint, Calldata <the first Word of the second branch>,
Literal 0x01)`; calldata `0xaabbccdd ++ word(5)` (fits only the first
    branch). `Malformed` (driver: `1 unread`).
  - _`Slice` bounds._ Shapes `f(uint256)`; rule
    `Slice(Calldata <the word>, Uint 40) { Equal(Raw, Calldata <the word>, 0x00) }`;
    any calldata. `Malformed` (`1 bounds`). Likewise `start` > `end`, a
    negative index past the start, or a `Uint` bound `≥ 2^255`.
- No contract behaviour disagreed with the model.

## Tests

`test/formal/typing.spec.ts` (driver `typing-model`, `MockEvalEcho` as a
`Call` target, `MockPricing` adapters):

1. **Static check against the contract.** Conditions drawn to pass the
   check (a generator in the spec file) and random conditions from
   `evaluate-gen.ts`, each with `Integrity` decided by the driver and stored
   with the real `Evaluator.pack`; evaluated through `MockCore` on the
   canonical calldata the literals were drawn from and on two other
   canonical encodings, with random `to`, `value` and incoming records.
   Whenever the driver says `staticOK`, the contract must not return
   `Malformed`.
2. **Where a `Malformed` comes from.** Random conditions from
   `evaluate-gen.ts` on canonical calldata. The driver runs a copy of the
   rule walk on the contract's table (test code) and decides the `Fault`
   disjuncts at every node whose own step is `Malformed`. Checked: the
   walk's status is the contract's; every such node has a disjunct
   (`local_fault`); every `Malformed` from the contract has such a node.

With `TYPING_SEEDS=4 TYPING_CASES=300`: 1,494 conditions passed the static
check (319 of them drawn by the random generator), 4,482 evaluations of
them, 0 `Malformed` (statuses spread over `Ok` and 17 failure statuses,
with panics); the conditions that failed the check returned `Malformed` in
1,338 of 2,475 evaluations. 3,408 classified evaluations, 1,378 `Malformed`,
1,901 `Malformed` nodes, every one with a fault (`width`, `bounds`,
`unread`, `bitmask`, `addr`, `selector`, and combinations), 0 differences.
The default run (3 × 100) takes a few seconds.

A planted change in the model (the static check without the variant-branch
rule) was caught (`static but Malformed`: `Equal(Uint)` of a node below a
variant branch, on calldata where that branch does not fit), and reverted.

## Not covered

- **Panics** are `Evaluate`'s (`evaluate_panic`): an overflow in
  `WithinRatio` / `WithinAllowance` reverts; `staticOK` does not rule it
  out.
- **Non-canonical calldata** is `Malformed` by design (`evaluate_malformed`);
  the theorems here are about calldata that encodes a value.
- **The `Malformed` node's reachability** is an existential (`At`, a table
  satisfying `Inv`), not a computed trace; the driver's tracing walk is
  test code.
- **Other statuses** (`CallNotAContract`, pricing failures,
  `ArrayLengthMismatch`, …) are ordinary failures and not classified here.
