# Semantics: what a permission means, and comparing permissions

A small predicate language over decoded ABI values (`Pred`), the
predicate each rule tree stands for (`compile`), a proof that
`Engine.evaluate` computes it, and a decidable, sound check that one
permission allows nothing another doesn't (`narrows`). Built on
[`Evaluate`](../Evaluate/README.md) (`evaluate_faithful`, the specification
walk `evaluateSpec`, the operator lemmas) and `EndToEnd/Pins.lean` (the pin
lint).

```
cd formal
lake build Semantics           # proofs
lake build semantics-model     # differential-testing driver (DiffSemantics.lean)
cd .. && bun test test/formal/semantics.spec.ts
```

Transcribed against `contracts-v3-next` at `cad7518b`. Every theorem below
depends on at most `propext`, `Classical.choice` and `Quot.sound` (checked
with `#print axioms`; no `sorry`).

## The language

`Pred` (`Pred.lean`). Terms are operands: a `Calldata` operand on shape node
`j` is the component of the call's value at `j`, at the element each
enclosing `all` / `any` is at and inside the open `slice` window; a
`Literal` its bytes; `Length`, `ReturnData` and the call context one word.

| `Pred`               | holds when                                                                                                |
| -------------------- | --------------------------------------------------------------------------------------------------------- |
| `eqRaw [l, r]`       | both read, and keccak256 of both agree: the same bytes up to a keccak256 collision on the two values read |
| `cmp op [l, r]`      | both read as words (`Uint` / `Int`, 1..32 bytes), and `l = r`, `l > r` or `l < r`, signed for `Int`       |
| `mask [v, m, e]`     | all three read, one non-zero length, `v[i] & m[i] = e[i]` for every byte                                  |
| `all arrs p`         | the (zipped) arrays have one length `n`, and `p` holds at every index `< n`                               |
| `any arrs p`         | the same, at some index `< n`                                                                             |
| `slice [t, s, e?] p` | `0 ≤ s ≤ e ≤ length` (negative `Int` bounds count back), and `p` holds in that window                     |
| `call ops p`         | the call (an oracle, `Env`) returns words `ws`, and `p` holds reading `ws`                                |
| `ratio ops`          | oracle atom: `WithinRatio` on what the operands read passes                                               |
| `allowance ops`      | oracle atom: a predicate `A` on what the operands read                                                    |
| `and ps`, `or ps`    | every / some `p`                                                                                          |
| `ff`                 | never (a node without the child its operator needs)                                                       |

The denotation `sem E A M ret S p` is a `Prop`: no statuses, no records, no
evaluation order, no short-circuit. It reads operands through a location
table `M`, so it is defined on the contract's table and on the
specification's; `denote E A R v p` is the predicate on the value `v` of
root shape `R` (the specification's table, `compAt`).

`compile : Rule → Pred` is node for node. `Equal` / `GreaterThan` /
`LessThan` become `eqRaw` when the left operand is `Raw` (as
`Engine._compare` decides), else `cmp`.

## What is proven

| Theorem                        | Statement                                                                                                                                                                                                                                                                                                                                                                 |
| ------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `sem_congr`                    | On the specification's table, a compiled rule that `Integrity`'s scoping accepts (`TreeT I r`) means the same at two tables with the same `Slice` windows and the same element bindings for the Arrays `I` iterated around it. So `Or` branches, `And` children and `Every` iterations can be read independently although evaluation threads its table through them.      |
| `eval_sem`, `evaluateSpec_sem` | For a rule tree `TreeT` accepts, whenever the value-level walk returns (no panic) with status `st`: `st = Ok` ⇒ `compile r` holds, reading each `allowance` atom as "some incoming records make that `WithinAllowance` pass" (`allowOK`); and for an allowance-free rule (`AllowFree`), `compile r` holds under any reading of the atoms ⇒ `st = Ok`.                     |
| `evaluate_sem`, `evaluate_iff` | **The contract computes the denotation.** For every condition `Integrity` accepts (`shapesOK`, `rulesOK`) and calldata that encodes a value `v` the shapes describe: if `Engine.evaluate` returns status `st` (does not panic), then `st = Ok` ⇒ `denote (compile r) v`, and for an allowance-free rule `st = Ok ⇔ denote (compile r) v`. From `evaluate_faithful`.       |
| `narrows_sound`                | **`narrows` is sound**: `narrows p q = true` ⇒ at every table (contract's or specification's), every return data, every environment and every reading of `allowance` atoms, `sem p ⇒ sem q`.                                                                                                                                                                              |
| `narrows_evaluate`             | **On the contract**: two conditions over the same shapes, both accepted by `Integrity`, the second allowance-free, with `narrows (compile r₁) (compile r₂)`: on every calldata that encodes a value the shapes describe, if `r₁` passes (from any records) and `r₂` does not panic, `r₂` passes (from any records).                                                       |
| `pins_narrows`                 | **The pin lint is an instance**: `pins x r` ⇒ `narrows (compile r) (pinPred x L)` for every `L ⊇ pinned x r`, where `pinPred x L` = `or [eqRaw [Calldata x, Literal l] \| l ∈ L]`.                                                                                                                                                                                        |
| `pins_sem`, `pins_value`       | Hence where a pinning rule holds, `x` reads bytes with the keccak256 of a pinned literal (any table); on calldata encoding `v`, a passing evaluation of an `Integrity`-accepted pinning rule reads at `x` a component of `v` whose bytes (`view`) are a pinned literal, or keccak256 collides on those bytes and the pinned literals (`CollisionIn`, as `pinsArg_value`). |

keccak256 is a parameter (`Env.keccak`) with no hypothesis: `eqRaw` means
what the contract checks (keccak256 of both sides agree), so none of the
theorems assumes anything about collisions. Where bytes matter
(`pins_value`), the alternative is a collision on the named inputs
(`CollisionIn`), as in `EndToEnd`.

### `narrows`

Decidable (a `Bool` function, `Narrows.lean`), tried in order:

- `q = and qs`: `p` narrows every `q'`;
- `p = or ps`: every `p'` narrows `q`; `p = and ps`: some `p'` narrows `q`;
- `q = or qs`: `p` narrows some `q'`;
- `all` / `any` / `slice` / `call` with the same operands: the children
  narrow; `ff` narrows anything;
- leaves: the same leaf (operands included); or the same subject (an
  operand read the same way: equal, or `Calldata` of one shape with one
  interpretation) against literals:
  - word comparisons by interval inclusion: `= a` ⇒ `= a`, `> b` if `a > b`,
    `< b` if `a < b`; `> a` ⇒ `> b` if `a ≥ b`; `< a` ⇒ `< b` if `a ≤ b`
    (signed for `Int`; literal on either side);
  - `Raw` `= lit` ⇒ `Raw` `= lit`. (Not ⇒ a `Bitmask` the literal
    satisfies: a `Raw` equality fixes the bytes only up to a keccak256
    collision, and every rule is sound for every `Env`.)

Not complete (e.g. `mask` ⇒ weaker `mask`, `all` ⇒ `any` on a non-empty
array, comparisons between two calldata operands, windows that contain one
another are not recognized); everything it says is proven.

## Tests

`test/formal/semantics.spec.ts` (generator `test/formal/evaluate-gen.ts`):
random shapes and canonical calldata, a random allowance-free rule `base`,
and a pair `(c₁, c₂)`: `c₂` a leaf of `base` loosened (a word comparison's
interval widened), `base` with an `Or` branch added,
both, `c₁ = And[base, extra]` with `c₂ = base`, `c₂ = c₁`; and pairs the
check should mostly reject: a leaf perturbed (literal ±0..2, operator and
side redrawn, `Bitmask` with a random expected value) and unrelated rules.
For each pair both conditions pass `Integrity` and `c₂` is allowance-free;
when the driver says `narrows`, both are stored with the real
`Evaluator.pack` and evaluated through `MockCore` on the canonical calldata
and three other canonical encodings: whenever `c₁` passes, `c₂` must pass
or panic.

With `SEMANTICS_SEEDS=8 SEMANTICS_CASES=300`: 1,609 pairs, `narrows` in
1,113 (every constructed weakening recognized; 59 of 270 perturbations;
none of 285 unrelated pairs), 4,452 evaluations, `c₁` passed in 569
(perturbations 16, loosened leaves 134), 0 violations (2 panics of `c₂`).
The default (3 × 100) runs in a few seconds.

A planted unsound rule (`= a` ⇒ `> b` also when `a = b`; its proof
replaced by `sorry` for the run) was caught: before the keccak256 change at
8 × 300 (seed 7: `Equal(Int literal L, Calldata 3)` passes,
`LessThan(L, Calldata 3)` does not), after it at 20 × 300 (2 seeds failed: `Equal(Uint literal L, Calldata 3)` / `LessThan(L, Calldata 3)`,
and the same leaf inside `Or[_, WithinRatio]`); reverted. The default
3 × 100 run may miss it.

## Not covered

- **Allowances in the "holds ⇒ passes" direction.** `WithinAllowance`
  depends on the records threaded through `And` / `Every`, so its truth is
  not a function of the value; the equivalence is for allowance-free rules,
  and a passing evaluation with allowances is only shown to satisfy the
  predicate with each atom read as `allowOK`. `narrows` treats allowance
  atoms syntactically (same operands), so `c₁` may contain them.
- **Oracles are oracles**: `call` and `ratio` are as `Env` answers;
  `narrows` compares them only syntactically.
- **Panics** (`WithinRatio` / `WithinAllowance` overflows, see
  `evaluate_panic`) are outside every statement ("if it returns").
- **Different shapes**: `narrows` compares conditions over the same shapes.
