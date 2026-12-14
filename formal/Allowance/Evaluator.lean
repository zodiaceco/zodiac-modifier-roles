import Allowance.Core

/-!
# Allowances, Evaluator side: transcription

Transcribed from `contracts/evaluator-next/` at `cad7518b`
(`contracts-v3-next`):

* `price`: `Units._price` after the adapter call: a `Literal` `address(0)`
  adapter is unpriced (`1e18`); otherwise the adapter's outcome, a
  failing status (`PricingAdapterNotAContract`, `...Reverted`,
  `...InvalidResult`) or the returned word, with `0` failing as
  `PricingAdapterZeroPrice`.
* `align`: `Units.align(amount, 1, ...)` as `WithinAllowance.evaluate`
  calls it, with 0, 2 or 4 unit operands: none; input and balance
  decimals; decimals and an adapter for the amount. Checked arithmetic: an
  overflow in `10 ** e`, `a *= ...`, `a *= price` or `b * ONE` is a panic.
* `charge`: `WithinAllowance.evaluate` up to `_consume`:
  `_ceilDiv(a, b)` of the aligned pair.
* `consume`: `WithinAllowance._consume`: find the first record with the
  key (or start one from `accruedAllowance`), fail `AllowanceExceeded` if
  the amount exceeds `balance - consumed` (a checked `uint128`
  subtraction: a panic if `consumed > balance`), else replace the record,
  or append one, in a copy of the list (`_shallowCopy`, `upd`).
* `consumeAll`: the `WithinAllowance` nodes on the evaluated path, in
  order. `Engine` threads `ctx.consumptions` through `And`, `Every` and
  across an unwrapped batch (Core passes each transaction's result to the
  next), and restarts each `Or` / `Some` branch from the incoming list, so
  a passing evaluation's list is `consumeAll` over the passing branches'
  nodes in evaluation order.

Deviations:

* Operand values (key, amount, decimals, adapter outcome) are given; how
  they are read (`OperandValue`, `Malformed`) is not modelled. Operand
  counts are 2, 4 or 6 (`Integrity`: `wu|uu|ub`).
* `consume` adds `amount` without the `uint128(amount)` cast and the
  checked `uint128` addition. Both are no-ops once the amount fits
  (`amount ≤ balance - consumed`) and `balance < 2^128` (a `uint128`
  field): `consume_words`.
* The tree (`And`/`Or`/...) is not modelled here: a path is the list of
  `(key, spend)` the passing evaluation charged. A panic on a branch that
  would have failed reverts the whole evaluation; the path model has no
  such branch (see the README).
-/

namespace Allowance

def W : Nat := 2 ^ 256

/-- Checked `a * b`: `none` is a panic. -/
def mul? (a b : Nat) : Option Nat := if a * b < W then some (a * b) else none

/-- Checked `10 ** e`: `none` is a panic. `10 ** e` overflows exactly when
    `e ≥ 78` (`Allowance.pow10_lt_W_iff`); testing `e` keeps the driver
    from computing `10^e` for a huge `e` read from calldata. -/
def pow10? (e : Nat) : Option Nat := if e < 78 then some (10 ^ e) else none

/-- `Units.ONE`. -/
def ONE : Nat := 10 ^ 18

/-- How a call to a pricing adapter can fail (`Units._price`). -/
inductive AdapterFail where
  /-- No code at the address (also `address(0)` read from calldata). -/
  | notAContract
  /-- The staticcall reverted (or has no `getPrice`). -/
  | reverted
  /-- The return data is not 32 bytes. -/
  | invalidResult
deriving DecidableEq, Repr

def AdapterFail.status : AdapterFail → Status
  | .notAContract => .notAContract
  | .reverted => .reverted
  | .invalidResult => .invalidResult

/-- A pricing adapter operand pair. -/
inductive Adapter where
  /-- `Literal` `address(0)`: unpriced. -/
  | unpriced
  /-- The adapter's outcome: a failure, or the 32-byte word it returned. -/
  | returns (r : Except AdapterFail Nat)
deriving Repr

/-- The unit operands of a `WithinAllowance`. -/
inductive Units where
  /-- 2 operands: the amount is in balance units. -/
  | plain
  /-- 4 operands: `inputDecimals`, `balanceDecimals`. -/
  | decimals (di db : Nat)
  /-- 6 operands: decimals and a pricing adapter. -/
  | priced (di db : Nat) (ad : Adapter)
deriving Repr

/-- A `WithinAllowance` node's amount and units. -/
structure Spend where
  amount : Nat
  units : Units
deriving Repr

/-- `Units._price`, from the adapter's outcome. -/
def price : Adapter → Except Status Nat
  | .unpriced => .ok ONE
  | .returns (.error e) => .error e.status
  | .returns (.ok w) => if w = 0 then .error .zeroPrice else .ok w

/-- `Units.align`, step 1: the side with fewer decimals is scaled up. -/
def scaleDecimals (a b di db : Nat) : Option (Nat × Nat) :=
  if di < db then
    match pow10? (db - di) with
    | some p => (mul? a p).map fun a' => (a', b)
    | none => none
  else if db < di then
    match pow10? (di - db) with
    | some p => (mul? b p).map fun b' => (a, b')
    | none => none
  else some (a, b)

/-- `Units.align(a, b, ...)` with the amount's unit operands. -/
def align (a b : Nat) : Units → Except Fail (Nat × Nat)
  | .plain => .ok (a, b)
  | .decimals di db =>
    match scaleDecimals a b di db with
    | some r => .ok r
    | none => .error .panic
  | .priced di db ad =>
    match scaleDecimals a b di db with
    | none => .error .panic
    | some (a', b') =>
      match price ad with
      | .error s => .error (.status s)
      | .ok p =>
        match mul? a' p, mul? b' ONE with
        | some a'', some b'' => .ok (a'', b'')
        | _, _ => .error .panic

/-- `WithinAllowance._ceilDiv`. -/
def ceilDiv (a b : Nat) : Nat := if a = 0 then 0 else (a - 1) / b + 1

/-- What a spend costs in balance units: `_ceilDiv(align(amount, 1))`. -/
def charge (sp : Spend) : Except Fail Nat :=
  match align sp.amount 1 sp.units with
  | .ok (a, d) => .ok (ceilDiv a d)
  | .error f => .error f

/-- The first record with `key`. -/
def lookup (key : Nat) : List Entry → Option Entry
  | [] => none
  | e :: rest => if e.key = key then some e else lookup key rest

/-- Replace the first record with `key` by `e'`, or append `e'`. -/
def upd (key : Nat) (e' : Entry) : List Entry → List Entry
  | [] => [e']
  | e :: rest => if e.key = key then e' :: rest else e :: upd key e' rest

/-- The record `_consume` reads: tracked, or fresh from `accruedAllowance`. -/
def base (accrued : Nat → Nat) (L : List Entry) (key : Nat) : Entry :=
  match lookup key L with
  | some e => e
  | none => ⟨key, accrued key, 0⟩

/-- `WithinAllowance._consume`; `accrued k` is the balance
    `accruedAllowance(k)` returns. -/
def consume (accrued : Nat → Nat) (L : List Entry) (key amount : Nat) :
    Except Fail (List Entry) :=
  let e := base accrued L key
  if e.balance < e.consumed then .error .panic
  else if e.balance - e.consumed < amount then .error (.status .exceeded)
  else .ok (upd key ⟨key, e.balance, e.consumed + amount⟩ L)

/-- `WithinAllowance.evaluate`. -/
def withinAllowance (accrued : Nat → Nat) (L : List Entry) (key : Nat) (sp : Spend) :
    Except Fail (List Entry) :=
  match charge sp with
  | .ok c => consume accrued L key c
  | .error f => .error f

/-- The `WithinAllowance` nodes of a passing path, in order. -/
def consumeAll (accrued : Nat → Nat) : List Entry → List (Nat × Spend) → Except Fail (List Entry)
  | L, [] => .ok L
  | L, (k, sp) :: rest =>
    match withinAllowance accrued L k sp with
    | .ok L' => consumeAll accrued L' rest
    | .error f => .error f

/-! ## An execution through Roles -/

/-- `Roles._exec` on the allowances: the Evaluator runs on the path from an
    empty list with `accruedAllowance` at `now`; on a pass (and a
    successful inner call) Core settles the list. A failure reverts and
    stores nothing. -/
def exec (σ : Store) (now : Nat) (path : List (Nat × Spend)) : Except Fail Store :=
  match consumeAll (fun k => (accruedAllowance σ now k).balance) [] path with
  | .ok L => settle σ now L
  | .error f => .error f

end Allowance
