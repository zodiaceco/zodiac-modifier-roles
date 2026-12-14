import Allowance.Limit

/-!
# Non-vacuity of the allowance theorems, and the panics

* A priced spend with different decimals goes through, so the hypotheses
  of `charge_ok`, `charge_fits_iff`, `charge_covers`, `charge_pos` and
  `charged_covers` hold on a real conversion: 1.5 tokens with 6 decimals
  at price 2000 into an 18-decimal balance cost `3000e18`. One unit of a
  6-decimal token worth a third of a balance unit is charged 1 (rounded up
  once). Decimals without an adapter: 1.5 tokens cost `1.5e18`.
* `spending_limit` is tight: three executions over two refill periods
  spend exactly the stored balance plus two refills, and a fourth one at
  the same time is refused.
* `update_limit`: executions before and after an `updateAllowance` go
  through, and the bound is reached.
* `exec_ok`, `executions_limit`: an execution whose path spends from two
  allowances, in an interleaved order, goes through and settles both.
* `settle_limit`: Core settles a made-up list with two records for one key
  and refuses one that claims more than the allowance holds.

The panics (contract findings, see the README):

* `panic_fits`: outside `GapOk`, a priced spend whose value is 12 balance
  units panics (input decimals 58, balance decimals 0, price 1).
  `panic_fits_gap21`: the bound of `GapOk` is tight.
* `panic_zero_amount`, `panic_zero_amount_decimals`: with input decimals 60
  above the balance's and an adapter, or a gap of 78 without one, even an
  amount of 0 panics.
* `panic_instead_of_exceeded`: within `GapOk`, a panic replaces
  `AllowanceExceeded`.
* `forged_underflow`: a record with `consumed > balance`, only possible in
  a list not built by the Evaluator, makes `_consume` panic.

Checked with `rfl` / `decide` (no `native_decide`).
-/

namespace Allowance.NonVacuity
open Allowance

set_option maxRecDepth 100000

/-- `Except` has no decidable equality: decide on `toOption`. -/
theorem ok_of {e : Except Fail Nat} {x : Nat} (h : e.toOption = some x) : e = .ok x := by
  cases e <;> simp_all [Except.toOption]

def priced (v p di db : Nat) : Spend := ⟨v, .priced di db (.returns (.ok p))⟩

theorem priced_ok : charge (priced 1500000 (2000 * 10 ^ 18) 6 18) = .ok (3000 * 10 ^ 18) :=
  ok_of (by decide)

theorem decimals_ok : charge ⟨1500000, .decimals 6 18⟩ = .ok (15 * 10 ^ 17) :=
  ok_of (by decide)

/-- Rounding up: a value of a third of a unit costs 1. -/
theorem dust_ok : charge (priced 1 (10 ^ 18 / 3) 6 0) = .ok 1 := ok_of (by decide)

example := charge_ok priced_ok
example := charge_fits_iff (3000 * 10 ^ 18) priced_ok
example := charge_covers (K := 6) (sp := priced 1 (10 ^ 18 / 3) 6 0) (Nat.le_refl 6) dust_ok
example : 0 < 1 := charge_pos (sp := priced 1 (10 ^ 18 / 3) 6 0) (by decide) dust_ok

example := charged_covers 6 [priced 1500000 (2000 * 10 ^ 18) 6 18, priced 1 (10 ^ 18 / 3) 6 0,
    ⟨5, .plain⟩, ⟨1500000, .decimals 6 18⟩]
  (by
    intro sp hsp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hsp
    rcases hsp with rfl | rfl | rfl | rfl
    · exact ⟨_, priced_ok⟩
    · exact ⟨_, dust_ok⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, decimals_ok⟩)
  (by
    intro sp hsp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hsp
    rcases hsp with rfl | rfl | rfl | rfl <;> simp [Fits, priced, Units.di])

/-! ## Panics -/

/-- `⌈2^256 / 10^18⌉`: times a price of `1e18`, it overflows. -/
def vBig : Nat := 2 ^ 256 / 10 ^ 18 + 1

/-- **A fitting spend panics** outside `GapOk`: 58 input decimals, 0
    balance decimals, price 1. Its value is 12 balance units. -/
theorem panic_fits :
    charge (priced vBig (10 ^ 18) 58 0) = .error .panic ∧
      ideal (priced vBig (10 ^ 18) 58 0) = .ok 12 := by
  constructor <;> rfl

/-- `GapOk`'s bound for priced spends (`di ≤ db + 20`) is tight: at a gap
    of 21 a spend worth less than `MAX128` balance units panics. -/
theorem panic_fits_gap21 :
    charge (priced vBig (10 ^ 18) 21 0) = .error .panic ∧
      ideal (priced vBig (10 ^ 18) 21 0) = .ok (vBig * 10 ^ 18 / 10 ^ 39 + 1) ∧
      vBig * 10 ^ 18 / 10 ^ 39 + 1 < MAX128 := by
  refine ⟨rfl, rfl, by decide⟩

/-- With an adapter and input decimals 60 above the balance's, `b * 1e18`
    overflows: every spend panics, even of 0. -/
theorem panic_zero_amount : charge ⟨0, .priced 60 0 .unpriced⟩ = .error .panic := by rfl

/-- A decimal gap of 78: `10 ** 78` overflows, even for an amount of 0. -/
theorem panic_zero_amount_decimals : charge ⟨0, .decimals 0 78⟩ = .error .panic := by rfl

/-- Within `GapOk`, a panic stands for `AllowanceExceeded`: `2^255` with
    one more balance decimal. -/
theorem panic_instead_of_exceeded :
    charge ⟨2 ^ 255, .decimals 0 1⟩ = .error .panic ∧
      ideal ⟨2 ^ 255, .decimals 0 1⟩ = .ok (2 ^ 255 * 10) := by
  constructor <;> rfl

example := charge_panic (sp := ⟨2 ^ 255, .decimals 0 1⟩) (by simp [GapOk])
  panic_instead_of_exceeded.1

/-- A forged record (`consumed > balance`) makes `_consume` panic. -/
theorem forged_underflow : consume (fun _ => 0) [⟨1, 5, 6⟩] 1 0 = .error .panic := by rfl

/-! ## `spending_limit` is tight -/

/-- Refill 10 per 60 s, cap 100; stored balance 10 at time 0. -/
def c : Config := ⟨10, 100, 60⟩
def s0 : State := ⟨10, 0⟩

def raw (a : Nat) : Spend := ⟨a, .plain⟩

def txs : List (Nat × List Spend) :=
  [(0, [raw 10]), (60, [raw 4, raw 6]), (130, [raw 10]), (130, [raw 1])]

/-- The first three go through, the fourth (over budget) is refused. -/
theorem run_txs : (run c s0 txs).1 = ⟨0, 120⟩ ∧ charged (run c s0 txs).2 = 30 := by
  constructor <;> rfl

/-- Charged 30 = 10 + 10 · 2 periods: the bound of `spending_limit` is reached. -/
example : charged (run c s0 txs).2 = s0.balance + c.refill * periods c s0.timestamp 130 := by rfl

example : charged (run c s0 txs).2 ≤ s0.balance + c.refill * periods c s0.timestamp 130 :=
  spending_limit c s0 txs 130 (by decide)

/-! ## `update_limit` with nonempty histories -/

example :
    let u := updateAllowance c (run c s0 [(0, [raw 10])]).1 70 100 20 30
    charged (run c s0 [(0, [raw 10])]).2 + charged (run u.1 u.2 [(100, [raw 30])]).2 ≤
      s0.balance + c.refill * periods c s0.timestamp 70 + u.1.refill * periods u.1 70 100 :=
  update_limit c s0 70 100 100 20 30 _ _ (by decide) (by decide)

/-- Both executions went through: 10 before, 30 after (10 accrued under
    the old refill, plus one period of the new one): the bound, 40. -/
example :
    let u := updateAllowance c (run c s0 [(0, [raw 10])]).1 70 100 20 30
    charged (run c s0 [(0, [raw 10])]).2 + charged (run u.1 u.2 [(100, [raw 30])]).2 = 40 ∧
      s0.balance + c.refill * periods c s0.timestamp 70 + u.1.refill * periods u.1 70 100 = 40 := by
  constructor <;> rfl

/-! ## Several allowances, and Core alone -/

def σ0 : Store := fun k => if k = 1 then ⟨c, s0⟩ else if k = 2 then ⟨⟨0, 0, 0⟩, ⟨50, 0⟩⟩ else
  ⟨⟨0, 0, 0⟩, ⟨0, 0⟩⟩

def stOf (k : Nat) : Except Fail Store → Option State
  | .ok σ => some (σ k).st
  | .error _ => none

/-- A path spending 4 from 1, 20 from 2 and 6 from 1 goes through and
    settles both allowances. -/
theorem exec_two :
    stOf 1 (exec σ0 60 [(1, raw 4), (2, raw 20), (1, raw 6)]) = some ⟨10, 60⟩ ∧
      stOf 2 (exec σ0 60 [(1, raw 4), (2, raw 20), (1, raw 6)]) = some ⟨30, 0⟩ := by
  constructor <;> rfl

example : charged (spendsOf 1 (runExec σ0 [(60, [(1, raw 4), (2, raw 20), (1, raw 6)])]).2) = 10 ∧
    charged (spendsOf 2 (runExec σ0 [(60, [(1, raw 4), (2, raw 20), (1, raw 6)])]).2) = 20 := by
  constructor <;> rfl

example := executions_limit σ0 1 [(60, [(1, raw 4), (2, raw 20), (1, raw 6)])] 60 (by decide)

/-- Two records for one key are both settled against storage (balance 20
    at time 60: 3 + 3 consumed); a record above what is left reverts. -/
theorem settle_forged :
    stOf 1 (settle σ0 60 [⟨1, 999, 3⟩, ⟨1, 0, 3⟩]) = some ⟨14, 60⟩ ∧
      stOf 1 (settle σ0 60 [⟨1, 999, 15⟩, ⟨1, 999, 6⟩]) = none := by
  constructor <;> rfl

example := settle_limit σ0 1 [(60, [⟨1, 999, 3⟩, ⟨1, 0, 3⟩])] 60 (by decide)

end Allowance.NonVacuity
