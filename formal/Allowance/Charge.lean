import Allowance.Spec
import Allowance.Evaluator

/-!
# Allowances: what a spend costs

About `charge` (`Units.align` and `WithinAllowance._ceilDiv`):

* `charge_ok`: a charge that goes through is the spend's value rounded up
  once (`Spec.IsCeil`), whatever the two decimals: scaling the side with
  fewer decimals up first loses nothing. It is `ideal`, the same charge in
  unbounded arithmetic.
* `charge_status`: a failing status (an adapter failure, a zero price) is
  the one `ideal` gives.
* `charge_panic`: within the decimal gaps `GapOk` allows (`|db - di| < 78`;
  with an adapter, `di ≤ db + 20`), a panic happens only where `ideal`
  fails too or costs more than any `uint128` balance. Outside them, a spend
  that fits can panic (`NonVacuity.panic_fits`, `panic_zero_amount`).
* `charge_fits_iff`: a spend fits what is left, `R`, exactly when its value
  does.
* `charge_covers`, `charge_pos`, `charged_covers`: each charge covers the
  value and exceeds it by less than one balance unit; over any spends the
  total charged covers the total value.
-/

namespace Allowance
open Spec

/-! ## Ceiling division -/

theorem ceilDiv_spec {n d : Nat} (hd : 0 < d) :
    n ≤ ceilDiv n d * d ∧ ceilDiv n d * d < n + d := by
  unfold ceilDiv
  by_cases hn : n = 0
  · subst hn; simp; omega
  · rw [ite_eq_right hn]
    have h1 := Nat.div_add_mod (n - 1) d
    have h2 := Nat.mod_lt (n - 1) hd
    rw [Nat.succ_mul, Nat.mul_comm]
    omega

theorem ceilDiv_isCeil {n d : Nat} (hd : 0 < d) : IsCeil n d (ceilDiv n d) := ceilDiv_spec hd

theorem ceilDiv_unique {n d c : Nat} (hd : 0 < d) (h1 : n ≤ c * d) (h2 : c * d < n + d) :
    c = ceilDiv n d := by
  obtain ⟨e1, e2⟩ := ceilDiv_spec (n := n) hd
  have a : c < ceilDiv n d + 1 :=
    Nat.lt_of_mul_lt_mul_right (a := d) (by rw [Nat.succ_mul]; omega)
  have b : ceilDiv n d < c + 1 :=
    Nat.lt_of_mul_lt_mul_right (a := d) (by rw [Nat.succ_mul]; omega)
  omega

theorem ceilDiv_mul {n d m : Nat} (hd : 0 < d) (hm : 0 < m) :
    ceilDiv (n * m) (d * m) = ceilDiv n d := by
  obtain ⟨e1, e2⟩ := ceilDiv_spec (n := n) hd
  symm
  apply ceilDiv_unique (Nat.mul_pos hd hm)
  · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m e1
  · rw [← Nat.mul_assoc, ← Nat.add_mul]; exact Nat.mul_lt_mul_of_pos_right e2 hm

theorem ceilDiv_le_iff {n d R : Nat} (hd : 0 < d) : ceilDiv n d ≤ R ↔ n ≤ R * d := by
  obtain ⟨e1, e2⟩ := ceilDiv_spec (n := n) hd
  constructor
  · intro h; exact Nat.le_trans e1 (Nat.mul_le_mul_right d h)
  · intro h
    have : ceilDiv n d < R + 1 :=
      Nat.lt_of_mul_lt_mul_right (a := d) (by rw [Nat.succ_mul]; omega)
    omega

theorem ceilDiv_one (n : Nat) : ceilDiv n 1 = n := by
  unfold ceilDiv; split <;> omega

theorem pow10_pos (e : Nat) : 0 < 10 ^ e := Nat.pow_pos (by decide)

theorem ceilDiv_scale (n : Nat) : ceilDiv (n * 10 ^ 18) (10 ^ 18) = n := by
  have := ceilDiv_mul (n := n) (d := 1) (m := 10 ^ 18) (by decide) (pow10_pos 18)
  rw [Nat.one_mul, ceilDiv_one] at this; exact this

/-! ## The value of a spend -/

/-- The price a spend is valued at: `1e18` without an adapter. -/
def unitPrice : Units → Except Status Nat
  | .plain => .ok ONE
  | .decimals _ _ => .ok ONE
  | .priced _ _ ad => price ad

/-- Balance and input decimals (`0` and `0` for a plain amount). -/
def Units.db : Units → Nat
  | .plain => 0
  | .decimals _ db => db
  | .priced _ db _ => db

def Units.di : Units → Nat
  | .plain => 0
  | .decimals di _ => di
  | .priced di _ _ => di

/-- The spend's value at price `p`. -/
def Spend.value (sp : Spend) (p : Nat) : Value := ⟨sp.amount, p, sp.units.db, sp.units.di⟩

/-- The charge in unbounded arithmetic: the value rounded up, or the
    adapter's failure. -/
def ideal (sp : Spend) : Except Status Nat :=
  match unitPrice sp.units with
  | .ok p => .ok (ceilDiv (sp.value p).num (sp.value p).den)
  | .error s => .error s

theorem price_pos {ad : Adapter} {p : Nat} (h : price ad = .ok p) : 0 < p := by
  cases ad with
  | unpriced => simp only [price, Except.ok.injEq] at h; subst h; exact pow10_pos 18
  | returns r =>
    cases r with
    | error s => simp [price] at h
    | ok w =>
      simp only [price] at h
      split at h
      · contradiction
      · simp only [Except.ok.injEq] at h; omega

theorem unitPrice_pos {u : Units} {p : Nat} (h : unitPrice u = .ok p) : 0 < p := by
  cases u with
  | plain => simp only [unitPrice, Except.ok.injEq] at h; subst h; exact pow10_pos 18
  | decimals => simp only [unitPrice, Except.ok.injEq] at h; subst h; exact pow10_pos 18
  | priced _ _ ad => exact price_pos h

theorem den_pos (x : Value) : 0 < x.den := Nat.mul_pos (pow10_pos _) (pow10_pos _)

/-! ## Scaling is exact -/

theorem pow10?_some {e x : Nat} (h : pow10? e = some x) : x = 10 ^ e := by
  unfold pow10? at h; split at h <;> simp_all

theorem mul?_some {a b x : Nat} (h : mul? a b = some x) : x = a * b := by
  unfold mul? at h; split at h <;> simp_all

/-- `10 ** e` fits a word exactly when `e < 78`. -/
theorem pow10_lt_W_iff (e : Nat) : 10 ^ e < W ↔ e < 78 := by
  constructor
  · intro h; apply Nat.lt_of_not_le; intro he
    have : 10 ^ 78 ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) he
    have : W < 10 ^ 78 := by decide
    omega
  · intro h
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show e ≤ 77 by omega)) (by decide)

theorem pow10?_none {e : Nat} (h : pow10? e = none) : W ≤ 10 ^ e := by
  unfold pow10? at h; split at h
  · contradiction
  · rename_i he
    exact Nat.le_of_not_lt fun h => he ((pow10_lt_W_iff e).mp h)

theorem mul?_none {a b : Nat} (h : mul? a b = none) : W ≤ a * b := by
  unfold mul? at h; split at h <;> simp_all

theorem mul?_of_lt {a b : Nat} (h : a * b < W) : mul? a b = some (a * b) := by
  unfold mul?; rw [ite_eq_left h]

theorem pow10?_of_lt {e : Nat} (h : 10 ^ e < W) : pow10? e = some (10 ^ e) := by
  unfold pow10?; rw [ite_eq_left ((pow10_lt_W_iff e).mp h)]

/-- Step 1 of `align` on `(v, 1)`: both sides at `max db di` decimals. -/
theorem scaleDecimals_some {v di db a b : Nat} (h : scaleDecimals v 1 di db = some (a, b)) :
    a = v * 10 ^ (max db di - di) ∧ b = 10 ^ (max db di - db) := by
  unfold scaleDecimals at h
  split at h
  · rename_i hlt
    split at h
    · rename_i p hp
      rw [pow10?_some hp] at h
      cases hm : mul? v (10 ^ (db - di)) with
      | none => rw [hm] at h; contradiction
      | some x =>
        rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [mul?_some hm, Nat.max_eq_left (by omega), Nat.sub_self, Nat.pow_zero]
        exact ⟨rfl, rfl⟩
    · contradiction
  · split at h
    · rename_i hge hlt
      split at h
      · rename_i p hp
        rw [pow10?_some hp] at h
        cases hm : mul? 1 (10 ^ (di - db)) with
        | none => rw [hm] at h; contradiction
        | some x =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [mul?_some hm, Nat.max_eq_right (by omega), Nat.sub_self, Nat.pow_zero, Nat.one_mul]
          exact ⟨by simp, rfl⟩
      · contradiction
    · rename_i h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : db = di := by omega
      subst this
      simp

theorem scale_core (v p db di : Nat) :
    ceilDiv (v * 10 ^ (max db di - di) * p) (10 ^ (max db di - db) * 10 ^ 18) =
      ceilDiv (v * p * 10 ^ db) (10 ^ 18 * 10 ^ di) := by
  by_cases hle : db ≤ di
  · rw [Nat.max_eq_right hle, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    have e : 10 ^ di = 10 ^ (di - db) * 10 ^ db := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hle]
    have h := ceilDiv_mul (n := v * p) (m := 10 ^ db)
      (Nat.mul_pos (pow10_pos (di - db)) (pow10_pos 18)) (pow10_pos db)
    rw [e, ← h]
    congr 1
    rw [Nat.mul_assoc (10 ^ (di - db)), Nat.mul_comm (10 ^ 18), ← Nat.mul_assoc,
      Nat.mul_comm (10 ^ (di - db) * 10 ^ db)]
  · have hlt : di ≤ db := by omega
    rw [Nat.max_eq_left hlt, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
    have e : 10 ^ db = 10 ^ (db - di) * 10 ^ di := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hlt]
    have h := ceilDiv_mul (n := v * 10 ^ (db - di) * p) (m := 10 ^ di) (pow10_pos 18) (pow10_pos di)
    rw [e, ← h, ← Nat.mul_assoc, Nat.mul_right_comm v p]

/-- **A charge that goes through is the value rounded up once**, and the
    same as in unbounded arithmetic. -/
theorem charge_ok {sp : Spend} {c : Nat} (h : charge sp = .ok c) :
    ∃ p, unitPrice sp.units = .ok p ∧ 0 < p ∧
      c = ceilDiv (sp.value p).num (sp.value p).den ∧ ideal sp = .ok c := by
  suffices hs : ∃ p, unitPrice sp.units = .ok p ∧ c = ceilDiv (sp.value p).num (sp.value p).den by
    obtain ⟨p, hp, hc⟩ := hs
    exact ⟨p, hp, unitPrice_pos hp, hc, by simp only [ideal, hp, hc]⟩
  obtain ⟨v, u⟩ := sp
  simp only [charge] at h
  split at h
  · rename_i a d hal
    simp only [Except.ok.injEq] at h; subst h
    cases u with
    | plain =>
      simp only [align, Except.ok.injEq, Prod.mk.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      refine ⟨ONE, rfl, ?_⟩
      simp only [Spend.value, Value.num, Value.den, Units.db, Units.di, Nat.pow_zero, Nat.mul_one]
      rw [ceilDiv_one, show ONE = 10 ^ 18 from rfl, ceilDiv_scale]
    | decimals di db =>
      simp only [align] at hal
      split at hal
      · rename_i r hr
        simp only [Except.ok.injEq] at hal; subst hal
        obtain ⟨ha, hd⟩ := scaleDecimals_some hr
        refine ⟨ONE, rfl, ?_⟩
        simp only [Spend.value, Value.num, Value.den, Units.db, Units.di]
        rw [← scale_core, ha, hd, show ONE = 10 ^ 18 from rfl,
          ceilDiv_mul (pow10_pos _) (pow10_pos _)]
      · contradiction
    | priced di db ad =>
      simp only [align] at hal
      split at hal
      · contradiction
      · rename_i a' b' hsc
        split at hal
        · contradiction
        · rename_i p hp
          split at hal
          · rename_i a'' b'' h1 h2
            simp only [Except.ok.injEq, Prod.mk.injEq] at hal
            obtain ⟨rfl, rfl⟩ := hal
            obtain ⟨ha, hd⟩ := scaleDecimals_some hsc
            refine ⟨p, hp, ?_⟩
            simp only [Spend.value, Value.num, Value.den, Units.db, Units.di]
            rw [mul?_some h1, mul?_some h2, ha, hd, show ONE = 10 ^ 18 from rfl, scale_core]
          · contradiction
  · contradiction

/-- A failing status is the one unbounded arithmetic gives: the adapter's. -/
theorem charge_status {sp : Spend} {s : Status} (h : charge sp = .error (.status s)) :
    ideal sp = .error s := by
  obtain ⟨v, u⟩ := sp
  simp only [charge] at h
  split at h
  · contradiction
  · rename_i f hal
    simp only [Except.error.injEq] at h; subst h
    cases u with
    | plain => simp [align] at hal
    | decimals di db =>
      simp only [align] at hal
      split at hal <;> simp at hal
    | priced di db ad =>
      simp only [align] at hal
      split at hal
      · simp at hal
      · split at hal
        · rename_i s' hp
          simp only [Except.error.injEq, Fail.status.injEq] at hal; subst hal
          simp [ideal, unitPrice, hp]
        · split at hal <;> simp at hal

/-! ## Panics -/

/-- Decimal gaps within which a panic only replaces a failure. -/
def GapOk : Units → Prop
  | .plain => True
  | .decimals di db => db < di + 78 ∧ di < db + 78
  | .priced di db _ => db < di + 78 ∧ di ≤ db + 20

theorem pow_lt_W {e : Nat} (h : e < 78) : 10 ^ e < W :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show e ≤ 77 by omega)) (by decide)

/-- In unbounded arithmetic the spend costs more than any `uint128` balance:
    `n > MAX128 · d`. -/
theorem big_ceil {n d : Nat} (hd : 0 < d) (h : MAX128 * d < n) : MAX128 < ceilDiv n d := by
  have := (ceilDiv_spec (n := n) hd).1
  apply Nat.lt_of_not_le; intro hle
  have := Nat.mul_le_mul_right d hle
  omega

theorem big_mul {X K : Nat} (e : Nat) (hK : MAX128 * K < W) (hX : W ≤ X) :
    MAX128 * K * 10 ^ e < X * 10 ^ e :=
  Nat.mul_lt_mul_of_pos_right (by omega) (pow10_pos e)

theorem num_split {v p db di : Nat} (h : di ≤ db) :
    v * p * 10 ^ db = v * 10 ^ (db - di) * p * 10 ^ di := by
  have e : 10 ^ db = 10 ^ (db - di) * 10 ^ di := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  rw [e, ← Nat.mul_assoc, Nat.mul_right_comm v p]

/-- With `di ≤ db`: `v·10^(db-di)·p` overflowed, so the value exceeds any
    balance. -/
theorem big_of_up {v p db di : Nat} (hle : di ≤ db) (hov : W ≤ v * 10 ^ (db - di) * p) :
    MAX128 * (10 ^ 18 * 10 ^ di) < v * p * 10 ^ db := by
  rw [num_split hle, ← Nat.mul_assoc]
  exact big_mul di (by decide) hov

/-- With `db < di ≤ db + 20`: `v·p` overflowed, so the value exceeds any
    balance. -/
theorem big_of_down {v p db di : Nat} (hlt : db < di) (hgap : di ≤ db + 20) (hov : W ≤ v * p) :
    MAX128 * (10 ^ 18 * 10 ^ di) < v * p * 10 ^ db := by
  have e : 10 ^ di = 10 ^ (di - db) * 10 ^ db := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
  rw [e, ← Nat.mul_assoc (10 ^ 18), ← Nat.mul_assoc MAX128]
  apply big_mul db _ hov
  have h1 : 10 ^ 18 * 10 ^ (di - db) ≤ 10 ^ 38 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : MAX128 * 10 ^ 38 < W := by decide
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h1) h2

/-- **Panics only replace failures**, within `GapOk`: where the contract
    panics, unbounded arithmetic fails too (the adapter's status) or
    charges more than any `uint128` balance holds. -/
theorem charge_panic {sp : Spend} (hg : GapOk sp.units) (h : charge sp = .error .panic) :
    (∃ s, ideal sp = .error s) ∨ (∃ c, ideal sp = .ok c ∧ MAX128 < c) := by
  obtain ⟨v, u⟩ := sp
  simp only [charge] at h
  split at h
  · contradiction
  · rename_i f hal
    simp only [Except.error.injEq] at h; subst h
    -- step 1 overflows only on the `a` side, and then for any price
    have step1 : ∀ p, 0 < p → ∀ {di db}, db < di + 78 → di < db + 78 →
        scaleDecimals v 1 di db = none → MAX128 * (10 ^ 18 * 10 ^ di) < v * p * 10 ^ db := by
      intro p hp di db g1 g2 hsc
      unfold scaleDecimals at hsc
      split at hsc
      · rename_i hlt
        rw [pow10?_of_lt (e := db - di) (pow_lt_W (by omega))] at hsc
        dsimp only at hsc
        cases hm : mul? v (10 ^ (db - di)) with
        | some x => rw [hm] at hsc; simp at hsc
        | none =>
          exact big_of_up (Nat.le_of_lt hlt)
            (Nat.le_trans (mul?_none hm) (Nat.le_mul_of_pos_right _ hp))
      · split at hsc
        · rw [pow10?_of_lt (e := di - db) (pow_lt_W (by omega))] at hsc
          dsimp only at hsc
          rw [mul?_of_lt (a := 1) (b := 10 ^ (di - db))
            (by rw [Nat.one_mul]; exact pow_lt_W (by omega))] at hsc
          simp at hsc
        · simp at hsc
    cases u with
    | plain => simp [align] at hal
    | decimals di db =>
      simp only [GapOk] at hg
      simp only [align] at hal
      split at hal
      · simp at hal
      · rename_i hsc
        right
        refine ⟨_, rfl, ?_⟩
        simp only [Spend.value, Value.num, Value.den, Units.db, Units.di]
        exact big_ceil (den_pos ⟨v, ONE, db, di⟩)
          (step1 ONE (pow10_pos 18) (di := di) (db := db) hg.1 hg.2 hsc)
    | priced di db ad =>
      simp only [GapOk] at hg
      simp only [align] at hal
      cases hpr : price ad with
      | error s => left; exact ⟨s, by simp [ideal, unitPrice, hpr]⟩
      | ok p =>
        have hp := price_pos hpr
        right
        refine ⟨ceilDiv (Spend.value ⟨v, .priced di db ad⟩ p).num
          (Spend.value ⟨v, .priced di db ad⟩ p).den, by simp [ideal, unitPrice, hpr], ?_⟩
        simp only [Spend.value, Value.num, Value.den, Units.db, Units.di]
        apply big_ceil (den_pos ⟨v, p, db, di⟩)
        show MAX128 * (10 ^ 18 * 10 ^ di) < v * p * 10 ^ db
        split at hal
        · rename_i hsc
          exact step1 p hp (di := di) (db := db) hg.1 (by omega) hsc
        · rename_i a' b' hsc
          rw [hpr] at hal
          simp only at hal
          obtain ⟨ha, hb⟩ := scaleDecimals_some hsc
          -- `b' * ONE` fits: `b' ≤ 10^20`
          have hb' : b' * ONE < W := by
            rw [hb, show ONE = 10 ^ 18 from rfl, ← Nat.pow_add]
            exact pow_lt_W (by omega)
          rw [mul?_of_lt hb'] at hal
          cases hm : mul? a' p with
          | some x => rw [hm] at hal; simp at hal
          | none =>
            have hov := mul?_none hm
            rw [ha] at hov
            by_cases hle : di ≤ db
            · rw [Nat.max_eq_left hle] at hov
              exact big_of_up hle hov
            · rw [Nat.max_eq_right (by omega), Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hov
              exact big_of_down (by omega) hg.2 hov

/-! ## Fitting and covering -/

/-- **A spend fits what is left exactly when its value does**: no rounding
    in either direction at the limit. -/
theorem charge_fits_iff {sp : Spend} {c : Nat} (R : Nat) (h : charge sp = .ok c) :
    ∃ p, unitPrice sp.units = .ok p ∧ (c ≤ R ↔ (sp.value p).num ≤ R * (sp.value p).den) := by
  obtain ⟨p, hp, -, rfl, -⟩ := charge_ok h
  exact ⟨p, hp, ceilDiv_le_iff (den_pos _)⟩

/-- Input decimals at most `K`, so `worthOf K` is exact. -/
def Fits (K : Nat) (sp : Spend) : Prop := sp.units.di ≤ K

/-- The spend's value times `10^(18+K)` at its price (`0` if the price
    fails; such a spend is never charged). -/
def worthOf (K : Nat) (sp : Spend) : Nat :=
  match unitPrice sp.units with
  | .ok p => (sp.value p).worth K
  | .error _ => 0

/-- **Each charge covers the value, and overcharges by less than one
    balance unit.** -/
theorem charge_covers {K c : Nat} {sp : Spend} (hK : Fits K sp) (h : charge sp = .ok c) :
    worthOf K sp ≤ c * 10 ^ (18 + K) ∧ c * 10 ^ (18 + K) < worthOf K sp + 10 ^ (18 + K) := by
  obtain ⟨p, hp, -, rfl, -⟩ := charge_ok h
  simp only [worthOf, hp]
  simp only [Fits] at hK
  have hU : 10 ^ (18 + K) = (sp.value p).den * 10 ^ (K - sp.units.di) := by
    simp only [Value.den, Spend.value]
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hU, ← ceilDiv_mul (m := 10 ^ (K - sp.units.di)) (den_pos _) (pow10_pos _)]
  have hw : (sp.value p).worth K = (sp.value p).num * 10 ^ (K - sp.units.di) := rfl
  rw [hw]
  exact ceilDiv_spec (Nat.mul_pos (den_pos _) (pow10_pos _))

/-- A spend of a nonzero amount is never free. -/
theorem charge_pos {sp : Spend} {c : Nat} (hv : 0 < sp.amount) (h : charge sp = .ok c) :
    0 < c := by
  obtain ⟨p, -, hp, rfl, -⟩ := charge_ok h
  have : 0 < (sp.value p).num := Nat.mul_pos (Nat.mul_pos hv hp) (pow10_pos _)
  have h1 := (ceilDiv_spec (n := (sp.value p).num) (den_pos (sp.value p))).1
  apply Nat.pos_of_ne_zero; intro h0; rw [h0, Nat.zero_mul] at h1; omega

/-- What spends that went through cost. -/
def chargeOf (sp : Spend) : Nat :=
  match charge sp with
  | .ok a => a
  | .error _ => 0

def charged (sps : List Spend) : Nat := (sps.map chargeOf).sum

def totalWorth (K : Nat) (sps : List Spend) : Nat := (sps.map (worthOf K)).sum

def AllOk (sps : List Spend) : Prop := ∀ sp ∈ sps, ∃ c, charge sp = .ok c

/-- **Summed over any spends, the total charged covers the total value**,
    and exceeds it by less than one balance unit per spend. -/
theorem charged_covers (K : Nat) :
    ∀ sps : List Spend, AllOk sps → (∀ sp ∈ sps, Fits K sp) →
      totalWorth K sps ≤ charged sps * 10 ^ (18 + K) ∧
      charged sps * 10 ^ (18 + K) + sps.length ≤ totalWorth K sps + sps.length * 10 ^ (18 + K)
  | [], _, _ => by simp [totalWorth, charged]
  | sp :: rest, hok, hfit => by
    obtain ⟨c, hc⟩ := hok sp (List.mem_cons_self ..)
    have ih := charged_covers K rest (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      (fun x hx => hfit x (List.mem_cons_of_mem _ hx))
    have h1 := charge_covers (hfit sp (List.mem_cons_self ..)) hc
    have hco : chargeOf sp = c := by simp [chargeOf, hc]
    simp only [totalWorth, charged, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [hco, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-- `_ceilDiv` never divides by zero: the aligned denominator is a power of
    ten, times `1e18` with an adapter. -/
theorem align_den_pos {v : Nat} {u : Units} {a d : Nat} (h : align v 1 u = .ok (a, d)) : 0 < d := by
  cases u with
  | plain => simp only [align, Except.ok.injEq, Prod.mk.injEq] at h; omega
  | decimals di db =>
    simp only [align] at h
    split at h
    · rename_i r hr
      simp only [Except.ok.injEq] at h; subst h
      rw [(scaleDecimals_some hr).2]; exact pow10_pos _
    · contradiction
  | priced di db ad =>
    simp only [align] at h
    split at h
    · contradiction
    · rename_i a' b' hsc
      split at h
      · contradiction
      · split at h
        · rename_i a'' b'' h1 h2
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [mul?_some h2, (scaleDecimals_some hsc).2]
          exact Nat.mul_pos (pow10_pos _) (pow10_pos _)
        · contradiction

/-- `charge` never fails with `AllowanceExceeded` or a settlement revert:
    those come from `consume` and `settle`. -/
theorem charge_fail {sp : Spend} {f : Fail} (h : charge sp = .error f) :
    f = .panic ∨ ∃ s, f = .status s ∧ s ≠ .exceeded := by
  obtain ⟨v, u⟩ := sp
  simp only [charge] at h
  split at h
  · contradiction
  · rename_i f' hal
    simp only [Except.error.injEq] at h; subst h
    cases u with
    | plain => simp [align] at hal
    | decimals di db =>
      simp only [align] at hal
      split at hal
      · simp at hal
      · simp only [Except.error.injEq] at hal; exact .inl hal.symm
    | priced di db ad =>
      simp only [align] at hal
      split at hal
      · simp only [Except.error.injEq] at hal; exact .inl hal.symm
      · split at hal
        · rename_i s hp
          simp only [Except.error.injEq] at hal; subst hal
          refine .inr ⟨s, rfl, ?_⟩
          rintro rfl
          cases ad with
          | unpriced => simp [price] at hp
          | returns r =>
            cases r with
            | error e => cases e <;> simp [price, AdapterFail.status] at hp
            | ok w => simp only [price] at hp; split at hp <;> simp at hp
        · split at hal
          · simp at hal
          · simp only [Except.error.injEq] at hal; exact .inl hal.symm

end Allowance

