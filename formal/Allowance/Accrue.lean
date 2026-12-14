import Allowance.Spec
import Allowance.Core

/-!
# Allowances: accrual (`Accrual.accrue`)

* `accrue_eq`: closed form, `k` full periods credited at once.
* `accrue_accrue`: accruing at `t1` then `t2` is accruing at `t2`: when
  transactions (or settlements, or `accruedAllowance` reads) happen does
  not change the balance.
* `accrue_cap`: refills never raise the balance above
  `max(balance, maxRefill)` (a balance already above the cap stays).
* `accrue_bounds`: with the storage word sizes nothing overflows, and the
  results fit the storage words.
-/

namespace Allowance

/-- Full periods from `t0` to `t` under `c`. -/
def periods (c : Config) (t0 t : Nat) : Nat := Spec.periods c.period t0 t

/-- `k` periods of refill: unchanged at or above the cap, else capped. -/
def grow (c : Config) (b k : Nat) : Nat :=
  if c.maxRefill ≤ b then b
  else if b + c.refill * k < c.maxRefill then b + c.refill * k else c.maxRefill

theorem grow_zero (c : Config) (b : Nat) : grow c b 0 = b := by
  unfold grow; simp only [Nat.mul_zero, Nat.add_zero]
  split
  · rfl
  · split <;> omega

/-- **Closed form**: `k = (now - timestamp) / period` full periods are
    credited (`0` without a period, or when `now` is not after the
    timestamp), and the timestamp moves by `k` periods. -/
theorem accrue_eq (c : Config) (s : State) (now : Nat) :
    accrue c s now = ⟨grow c s.balance ((now - s.timestamp) / c.period),
      s.timestamp + (now - s.timestamp) / c.period * c.period⟩ := by
  cases s with
  | mk b ts =>
  unfold accrue
  simp only
  by_cases hp : c.period = 0
  · rw [ite_eq_left hp, hp, Nat.div_zero, grow_zero]; simp
  rw [ite_eq_right hp]
  by_cases hn : now ≤ ts
  · rw [ite_eq_left hn, show now - ts = 0 by omega, Nat.zero_div, grow_zero]; simp
  rw [ite_eq_right hn]
  generalize (now - ts) / c.period = k
  by_cases hk : k = 0
  · subst hk; rw [ite_eq_left rfl, grow_zero]; simp
  rw [ite_eq_right hk]
  unfold grow
  split <;> rfl

theorem grow_grow (c : Config) (b k1 k2 : Nat) :
    grow c (grow c b k1) k2 = grow c b (k1 + k2) := by
  unfold grow
  rw [Nat.mul_add]
  generalize c.refill * k1 = x
  generalize c.refill * k2 = y
  by_cases h1 : c.maxRefill ≤ b
  · simp [h1]
  · simp only [ite_eq_right h1]
    by_cases h2 : b + x < c.maxRefill
    · rw [ite_eq_left h2, ite_eq_right (by omega), Nat.add_assoc]
    · rw [ite_eq_right h2, ite_eq_left (Nat.le_refl _), ite_eq_right (by omega)]

/-- **Path independence**: accruing at `t1` and then at `t2` is accruing
    at `t2`. -/
theorem accrue_accrue (c : Config) (s : State) {t1 t2 : Nat} (h : t1 ≤ t2) :
    accrue c (accrue c s t1) t2 = accrue c s t2 := by
  rw [accrue_eq c s t1, accrue_eq, accrue_eq c s t2]
  simp only
  have hle : (t1 - s.timestamp) / c.period ≤ (t2 - s.timestamp) / c.period :=
    Nat.div_le_div_right (by omega)
  have hkP : (t1 - s.timestamp) / c.period * c.period ≤ t2 - s.timestamp :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
  generalize (t1 - s.timestamp) / c.period = k1 at hle hkP ⊢
  have e : (t2 - (s.timestamp + k1 * c.period)) / c.period =
      (t2 - s.timestamp) / c.period - k1 := by
    rw [Nat.sub_add_eq, Nat.mul_comm k1, Nat.sub_mul_div]
  rw [e, grow_grow, Nat.add_sub_of_le hle, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hle]

/-- Accruing twice at the same time is accruing once. -/
theorem accrue_idem (c : Config) (s : State) (now : Nat) :
    accrue c (accrue c s now) now = accrue c s now :=
  accrue_accrue c s (Nat.le_refl now)

theorem accrue_cap (c : Config) (s : State) (now : Nat) :
    (accrue c s now).balance ≤ max s.balance c.maxRefill := by
  rw [accrue_eq]; simp only [grow]
  split
  · omega
  · split <;> omega

theorem accrue_le (c : Config) (s : State) (now : Nat) :
    (accrue c s now).balance ≤ s.balance + c.refill * ((now - s.timestamp) / c.period) := by
  rw [accrue_eq]; simp only [grow]
  split
  · omega
  · split <;> omega

theorem accrue_time (c : Config) (s : State) (now : Nat) :
    s.timestamp ≤ (accrue c s now).timestamp ∧
      (accrue c s now).timestamp ≤ max s.timestamp now := by
  rw [accrue_eq]; simp only
  have := Nat.div_mul_le_self (now - s.timestamp) c.period
  constructor
  · omega
  · by_cases h : now ≤ s.timestamp
    · rw [show now - s.timestamp = 0 by omega, Nat.zero_div, Nat.zero_mul]; omega
    · omega

/-- **No overflow**: with the storage word sizes (`uint128` amounts,
    `uint64` times) the elapsed periods times the period fit `uint64`, the
    `uint256` sum `balance + refill * k` does not overflow, and the result
    fits the storage words again. -/
theorem accrue_bounds (c : Config) (s : State) (now : Nat)
    (hb : s.balance < 2 ^ 128) (hm : c.maxRefill < 2 ^ 128) (hr : c.refill < 2 ^ 128)
    (hts : s.timestamp < 2 ^ 64) (hnow : now < 2 ^ 64) :
    (now - s.timestamp) / c.period * c.period < 2 ^ 64 ∧
      s.balance + c.refill * ((now - s.timestamp) / c.period) < 2 ^ 256 ∧
      (accrue c s now).timestamp < 2 ^ 64 ∧ (accrue c s now).balance < 2 ^ 128 := by
  have h1 := Nat.div_mul_le_self (now - s.timestamp) c.period
  have h2 : (now - s.timestamp) / c.period ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have h3 : c.refill * ((now - s.timestamp) / c.period) ≤ c.refill * 2 ^ 64 :=
    Nat.mul_le_mul_left _ h2
  have h4 : c.refill * 2 ^ 64 < 2 ^ 128 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_pos_right hr (Nat.pow_pos (by decide))
  have h5 : (2 : Nat) ^ 128 * 2 ^ 64 + 2 ^ 128 ≤ 2 ^ 256 := by decide
  have hc := accrue_cap c s now
  have ht := accrue_time c s now
  refine ⟨by omega, by omega, ?_, by omega⟩
  omega

theorem periods_accrue (c : Config) (s : State) (now t0 : Nat) (h : t0 ≤ s.timestamp) :
    periods c t0 (accrue c s now).timestamp =
      periods c t0 s.timestamp + (now - s.timestamp) / c.period := by
  rw [accrue_eq]; unfold periods Spec.periods
  split
  · rename_i hp; rw [hp, Nat.div_zero]
  · rename_i hp
    rw [show s.timestamp + (now - s.timestamp) / c.period * c.period - t0 =
        (s.timestamp - t0) + (now - s.timestamp) / c.period * c.period by omega,
      Nat.add_mul_div_right _ _ (by omega)]

theorem periods_mono (c : Config) {t0 t T : Nat} (h : t ≤ max t0 T) :
    periods c t0 t ≤ periods c t0 T := by
  unfold periods Spec.periods; split
  · exact Nat.le_refl _
  · exact Nat.div_le_div_right (by omega)

end Allowance
