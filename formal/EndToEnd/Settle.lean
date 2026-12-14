import EndToEnd.Authorize

/-!
# `Settlement._settle`: what an execution writes

Transcription of `Settlement._settle` and `_consume`
(`contracts/core/Settlement.sol`, `contracts-v3-next` at `cad7518b`), run after
the avatar's call succeeded.

`_consume` re-accrues each allowance from storage as it
is after the call, checks the amount against it (`AllowanceExceeded`) and
deducts it. The consumptions' `balance` field is not read.

`Accrual.accrue` is a parameter `acc` of the theorems. The one property
they use, `AccrueIdem`, is that accruing again at the same block time, after
writing the accrued timestamp, changes nothing; `accrue_idem` proves it for
`accrue`, the transcription of `Accrual.accrue`. (How much accrues, the
spending limit, is the `Allowance` library's subject.)

Deviations: numbers are `Nat` (balances and amounts are `uint128`, and
`consumed ≤ balance` is checked before subtracting); events are left out
(the differential test compares them); reverts are `none`.
-/

namespace EndToEnd

/-- `struct Allowance`. -/
structure Allow where
  refill : Nat
  maxRefill : Nat
  period : Nat
  balance : Nat
  timestamp : Nat
  deriving DecidableEq, Repr

/-- `Accrual.accrue(a, uint64(block.timestamp))`: `(balance, timestamp)`, at
    the block time of the execution. -/
abbrev Accrue := Allow → Nat × Nat

/-- Accruing an allowance whose balance and timestamp were just written,
    with the timestamp `acc` returned, gives back what was written. True of
    `Accrual.accrue`: the written timestamp is the last full period before
    the block time (or later, or unchanged when no period elapsed), so no
    further period has elapsed. -/
def AccrueIdem (acc : Accrue) : Prop :=
  ∀ a b, acc { a with balance := b, timestamp := (acc a).2 } = (b, (acc a).2)

/-- `Accrual.accrue(a, blockTimestamp)` (`contracts/core/Accrual.sol`):
    full periods elapsed since `a.timestamp` add `refill` each, up to
    `maxRefill`; the timestamp advances by those periods. (All operations are
    within range in Solidity: the timestamp sum is at most `blockTimestamp`,
    the balance is cast only below `maxRefill`.) -/
def accrue (now : Nat) (a : Allow) : Nat × Nat :=
  if a.period = 0 then (a.balance, a.timestamp)
  else if now ≤ a.timestamp then (a.balance, a.timestamp)
  else
    let n := (now - a.timestamp) / a.period
    if n = 0 then (a.balance, a.timestamp)
    else
      let ts := a.timestamp + n * a.period
      if a.balance ≥ a.maxRefill then (a.balance, ts)
      else
        let acc := a.balance + a.refill * n
        (if acc < a.maxRefill then acc else a.maxRefill, ts)

/-- `Accrual.accrue` has the property `settle_spec` needs. -/
theorem accrue_idem (now : Nat) : AccrueIdem (accrue now) := by
  intro a b
  by_cases hp : a.period = 0
  · simp [accrue, hp]
  · by_cases hle : now ≤ a.timestamp
    · simp [accrue, hp, hle]
    · by_cases hn : (now - a.timestamp) / a.period = 0
      · simp [accrue, hp, hle, hn]
      · -- the timestamp advanced to `a.timestamp + n * period ≤ now`
        have ht : (accrue now a).2 = a.timestamp + (now - a.timestamp) / a.period * a.period := by
          unfold accrue; simp only [hp, hle, hn, ite_false]; split <;> rfl
        rw [ht]
        by_cases hle2 : now ≤ a.timestamp + (now - a.timestamp) / a.period * a.period
        · simp [accrue, hp, hle2]
        · have h0 : (now - (a.timestamp + (now - a.timestamp) / a.period * a.period)) / a.period = 0 := by
            have := Nat.div_mul_le_self (now - a.timestamp) a.period
            rw [show now - (a.timestamp + (now - a.timestamp) / a.period * a.period) =
              (now - a.timestamp) - a.period * ((now - a.timestamp) / a.period) by
                rw [Nat.mul_comm a.period]; omega, Nat.sub_mul_div]
            omega
          simp [accrue, hp, hle2, h0]

/-- `_consume(key, consumed)`. -/
def consume (acc : Accrue) (st : Nat → Allow) (c : Consumption) : Option (Nat → Allow) :=
  let a := st c.key
  if c.consumed > (acc a).1 then none     -- AllowanceExceeded
  else some fun k =>
    if k = c.key then { a with balance := (acc a).1 - c.consumed, timestamp := (acc a).2 }
    else st k

/-- The allowance loop of `_settle`. -/
def settleAll (acc : Accrue) : (Nat → Allow) → List Consumption → Option (Nat → Allow)
  | st, [] => some st
  | st, c :: cs => (consume acc st c).bind (settleAll acc · cs)

/-- The total consumed from key `k`. -/
def used : List Consumption → Nat → Nat
  | [], _ => 0
  | c :: cs, k => (if c.key = k then c.consumed else 0) + used cs k

/-- Whether some consumption is for key `k`. -/
def touches (cs : List Consumption) (k : Nat) : Prop := ∃ c ∈ cs, c.key = k

instance (cs : List Consumption) (k : Nat) : Decidable (touches cs k) :=
  inferInstanceAs (Decidable (∃ c ∈ cs, c.key = k))

/-- What settlement leaves for key `k`. -/
def settled (acc : Accrue) (st : Nat → Allow) (cs : List Consumption) (k : Nat) : Allow :=
  if touches cs k then
    { st k with balance := (acc (st k)).1 - used cs k, timestamp := (acc (st k)).2 }
  else st k

theorem touches_cons {c : Consumption} {cs : List Consumption} {k : Nat} :
    touches (c :: cs) k ↔ c.key = k ∨ touches cs k := by
  simp [touches]

theorem used_not_touches {cs : List Consumption} {k : Nat} (h : ¬ touches cs k) : used cs k = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [touches_cons, not_or] at h
    simp [used, h.1, ih h.2]

/-- **Settlement deducts the total per allowance.** `_settle` succeeds
    exactly when, for every allowance, the amounts consumed from it in this
    execution (all transactions of a batch, duplicates included) total at
    most its balance accrued from storage after the call. It then stores
    that balance minus the total, with the accrued timestamp, and leaves
    every other allowance as it was. -/
theorem settle_spec {acc : Accrue} (hI : AccrueIdem acc) :
    ∀ (cs : List Consumption) (st : Nat → Allow),
      (∀ st', settleAll acc st cs = some st' →
        (∀ k, used cs k ≤ (acc (st k)).1) ∧ ∀ k, st' k = settled acc st cs k) ∧
      ((∀ k, used cs k ≤ (acc (st k)).1) → settleAll acc st cs = some (settled acc st cs))
  | [], st => by
    refine ⟨fun st' h => ?_, fun _ => ?_⟩
    · simp [settleAll] at h; subst h
      exact ⟨fun _ => Nat.zero_le _, fun k => by simp [settled, touches]⟩
    · show some st = some _
      congr 1
  | c :: cs, st => by
    -- the state after the first consumption
    let a := st c.key
    let st1 : Nat → Allow := fun k =>
      if k = c.key then { a with balance := (acc a).1 - c.consumed, timestamp := (acc a).2 }
      else st k
    have hacc1 : ∀ k, acc (st1 k) =
        if k = c.key then ((acc a).1 - c.consumed, (acc a).2) else acc (st k) := by
      intro k
      by_cases hk : k = c.key
      · simp only [st1, hk, ite_true]; exact hI a _
      · simp [st1, hk]
    have hused : ∀ k, used (c :: cs) k = (if c.key = k then c.consumed else 0) + used cs k :=
      fun _ => rfl
    -- the result after the first consumption equals the result from `st`
    have hsettled : ∀ k, (∀ k, used (c :: cs) k ≤ (acc (st k)).1) →
        settled acc st1 cs k = settled acc st (c :: cs) k := by
      intro k hb
      by_cases hk : k = c.key
      · subst hk
        have hb' := hb c.key
        rw [hused] at hb'; simp only [ite_true] at hb'
        unfold settled
        rw [ite_eq_left (touches_cons.2 (.inl rfl))]
        by_cases ht : touches cs c.key
        · rw [ite_eq_left ht, hacc1]
          simp only [ite_true, st1, a]
          rw [hused]; simp only [ite_true]
          congr 1; omega
        · rw [ite_eq_right ht, hused, used_not_touches ht]
          simp [st1, a]
      · have hck : c.key ≠ k := fun h => hk h.symm
        unfold settled
        have ht : touches (c :: cs) k ↔ touches cs k := by
          rw [touches_cons]; simp [hck]
        by_cases ht' : touches cs k
        · rw [ite_eq_left ht', ite_eq_left (ht.2 ht'), hacc1]
          simp [st1, hk, hused, hck]
        · rw [ite_eq_right ht', ite_eq_right (fun h => ht' (ht.1 h))]
          simp [st1, hk]
    refine ⟨fun st' h => ?_, fun hb => ?_⟩
    · simp only [settleAll] at h
      unfold consume at h
      by_cases hx : c.consumed > (acc a).1
      · simp [a, hx] at h
      · simp only [a] at hx
        rw [ite_eq_right hx] at h
        simp only [Option.bind_some] at h
        obtain ⟨hb1, hst⟩ := (settle_spec hI cs st1).1 st' h
        have hb : ∀ k, used (c :: cs) k ≤ (acc (st k)).1 := by
          intro k
          have := hb1 k
          rw [hacc1] at this
          rw [hused]
          by_cases hk : k = c.key
          · subst hk; simp only [ite_true] at this ⊢; simp only [a] at this; omega
          · have hck : c.key ≠ k := fun h => hk h.symm
            simp only [hk, hck, ite_false] at this ⊢; omega
        exact ⟨hb, fun k => (hst k).trans (hsettled k hb)⟩
    · have hx : ¬ c.consumed > (acc a).1 := by
        have := hb c.key; rw [hused] at this; simp only [ite_true] at this; simp only [a]; omega
      have hb1 : ∀ k, used cs k ≤ (acc (st1 k)).1 := by
        intro k
        have := hb k
        rw [hacc1, hused] at *
        by_cases hk : k = c.key
        · subst hk; simp only [ite_true] at this ⊢; simp only [a]; omega
        · have hck : c.key ≠ k := fun h => hk h.symm
          simp only [hk, hck, ite_false] at this ⊢; omega
      simp only [settleAll]
      unfold consume
      rw [ite_eq_right hx]
      simp only [Option.bind_some]
      rw [(settle_spec hI cs st1).2 hb1]
      congr 1; funext k; exact hsettled k hb

/-! ## Memberships -/

/-- The membership update of `_settle`: unchanged if cleared or unlimited
    (`usesLeft = 2^128 - 1`), else one use less, cleared at the last. -/
def settleMembership (m : Nat) : Nat :=
  if m = 0 ∨ m % 2 ^ 128 = 2 ^ 128 - 1 then m
  else if m % 2 ^ 128 ≤ 1 then 0 else m - 1

/-- **An execution is one use**, batches included: `_settle` runs once per
    execution. A limited membership loses one use and keeps its validity
    window, or is cleared at its last use. -/
theorem settleMembership_spec (m : Nat) (h0 : m ≠ 0) (hlim : m % 2 ^ 128 ≠ 2 ^ 128 - 1) :
    (m % 2 ^ 128 ≤ 1 ∧ settleMembership m = 0) ∨
    (1 < m % 2 ^ 128 ∧ settleMembership m / 2 ^ 128 = m / 2 ^ 128 ∧
      settleMembership m % 2 ^ 128 = m % 2 ^ 128 - 1) := by
  unfold settleMembership
  rw [ite_eq_right (by omega)]
  by_cases h1 : m % 2 ^ 128 ≤ 1
  · exact .inl ⟨h1, by simp [h1]⟩
  · rw [ite_eq_right h1]; right; omega

end EndToEnd
