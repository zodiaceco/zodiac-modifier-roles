import Allowance.Consume

/-!
# Allowances: what a role can spend over time

**One allowance** (`run` of `tx`, equal to executions through Roles by
`exec_single`):
* `spending_limit`: over any executions up to time `T`, the role is
  charged at most the stored balance plus `refill` per full period since
  the stored timestamp.
* `value_limit`: the same for the value of what it spends, in balance
  units, across any mix of prices and decimals.
* `update_limit`: across `Setup.updateAllowance`, the old refill pays for
  the periods before the update and the new one for the periods after it.
  `update_not_retroactive`, `update_shorter_period`: examples.

**Any number of allowances, through Roles** (`exec`):
* `executions_limit`, `executions_value_limit`: the same bounds per
  allowance, for executions whose paths spend from several allowances.

**Core alone, any Evaluator** (`settle`):
* `settle_limit`: whatever consumption lists the Evaluator returns
  (duplicates, made-up balances, anything), the total Core settles on an
  allowance obeys the same bound. Core re-accrues from its own storage and
  reverts `AllowanceExceeded` on any record that does not fit.
-/

namespace Allowance

/-- The invariant of the limits: what is left plus what was charged stays
    within the starting balance plus the refill of the periods the stored
    timestamp has moved past `t0`. -/
def Inv (c : Config) (t0 b0 T : Nat) (s : State) (U : Nat) : Prop :=
  t0 ≤ s.timestamp ∧ s.timestamp ≤ max t0 T ∧
    s.balance + U ≤ b0 + c.refill * periods c t0 s.timestamp

theorem inv_start (c : Config) (s : State) (T : Nat) : Inv c s.timestamp s.balance T s 0 :=
  ⟨Nat.le_refl _, by omega, by simp [periods, Spec.periods]⟩

/-- Taking `x` from the balance accrued at `now ≤ T` keeps the invariant. -/
theorem inv_step {c : Config} {t0 b0 T : Nat} {s : State} {U now x : Nat}
    (hI : Inv c t0 b0 T s U) (hnow : now ≤ T) (hx : x ≤ (accrue c s now).balance) :
    Inv c t0 b0 T ⟨(accrue c s now).balance - x, (accrue c s now).timestamp⟩ (U + x) := by
  obtain ⟨i1, i2, i3⟩ := hI
  have ha := accrue_le c s now
  have hp := periods_accrue c s now t0 i1
  have ht := accrue_time c s now
  refine ⟨by simp only; omega, by simp only; omega, ?_⟩
  simp only
  rw [hp, Nat.mul_add]
  omega

theorem tx_inv {c : Config} {t0 b0 T : Nat} {s s' : State} {U now : Nat} {sps : List Spend}
    (hnow : now ≤ T) (hI : Inv c t0 b0 T s U) (h : tx c s now sps = .ok s') :
    Inv c t0 b0 T s' (U + charged sps) ∧ AllOk sps := by
  cases sps with
  | nil =>
    simp only [tx, Except.ok.injEq] at h; subst h
    simp only [charged, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hI, fun _ hx => by simp at hx⟩
  | cons sp rest =>
    simp only [tx] at h
    split at h
    · rename_i used hc
      simp only [Except.ok.injEq] at h; subst h
      obtain ⟨e, hle, hok⟩ := consumeSeq_ok _ (sp :: rest) 0 used (Nat.zero_le _) hc
      rw [Nat.zero_add] at e; subst e
      exact ⟨inv_step hI hnow hle, hok⟩
    · contradiction

theorem charged_append (a b : List Spend) : charged (a ++ b) = charged a + charged b := by
  simp [charged, List.map_append, List.sum_append]

theorem run_inv (c : Config) (t0 b0 T : Nat) :
    ∀ (txs : List (Nat × List Spend)) (s : State) (U : Nat),
      (∀ x ∈ txs, x.1 ≤ T) → Inv c t0 b0 T s U →
        Inv c t0 b0 T (run c s txs).1 (U + charged (run c s txs).2) ∧ AllOk (run c s txs).2
  | [], s, U, _, hI => by
    simp only [run, charged, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hI, fun _ hx => by simp at hx⟩
  | (now, sps) :: rest, s, U, hT, hI => by
    have hT' : ∀ x ∈ rest, x.1 ≤ T := fun x hx => hT x (List.mem_cons_of_mem _ hx)
    simp only [run]
    split
    · rename_i s' h
      obtain ⟨hI', hok⟩ := tx_inv (hT _ (List.mem_cons_self ..)) hI h
      obtain ⟨ih, hok'⟩ := run_inv c t0 b0 T rest s' (U + charged sps) hT' hI'
      rw [charged_append]
      refine ⟨by rw [← Nat.add_assoc]; exact ih, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hok x hx
      · exact hok' x hx
    · exact run_inv c t0 b0 T rest s U hT' hI

/-- **Spending limit**: over any executions at times up to `T`, the role
    is charged at most the stored balance plus `refill` for each full
    period from the stored timestamp to `T`. -/
theorem spending_limit (c : Config) (s0 : State) (txs : List (Nat × List Spend)) (T : Nat)
    (hT : ∀ x ∈ txs, x.1 ≤ T) :
    charged (run c s0 txs).2 ≤ s0.balance + c.refill * periods c s0.timestamp T := by
  obtain ⟨⟨_, h2, h3⟩, _⟩ := run_inv c s0.timestamp s0.balance T txs s0 0 hT (inv_start c s0 T)
  have := Nat.mul_le_mul_left c.refill (periods_mono c h2)
  omega

theorem run_sub (c : Config) (P : Spend → Prop) :
    ∀ (txs : List (Nat × List Spend)) (s : State), (∀ x ∈ txs, ∀ sp ∈ x.2, P sp) →
      ∀ sp ∈ (run c s txs).2, P sp
  | [], s, _ => by simp [run]
  | (now, sps) :: rest, s, h => by
    have h' : ∀ x ∈ rest, ∀ sp ∈ x.2, P sp := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [run]
    split
    · rename_i s' _
      intro sp hsp
      rcases List.mem_append.mp hsp with hx | hx
      · exact h _ (List.mem_cons_self ..) sp hx
      · exact run_sub c P rest s' h' sp hx
    · exact run_sub c P rest s h'

/-- **Value limit**: the value of everything spent, in balance units
    (times `10^(18+K)`, for input decimals up to `K`), across any mix of
    prices and decimals, is at most the spending limit. Rounding never adds
    up in the role's favour. -/
theorem value_limit (c : Config) (s0 : State) (txs : List (Nat × List Spend)) (T K : Nat)
    (hT : ∀ x ∈ txs, x.1 ≤ T) (hK : ∀ x ∈ txs, ∀ sp ∈ x.2, Fits K sp) :
    totalWorth K (run c s0 txs).2 ≤
      (s0.balance + c.refill * periods c s0.timestamp T) * 10 ^ (18 + K) := by
  have hok := (run_inv c s0.timestamp s0.balance T txs s0 0 hT (inv_start c s0 T)).2
  have h1 := (charged_covers K _ hok (run_sub c (Fits K) txs s0 hK)).1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (spending_limit c s0 txs T hT))

/-! ## Changing the refill: `Setup.updateAllowance` -/

/-- `updateAllowance` keeps the balance accrued under the old
    configuration and restarts the clock no earlier than `now`. -/
theorem updateAllowance_spec (c : Config) (s : State) (now m r p : Nat) :
    (updateAllowance c s now m r p).2.balance = (accrue c s now).balance ∧
      (updateAllowance c s now m r p).2.timestamp = max now (accrue c s now).timestamp ∧
      (updateAllowance c s now m r p).1.refill = r ∧ (updateAllowance c s now m r p).1.period = p := by
  simp only [updateAllowance]
  refine ⟨by simp, ?_, by simp, by simp⟩
  split <;> omega

/-- **No retroactive refill.** Executions under the old configuration `c`
    up to `now`, `updateAllowance` at `now`, then executions under the new
    configuration up to `T`: the role is charged at most the starting
    balance, plus the old refill for the periods up to `now`, plus the new
    refill for the periods after the update. -/
theorem update_limit (c : Config) (s0 : State) (now T m r p : Nat)
    (before after : List (Nat × List Spend))
    (hb : ∀ x ∈ before, x.1 ≤ now) (ha : ∀ x ∈ after, x.1 ≤ T) :
    let u := updateAllowance c (run c s0 before).1 now m r p
    charged (run c s0 before).2 + charged (run u.1 u.2 after).2 ≤
      s0.balance + c.refill * periods c s0.timestamp now + u.1.refill * periods u.1 now T := by
  intro u
  obtain ⟨⟨i1, i2, i3⟩, _⟩ :=
    run_inv c s0.timestamp s0.balance now before s0 0 hb (inv_start c s0 now)
  have hu := updateAllowance_spec c (run c s0 before).1 now m r p
  generalize hf : (run c s0 before).1 = f at i1 i2 i3 hu
  generalize charged (run c s0 before).2 = U1 at i3 ⊢
  have hp := periods_accrue c f now s0.timestamp i1
  have hl := accrue_le c f now
  have ht := accrue_time c f now
  have hm := Nat.mul_le_mul_left c.refill
    (periods_mono c (t0 := s0.timestamp) (T := now) (t := (accrue c f now).timestamp) (by omega))
  have h2 := spending_limit u.1 u.2 after T ha
  have hn : periods u.1 u.2.timestamp T ≤ periods u.1 now T := by
    unfold periods Spec.periods; split
    · exact Nat.le_refl _
    · simp only [u, hf] at hu ⊢; exact Nat.div_le_div_right (by omega)
  have hn' := Nat.mul_le_mul_left u.1.refill hn
  have hb' : u.2.balance = (accrue c f now).balance := by simp only [u, hf]; exact hu.1
  rw [hp, Nat.mul_add] at hm
  omega

/-- **`updateAllowance` is not retroactive**: an allowance with
    no refill, untouched for ten periods, updated to refill 5 per period,
    has nothing at the update and 5 one period later. Accruing the
    untouched state under the new refill would give 50. -/
theorem update_not_retroactive :
    let old : Config := ⟨0, MAX128, 100⟩
    let s : State := ⟨0, 0⟩
    let u := updateAllowance old s 1000 0 5 100
    (accrue u.1 u.2 1000).balance = 0 ∧ (accrue u.1 u.2 1100).balance = 5 ∧
      (accrue ⟨5, MAX128, 100⟩ s 1000).balance = 50 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- A shorter period does not pay for the partly elapsed old one: period
    100 last accrued at 1000, updated at 1099 to period 1. Keeping the
    accrued timestamp (1000) would credit 99 new periods at once. -/
theorem update_shorter_period :
    let u := updateAllowance ⟨1, MAX128, 100⟩ ⟨0, 1000⟩ 1099 0 1 1
    (accrue u.1 u.2 1099).balance = 0 ∧
      (accrue ⟨1, MAX128, 1⟩ (accrue ⟨1, MAX128, 100⟩ ⟨0, 1000⟩ 1099) 1099).balance = 99 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## Core alone: any consumption list -/

/-- What a list settles on allowance `k`. -/
def consumedOf (k : Nat) (L : List Entry) : Nat :=
  ((L.filter fun e => decide (e.key = k)).map (·.consumed)).sum

theorem consumedOf_cons (k : Nat) (e : Entry) (L : List Entry) :
    consumedOf k (e :: L) = (if e.key = k then e.consumed else 0) + consumedOf k L := by
  simp only [consumedOf, List.filter_cons]
  by_cases h : e.key = k <;> simp [h]

theorem consumedOf_append (k : Nat) (a b : List Entry) :
    consumedOf k (a ++ b) = consumedOf k a + consumedOf k b := by
  simp [consumedOf, List.filter_append, List.map_append, List.sum_append]

theorem settle_inv (k : Nat) {c : Config} {t0 b0 T now : Nat} (hnow : now ≤ T) :
    ∀ (L : List Entry) (σ σ' : Store) (U : Nat), settle σ now L = .ok σ' →
      (σ k).cfg = c → Inv c t0 b0 T (σ k).st U →
      (σ' k).cfg = c ∧ Inv c t0 b0 T (σ' k).st (U + consumedOf k L)
  | [], σ, σ', U, h, hc, hI => by
    simp only [settle, Except.ok.injEq] at h; subst h
    exact ⟨hc, by simpa [consumedOf] using hI⟩
  | e :: rest, σ, σ', U, h, hc, hI => by
    simp only [settle] at h
    split at h
    · rename_i σ1 h1
      simp only [settleOne] at h1
      split at h1
      · contradiction
      · rename_i hfit
        simp only [Except.ok.injEq] at h1; subst h1
        rw [consumedOf_cons]
        by_cases hk : e.key = k
        · subst hk
          have hI1 := inv_step (x := e.consumed) hI hnow (by
            simp only [accruedAllowance] at hfit; rw [← hc]; omega)
          have := settle_inv (c := c) (t0 := t0) (b0 := b0) e.key hnow rest _ σ' _ h
            (by simp [Store.set, hc])
            (by simp only [Store.set]; simp only [accruedAllowance]; rw [hc]; exact hI1)
          rw [ite_eq_left rfl, ← Nat.add_assoc]; exact this
        · rw [ite_eq_right hk, Nat.zero_add]
          have hk' : k ≠ e.key := fun h => hk h.symm
          exact settle_inv k hnow rest _ σ' U h (by simp [Store.set, hk', hc])
            (by simp only [Store.set, ite_eq_right hk']; exact hI)
    · contradiction

/-- Executions whose Evaluator returned these consumption lists, in order;
    a failing settlement reverts. Returns the final store and the records
    settled. -/
def runSettle : Store → List (Nat × List Entry) → Store × List Entry
  | σ, [] => (σ, [])
  | σ, (now, L) :: rest =>
    match settle σ now L with
    | .ok σ' => let r := runSettle σ' rest; (r.1, L ++ r.2)
    | .error _ => runSettle σ rest

/-- **Core's spending limit, whatever the Evaluator returns**: over any
    executions up to time `T` with any consumption lists, the total Core
    settles on allowance `k` is at most its stored balance plus `refill`
    per full period from its stored timestamp to `T`. -/
theorem settle_limit (σ0 : Store) (k : Nat) (xs : List (Nat × List Entry)) (T : Nat)
    (hT : ∀ x ∈ xs, x.1 ≤ T) :
    consumedOf k (runSettle σ0 xs).2 ≤
      (σ0 k).st.balance + (σ0 k).cfg.refill * periods (σ0 k).cfg (σ0 k).st.timestamp T := by
  have key : ∀ (xs : List (Nat × List Entry)) (σ : Store) (U : Nat), (∀ x ∈ xs, x.1 ≤ T) →
      (σ k).cfg = (σ0 k).cfg → Inv (σ0 k).cfg (σ0 k).st.timestamp (σ0 k).st.balance T (σ k).st U →
      Inv (σ0 k).cfg (σ0 k).st.timestamp (σ0 k).st.balance T ((runSettle σ xs).1 k).st
        (U + consumedOf k (runSettle σ xs).2) := by
    intro xs
    induction xs with
    | nil => intro σ U _ _ hI; simpa [runSettle, consumedOf] using hI
    | cons x rest ih =>
      intro σ U hT hc hI
      obtain ⟨now, L⟩ := x
      have hT' : ∀ x ∈ rest, x.1 ≤ T := fun x hx => hT x (List.mem_cons_of_mem _ hx)
      simp only [runSettle]
      split
      · rename_i σ' h
        obtain ⟨hc', hI'⟩ := settle_inv k (hT _ (List.mem_cons_self ..)) L σ σ' U h hc hI
        have := ih σ' _ hT' hc' hI'
        rw [consumedOf_append, ← Nat.add_assoc]; exact this
      · exact ih σ U hT' hc hI
  obtain ⟨_, h2, h3⟩ := key xs σ0 0 hT rfl (inv_start _ _ T)
  have := Nat.mul_le_mul_left (σ0 k).cfg.refill (periods_mono (σ0 k).cfg h2)
  omega

/-! ## Several allowances through Roles -/

/-- Executions through Roles in order; a failing one reverts. Returns the
    final store and the `(key, spend)`s of the executions that went
    through. -/
def runExec : Store → List (Nat × List (Nat × Spend)) → Store × List (Nat × Spend)
  | σ, [] => (σ, [])
  | σ, (now, P) :: rest =>
    match exec σ now P with
    | .ok σ' => let r := runExec σ' rest; (r.1, P ++ r.2)
    | .error _ => runExec σ rest

theorem spendsOf_append (k : Nat) (a b : List (Nat × Spend)) :
    spendsOf k (a ++ b) = spendsOf k a ++ spendsOf k b := by
  simp [spendsOf, List.filter_append, List.map_append]

theorem runExec_inv (k : Nat) (c : Config) (t0 b0 T : Nat) :
    ∀ (xs : List (Nat × List (Nat × Spend))) (σ : Store) (U : Nat), (∀ x ∈ xs, x.1 ≤ T) →
      (σ k).cfg = c → Inv c t0 b0 T (σ k).st U →
      Inv c t0 b0 T ((runExec σ xs).1 k).st (U + charged (spendsOf k (runExec σ xs).2)) ∧
        AllOk (spendsOf k (runExec σ xs).2)
  | [], σ, U, _, _, hI => by
    simp only [runExec, spendsOf, List.filter_nil, List.map_nil, charged, List.sum_nil,
      Nat.add_zero]
    exact ⟨hI, fun _ h => by simp at h⟩
  | (now, P) :: rest, σ, U, hT, hc, hI => by
    have hT' : ∀ x ∈ rest, x.1 ≤ T := fun x hx => hT x (List.mem_cons_of_mem _ hx)
    simp only [runExec]
    split
    · rename_i σ' h
      obtain ⟨hc', htx⟩ := exec_ok h k
      rw [hc] at htx hc'
      obtain ⟨hI', hok⟩ := tx_inv (hT _ (List.mem_cons_self ..)) hI htx
      obtain ⟨ih, hok'⟩ := runExec_inv k c t0 b0 T rest σ' _ hT' hc' hI'
      rw [spendsOf_append, charged_append, ← Nat.add_assoc]
      refine ⟨ih, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hok x hx
      · exact hok' x hx
    · exact runExec_inv k c t0 b0 T rest σ U hT' hc hI

/-- **Spending limit through Roles, per allowance**: over any executions
    up to `T`, whose paths spend from any allowances, the role is charged
    on allowance `k` at most its stored balance plus `refill` per full
    period from its stored timestamp to `T`. -/
theorem executions_limit (σ0 : Store) (k : Nat) (xs : List (Nat × List (Nat × Spend))) (T : Nat)
    (hT : ∀ x ∈ xs, x.1 ≤ T) :
    charged (spendsOf k (runExec σ0 xs).2) ≤
      (σ0 k).st.balance + (σ0 k).cfg.refill * periods (σ0 k).cfg (σ0 k).st.timestamp T := by
  obtain ⟨⟨_, h2, h3⟩, _⟩ := runExec_inv k (σ0 k).cfg (σ0 k).st.timestamp (σ0 k).st.balance T
    xs σ0 0 hT rfl (inv_start _ _ T)
  have := Nat.mul_le_mul_left (σ0 k).cfg.refill (periods_mono (σ0 k).cfg h2)
  omega

theorem runExec_sub (P : Spend → Prop) :
    ∀ (xs : List (Nat × List (Nat × Spend))) (σ : Store), (∀ x ∈ xs, ∀ y ∈ x.2, P y.2) →
      ∀ y ∈ (runExec σ xs).2, P y.2
  | [], σ, _ => by simp [runExec]
  | (now, Q) :: rest, σ, h => by
    have h' : ∀ x ∈ rest, ∀ y ∈ x.2, P y.2 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [runExec]
    split
    · rename_i σ' _
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact h _ (List.mem_cons_self ..) y hy
      · exact runExec_sub P rest σ' h' y hy
    · exact runExec_sub P rest σ h'

theorem mem_spendsOf {k : Nat} {sp : Spend} {Q : List (Nat × Spend)} (h : sp ∈ spendsOf k Q) :
    (k, sp) ∈ Q := by
  simp only [spendsOf, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨⟨k', sp'⟩, ⟨hm, hk⟩, rfl⟩ := h
  simp only at hk; subst hk; exact hm

/-- **Value limit through Roles, per allowance.** -/
theorem executions_value_limit (σ0 : Store) (k : Nat) (xs : List (Nat × List (Nat × Spend)))
    (T K : Nat) (hT : ∀ x ∈ xs, x.1 ≤ T) (hK : ∀ x ∈ xs, ∀ y ∈ x.2, Fits K y.2) :
    totalWorth K (spendsOf k (runExec σ0 xs).2) ≤
      ((σ0 k).st.balance + (σ0 k).cfg.refill * periods (σ0 k).cfg (σ0 k).st.timestamp T) *
        10 ^ (18 + K) := by
  have hok := (runExec_inv k (σ0 k).cfg (σ0 k).st.timestamp (σ0 k).st.balance T
    xs σ0 0 hT rfl (inv_start _ _ T)).2
  have hfit : ∀ sp ∈ spendsOf k (runExec σ0 xs).2, Fits K sp :=
    fun sp h => runExec_sub (Fits K) xs σ0 hK _ (mem_spendsOf h)
  have h1 := (charged_covers K _ hok hfit).1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (executions_limit σ0 k xs T hT))

end Allowance
