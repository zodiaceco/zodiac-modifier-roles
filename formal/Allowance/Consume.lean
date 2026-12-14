import Allowance.Tx
import Allowance.Charge
import Allowance.Accrue

/-!
# Allowances: the consumption list, and settling it

`WithinAllowance._consume` threads a list of `{key, balance, consumed}`
records; Core's `Settlement` stores it after the execution.

* `consume_wf`, `consume_no_panic`: records never claim more consumed than
  their balance, so `balance - consumed` in `_consume` never underflows on
  a list the Evaluator built (Core starts every execution from an empty
  list and passes each result on, through a batch too).
* `consume_words`: with a `uint128` balance, the `uint128(amount)` cast and
  the `uint128` addition in `_consume` never truncate or overflow.
* `consumeAll_ok`: a passing path leaves one record per key it touched,
  with the balance `accruedAllowance` gave at the first touch and the sum
  of that key's charges, which fits it.
* `settle_keyed`: Core then stores, per key, the accrued balance minus that
  sum, and the accrued timestamp, and never reverts `AllowanceExceeded`.
* `exec_single`: for one allowance, an execution is `tx`, failures
  included.
* `exec_ok`: with any number of allowances, each one moves by `tx` on its
  own spends.
-/

namespace Allowance

/-! ## Records -/

theorem lookup_key {k : Nat} : ∀ {L : List Entry} {e : Entry}, lookup k L = some e → e.key = k
  | [], _, h => by simp [lookup] at h
  | e' :: rest, e, h => by
    simp only [lookup] at h
    split at h
    · rename_i hk; simp only [Option.some.injEq] at h; subst h; exact hk
    · exact lookup_key h

theorem lookup_upd {key k : Nat} {e' : Entry} (he : e'.key = key) :
    ∀ L : List Entry, lookup k (upd key e' L) = if key = k then some e' else lookup k L
  | [] => by
    simp only [upd, lookup]
    by_cases h : key = k
    · rw [ite_eq_left (he.trans h), ite_eq_left h]
    · rw [ite_eq_right (by rw [he]; exact h), ite_eq_right h]
  | e :: rest => by
    simp only [upd]
    by_cases h1 : e.key = key
    · rw [ite_eq_left h1]
      simp only [lookup]
      by_cases h : key = k
      · rw [ite_eq_left (he.trans h), ite_eq_left h]
      · rw [ite_eq_right (by rw [he]; exact h), ite_eq_right h, ite_eq_right (by rw [h1]; exact h)]
    · rw [ite_eq_right h1]
      simp only [lookup]
      by_cases h2 : e.key = k
      · have hne : ¬key = k := fun h => h1 (h2.trans h.symm)
        simp [h2, hne]
      · simp only [h2, ite_false]; exact lookup_upd he rest

/-- One record per key. -/
def Keyed : List Entry → Prop
  | [] => True
  | e :: rest => lookup e.key rest = none ∧ Keyed rest

theorem keyed_upd {key : Nat} {e' : Entry} (he : e'.key = key) :
    ∀ L : List Entry, Keyed L → Keyed (upd key e' L)
  | [], _ => by simp [upd, Keyed, lookup]
  | e :: rest, ⟨h1, h2⟩ => by
    simp only [upd]
    by_cases hk : e.key = key
    · rw [ite_eq_left hk]; exact ⟨by rw [he, ← hk]; exact h1, h2⟩
    · rw [ite_eq_right hk]
      refine ⟨?_, keyed_upd he rest h2⟩
      rw [lookup_upd he, ite_eq_right (Ne.symm hk)]; exact h1

theorem lookup_of_mem {e : Entry} : ∀ {L : List Entry}, e ∈ L → ∃ e', lookup e.key L = some e'
  | [], h => by simp at h
  | e' :: rest, h => by
    simp only [lookup]
    split
    · exact ⟨_, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · contradiction
      · exact lookup_of_mem h

theorem mem_lookup {e : Entry} : ∀ {L : List Entry}, Keyed L → e ∈ L → lookup e.key L = some e
  | [], _, h => by simp at h
  | e' :: rest, ⟨h1, h2⟩, h => by
    simp only [lookup]
    rcases List.mem_cons.mp h with rfl | hm
    · rw [ite_eq_left rfl]
    · have hne : e'.key ≠ e.key := by
        intro heq
        obtain ⟨x, hx⟩ := lookup_of_mem hm
        rw [← heq, h1] at hx; contradiction
      rw [ite_eq_right hne]; exact mem_lookup h2 hm

/-- Records never claim more consumed than their balance. -/
def Wf (L : List Entry) : Prop := ∀ k e, lookup k L = some e → e.consumed ≤ e.balance

theorem base_key (acc : Nat → Nat) (L : List Entry) (k : Nat) : (base acc L k).key = k := by
  unfold base; split
  · rename_i e h; exact lookup_key h
  · rfl

theorem base_wf {acc : Nat → Nat} {L : List Entry} (h : Wf L) (k : Nat) :
    (base acc L k).consumed ≤ (base acc L k).balance := by
  unfold base; split
  · rename_i e he; exact h k e he
  · exact Nat.zero_le _

/-! ## `_consume` -/

theorem consume_ok {acc : Nat → Nat} {L L' : List Entry} {key amount : Nat}
    (h : consume acc L key amount = .ok L') :
    (base acc L key).consumed + amount ≤ (base acc L key).balance ∧
      L' = upd key ⟨key, (base acc L key).balance, (base acc L key).consumed + amount⟩ L := by
  simp only [consume] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · simp only [Except.ok.injEq] at h
      exact ⟨by omega, h.symm⟩

/-- **The underflow is unreachable** on lists the Evaluator built. -/
theorem consume_no_panic {acc : Nat → Nat} {L : List Entry} (hw : Wf L) (key amount : Nat) :
    consume acc L key amount ≠ .error .panic := by
  have := base_wf (acc := acc) hw key
  simp only [consume]
  rw [ite_eq_right (by omega)]
  split <;> simp

theorem consume_wf {acc : Nat → Nat} {L L' : List Entry} {key amount : Nat}
    (hw : Wf L) (h : consume acc L key amount = .ok L') : Wf L' := by
  obtain ⟨hle, rfl⟩ := consume_ok h
  intro k e he
  rw [lookup_upd (key := key)
    (e' := ⟨key, (base acc L key).balance, (base acc L key).consumed + amount⟩) rfl] at he
  split at he
  · simp only [Option.some.injEq] at he; subst he; exact hle
  · exact hw k e he

/-- **`uint128(amount)` and the `uint128` addition are exact**: a fitting
    amount on a `uint128` balance is below `2^128`, and so is the sum. -/
theorem consume_words {acc : Nat → Nat} {L L' : List Entry} {key amount : Nat}
    (h : consume acc L key amount = .ok L') (hb : (base acc L key).balance < 2 ^ 128) :
    amount < 2 ^ 128 ∧ (base acc L key).consumed + amount < 2 ^ 128 := by
  have := (consume_ok h).1; omega

/-! ## A passing path -/

/-- The spends a path makes on allowance `k`. -/
def spendsOf (k : Nat) (P : List (Nat × Spend)) : List Spend :=
  (P.filter fun x => decide (x.1 = k)).map (·.2)

theorem spendsOf_cons (k key : Nat) (sp : Spend) (P : List (Nat × Spend)) :
    spendsOf k ((key, sp) :: P) = if key = k then sp :: spendsOf k P else spendsOf k P := by
  simp only [spendsOf, List.filter_cons]
  by_cases h : key = k
  · simp [h]
  · simp [h]

theorem charged_cons (sp : Spend) (sps : List Spend) (c : Nat) (h : charge sp = .ok c) :
    charged (sp :: sps) = c + charged sps := by
  simp [charged, chargeOf, h]

/-- What a path leaves for key `k`, from records `L0`. -/
def Leaves (acc : Nat → Nat) (L0 : List Entry) (P : List (Nat × Spend)) (L : List Entry) (k : Nat) :
    Prop :=
  (spendsOf k P = [] → lookup k L = lookup k L0) ∧
    (spendsOf k P ≠ [] → AllOk (spendsOf k P) ∧
      (base acc L0 k).consumed + charged (spendsOf k P) ≤ (base acc L0 k).balance ∧
      lookup k L = some ⟨k, (base acc L0 k).balance,
        (base acc L0 k).consumed + charged (spendsOf k P)⟩)

theorem consumeAll_ok (acc : Nat → Nat) :
    ∀ (P : List (Nat × Spend)) (L0 L : List Entry), consumeAll acc L0 P = .ok L →
      Keyed L0 → Wf L0 → Keyed L ∧ Wf L ∧ ∀ k, Leaves acc L0 P L k
  | [], L0, L, h, hk, hw => by
    simp only [consumeAll, Except.ok.injEq] at h; subst h
    refine ⟨hk, hw, fun k => ⟨fun _ => rfl, fun h => absurd rfl h⟩⟩
  | (key, sp) :: rest, L0, L, h, hk, hw => by
    simp only [consumeAll] at h
    split at h
    · rename_i L1 h1
      simp only [withinAllowance] at h1
      split at h1
      · rename_i c hc
        obtain ⟨hle, hL1⟩ := consume_ok h1
        have hk1 : Keyed L1 := hL1 ▸ keyed_upd (key := key)
          (e' := ⟨key, (base acc L0 key).balance, (base acc L0 key).consumed + c⟩) rfl L0 hk
        have hw1 : Wf L1 := consume_wf hw h1
        obtain ⟨hkL, hwL, hlv⟩ := consumeAll_ok acc rest L1 L h hk1 hw1
        refine ⟨hkL, hwL, fun k => ?_⟩
        obtain ⟨hn, hs⟩ := hlv k
        have hb1 : lookup k L1 = if key = k then
            some ⟨key, (base acc L0 key).balance, (base acc L0 key).consumed + c⟩
            else lookup k L0 := by
          rw [hL1, lookup_upd (key := key)
            (e' := ⟨key, (base acc L0 key).balance, (base acc L0 key).consumed + c⟩) rfl]
        simp only [Leaves]
        rw [spendsOf_cons]
        by_cases hkk : key = k
        · subst hkk
          rw [ite_eq_left rfl] at hb1 ⊢
          have hbase : base acc L1 key =
              ⟨key, (base acc L0 key).balance, (base acc L0 key).consumed + c⟩ := by
            simp only [base, hb1]
          refine ⟨fun h => by simp at h, fun _ => ?_⟩
          by_cases hr : spendsOf key rest = []
          · rw [hr]
            refine ⟨fun x hx => ?_, ?_, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact ⟨c, hc⟩
            · rw [charged_cons sp [] c hc]; simp only [charged, List.map_nil, List.sum_nil]; omega
            · rw [hn hr, hb1, charged_cons sp [] c hc]
              simp [charged]
          · obtain ⟨hok, hle', hl⟩ := hs hr
            rw [hbase] at hle' hl
            refine ⟨fun x hx => ?_, ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨c, hc⟩
              · exact hok x hx
            · rw [charged_cons sp _ c hc]; simp only at hle'; omega
            · rw [hl, charged_cons sp _ c hc, Nat.add_assoc]
        · rw [ite_eq_right hkk] at hb1 ⊢
          have hbase : base acc L1 k = base acc L0 k := by simp only [base, hb1]
          refine ⟨fun h => (hn h).trans hb1, fun h => ?_⟩
          obtain ⟨hok, hle', hl⟩ := hs h
          rw [hbase] at hle' hl
          exact ⟨hok, hle', hl⟩
      · contradiction
    · contradiction

/-! ## Settling -/

theorem settle_keyed (σ : Store) (now : Nat) :
    ∀ L : List Entry, Keyed L →
      (∀ e ∈ L, e.consumed ≤ (accruedAllowance σ now e.key).balance) →
      settle σ now L = .ok (fun k =>
        match lookup k L with
        | some e => ⟨(σ k).cfg, ⟨(accruedAllowance σ now k).balance - e.consumed,
            (accruedAllowance σ now k).timestamp⟩⟩
        | none => σ k)
  | [], _, _ => by simp only [settle, lookup]
  | e :: rest, ⟨h1, h2⟩, hfit => by
    simp only [settle, settleOne]
    rw [ite_eq_right (by have := hfit e (List.mem_cons_self ..); omega)]
    simp only
    -- the other records have other keys, so their accruals are unchanged
    have hother : ∀ e2 ∈ rest, e2.key ≠ e.key := by
      intro e2 hm heq
      obtain ⟨x, hx⟩ := lookup_of_mem hm
      rw [heq, h1] at hx; contradiction
    have hacc : ∀ e2 ∈ rest, accruedAllowance
        (σ.set e.key ⟨(σ e.key).cfg, ⟨(accruedAllowance σ now e.key).balance - e.consumed,
          (accruedAllowance σ now e.key).timestamp⟩⟩) now e2.key =
        accruedAllowance σ now e2.key := by
      intro e2 hm
      simp only [accruedAllowance, Store.set, ite_eq_right (hother e2 hm)]
    rw [settle_keyed _ now rest h2 (fun e2 hm => by rw [hacc e2 hm]; exact hfit e2 (List.mem_cons_of_mem _ hm))]
    congr 1
    funext k
    simp only [lookup]
    by_cases hk : e.key = k
    · subst hk
      rw [ite_eq_left rfl, h1]
      simp [Store.set]
    · rw [ite_eq_right hk]
      split
      · rename_i e2 he2
        have : k ≠ e.key := fun h => hk h.symm
        simp [Store.set, accruedAllowance, this]
      · have : k ≠ e.key := fun h => hk h.symm
        simp [Store.set, this]

/-! ## One allowance: an execution is `tx` -/

theorem consumeSeq_ok (bal : Nat) :
    ∀ (sps : List Spend) (u used : Nat), u ≤ bal → consumeSeq bal u sps = .ok used →
      used = u + charged sps ∧ used ≤ bal ∧ AllOk sps
  | [], u, used, hu, h => by
    simp only [consumeSeq, Except.ok.injEq] at h
    subst h; simp [charged, AllOk]; exact hu
  | sp :: rest, u, used, hu, h => by
    simp only [consumeSeq] at h
    split at h
    · contradiction
    · rename_i a ha
      split at h
      · contradiction
      · obtain ⟨e, hle, hok⟩ := consumeSeq_ok bal rest (u + a) used (by omega) h
        refine ⟨?_, hle, ?_⟩
        · rw [charged_cons sp rest a ha]; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨a, ha⟩
          · exact hok x hx

theorem consumeSeq_of (bal : Nat) :
    ∀ (sps : List Spend) (u : Nat), AllOk sps → u + charged sps ≤ bal →
      consumeSeq bal u sps = .ok (u + charged sps)
  | [], u, _, _ => by simp [consumeSeq, charged]
  | sp :: rest, u, hok, hle => by
    obtain ⟨c, hc⟩ := hok sp (List.mem_cons_self ..)
    rw [charged_cons sp rest c hc] at hle ⊢
    simp only [consumeSeq, hc]
    rw [ite_eq_right (by omega), consumeSeq_of bal rest (u + c)
      (fun x hx => hok x (List.mem_cons_of_mem _ hx)) (by omega), Nat.add_assoc]

theorem upd_upd (k : Nat) (x : Entry) {y : Entry} (hy : y.key = k) :
    ∀ L : List Entry, upd k x (upd k y L) = upd k x L
  | [] => by simp [upd, hy]
  | e :: rest => by
    simp only [upd]
    by_cases h : e.key = k
    · simp [upd, h, hy]
    · simp only [ite_eq_right h, upd]; rw [upd_upd k x hy rest]

theorem upd_self {k : Nat} {e : Entry} (he : e.key = k) :
    ∀ {L : List Entry}, lookup k L = some e → upd k e L = L
  | [], h => by simp [lookup] at h
  | e' :: rest, h => by
    simp only [lookup] at h
    simp only [upd]
    split at h
    · rename_i hk; simp only [Option.some.injEq] at h; subst h; rw [ite_eq_left hk]
    · rename_i hk; rw [ite_eq_right hk, upd_self he h]

theorem consumeAll_single (acc : Nat → Nat) (k b : Nat) :
    ∀ (P : List (Nat × Spend)) (u : Nat) (L0 : List Entry), (∀ x ∈ P, x.1 = k) →
      lookup k L0 = some ⟨k, b, u⟩ → u ≤ b →
      consumeAll acc L0 P =
        match consumeSeq b u (P.map (·.2)) with
        | .ok used => .ok (upd k ⟨k, b, used⟩ L0)
        | .error f => .error f
  | [], u, L0, _, hl, _ => by
    simp only [consumeAll, List.map_nil, consumeSeq]
    rw [upd_self (k := k) (e := ⟨k, b, u⟩) rfl hl]
  | (k', sp) :: rest, u, L0, hP, hl, hu => by
    have hk' : k' = k := hP _ (List.mem_cons_self ..)
    subst hk'
    have hbase : base acc L0 k' = ⟨k', b, u⟩ := by simp only [base, hl]
    simp only [consumeAll, withinAllowance, List.map_cons, consumeSeq]
    cases hc : charge sp with
    | error f => rfl
    | ok c =>
      simp only [consume, hbase]
      rw [ite_eq_right (by omega)]
      by_cases hx : b - u < c
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
        simp only
        rw [consumeAll_single acc k' b rest (u + c) _ (fun x hx => hP x (List.mem_cons_of_mem _ hx))
          (by rw [lookup_upd (key := k') (e' := ⟨k', b, u + c⟩) rfl, ite_eq_left rfl]) (by omega)]
        split <;> simp [upd_upd k' _ (y := ⟨k', b, u + c⟩) rfl]

/-- **For one allowance, an execution through Roles is `tx`**: the same
    failure, or the state `tx` gives stored for the allowance. -/
theorem exec_single (σ : Store) (now k : Nat) (P : List (Nat × Spend)) (hP : ∀ x ∈ P, x.1 = k) :
    exec σ now P =
      match tx (σ k).cfg (σ k).st now (P.map (·.2)) with
      | .ok s => .ok (σ.set k ⟨(σ k).cfg, s⟩)
      | .error f => .error f := by
  cases P with
  | nil =>
    simp only [exec, consumeAll, settle, List.map_nil, tx]
    congr 1; funext k'; simp only [Store.set]; split
    · rename_i h; subst h; rfl
    · rfl
  | cons x rest =>
    obtain ⟨k', sp⟩ := x
    have hk' : k' = k := hP _ (List.mem_cons_self ..)
    subst hk'
    simp only [exec, consumeAll, List.map_cons, tx]
    generalize ha : accrue (σ k').cfg (σ k').st now = a
    have hacc : accruedAllowance σ now k' = a := ha
    cases hc : charge sp with
    | error f => simp [withinAllowance, hc, consumeSeq]
    | ok c =>
      have hw : withinAllowance (fun k => (accruedAllowance σ now k).balance) [] k' sp =
          if a.balance < c then .error (.status .exceeded) else .ok [⟨k', a.balance, c⟩] := by
        simp [withinAllowance, hc, consume, base, lookup, upd, hacc]
      have hs1 : consumeSeq a.balance 0 (sp :: rest.map (·.2)) =
          if a.balance < c then .error (.status .exceeded) else consumeSeq a.balance c (rest.map (·.2)) := by
        simp [consumeSeq, hc]
      rw [hw, hs1]
      by_cases hx : a.balance < c
      · simp [hx]
      · simp only [hx, ite_false]
        rw [consumeAll_single _ k' a.balance rest c _ (fun x hx => hP x (List.mem_cons_of_mem _ hx))
          (by simp [lookup]) (by omega)]
        cases hs : consumeSeq a.balance c (rest.map (·.2)) with
        | error f => simp
        | ok used =>
          obtain ⟨-, hle, -⟩ := consumeSeq_ok _ _ _ _ (by omega) hs
          have : ¬ a.balance < used := by omega
          simp [upd, settle, settleOne, hacc, this]

/-- **With any number of allowances, each moves by `tx` on its own
    spends**, and keeps its configuration. -/
theorem exec_ok {σ σ' : Store} {now : Nat} {P : List (Nat × Spend)}
    (h : exec σ now P = .ok σ') (k : Nat) :
    (σ' k).cfg = (σ k).cfg ∧ tx (σ k).cfg (σ k).st now (spendsOf k P) = .ok (σ' k).st := by
  simp only [exec] at h
  split at h
  · rename_i L hL
    obtain ⟨hkL, -, hlv⟩ := consumeAll_ok _ P [] L hL trivial (fun _ _ h => by simp [lookup] at h)
    have hfit : ∀ e ∈ L, e.consumed ≤ (accruedAllowance σ now e.key).balance := by
      intro e hm
      have hl := mem_lookup hkL hm
      obtain ⟨hn, hs⟩ := hlv e.key
      by_cases hsp : spendsOf e.key P = []
      · rw [hn hsp] at hl; simp [lookup] at hl
      · obtain ⟨_, hle, hl'⟩ := hs hsp
        rw [hl] at hl'
        simp only [Option.some.injEq] at hl'
        rw [hl']
        simp only [base, lookup] at hle ⊢; omega
    rw [settle_keyed σ now L hkL hfit] at h
    simp only [Except.ok.injEq] at h; subst h
    obtain ⟨hn, hs⟩ := hlv k
    by_cases hsp : spendsOf k P = []
    · simp only [hn hsp, lookup]; rw [hsp]; exact ⟨trivial, rfl⟩
    · obtain ⟨hok, hle, hl⟩ := hs hsp
      simp only [base, lookup] at hle hl
      simp only [hl]
      refine ⟨trivial, ?_⟩
      generalize hq : spendsOf k P = sps at hsp hok hle
      cases sps with
      | nil => exact absurd rfl hsp
      | cons x xs =>
        simp only [tx]
        rw [consumeSeq_of _ _ 0 hok (by simp only [accruedAllowance] at hle; omega)]
        simp [accruedAllowance, Nat.zero_add]
  · contradiction

end Allowance

