import Evaluate.Engine

/-!
# Consumption threading

How `Engine` threads the consumption records through the rule tree, for
every location table (`Mem`), so for the contract (`engine`) and for the
specification alike.

* `withinAllowance_spec`: a `WithinAllowance` node with at most 6 operands
  (`Integrity`) that passes is `Allowance.withinAllowance` on the spend it
  read (`spendOf`): the `Allowance` library's model of that node.
* `eval_steps`: **failed branches leave no trace.** When a rule passes, its
  records are the incoming ones after `Allowance.consumeAll` over a list of
  spends: the `WithinAllowance` nodes that passed on the passing path, in
  evaluation order. `And` and `Every` thread the records through their
  children / elements; each `Or` branch and `Some` element starts from the
  records the node received, and only the one that passes counts.

`Allowance.consumeAll_ok` then gives, per allowance key, one record with the
balance `accruedAllowance` returned at the first touch and the sum of that
key's charges, never overdrawn (`EndToEnd/Consume.lean`).
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-! ## `WithinAllowance` is the `Allowance` library's model -/

/-- The unit operands as `Allowance.Units`. -/
def unitsOf (E : Env) (us : List Arg) : Option Allowance.Units :=
  if us.length = 0 then some .plain else
  match (nth us 0).uint, (nth us 1).uint with
  | some da, some db =>
    if us.length = 2 then some (.decimals da db)
    else (adapterOf E (nth us 2) (nth us 3)).map (.priced da db)
  | _, _ => none

theorem nth_none {xs : List Arg} {k : Nat} (h : xs.length ≤ k) : (nth xs k).2 = none := by
  unfold nth; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem priceOf_ok {E : Env} {ad pa : Arg} {p : Nat} (h : priceOf E ad pa = .ok p) :
    ∃ x, adapterOf E ad pa = some x ∧ Allowance.price x = .ok p := by
  unfold priceOf at h; split at h
  · simp at h
  · rename_i x hx; split at h
    · rename_i q hq; simp only [Except.ok.injEq] at h; subst h; exact ⟨x, hx, hq⟩
    · simp at h

/-- `Units.align(amount, 1, ...)` as `WithinAllowance` calls it, with 0, 2 or 4
    unit operands, is `Allowance.align` on the units it read. -/
theorem align_allowance {E : Env} {a : Nat} {us : List Arg} {x d : Nat}
    (hl : us.length ≤ 4) (h : align E a 1 us = some (.ok (x, d))) :
    ∃ u, unitsOf E us = some u ∧ Allowance.align a 1 u = .ok (x, d) := by
  unfold align at h
  by_cases h0 : us.length = 0
  · rw [if_pos h0] at h
    simp only [Option.some.injEq, Except.ok.injEq] at h
    exact ⟨.plain, by simp [unitsOf, h0], by simp [Allowance.align, h]⟩
  rw [if_neg h0] at h
  split at h
  · rename_i da db hda hdb
    split at h
    · simp at h
    · rename_i a1 b1 hs
      by_cases h2 : us.length = 2
      · rw [if_pos h2] at h
        simp only [Option.some.injEq, Except.ok.injEq] at h
        refine ⟨.decimals da db, by simp [unitsOf, h0, hda, hdb, h2], ?_⟩
        simp [Allowance.align, hs, h]
      rw [if_neg h2] at h
      split at h
      · simp at h
      · rename_i p hp
        obtain ⟨ad, had, hpr⟩ := priceOf_ok hp
        split at h
        · simp at h
        · rename_i a2 ha2
          by_cases h4 : us.length = 4
          · rw [if_pos h4] at h
            cases hb : Allowance.mul? b1 Allowance.ONE with
            | none => simp [hb] at h
            | some b2 =>
              simp only [hb, Option.map_some, Option.some.injEq, Except.ok.injEq,
                Prod.mk.injEq] at h
              refine ⟨.priced da db ad, by simp [unitsOf, h0, hda, hdb, h2, had], ?_⟩
              simp [Allowance.align, hs, hpr, ha2, hb, h.1, h.2]
          · exfalso
            rw [if_neg h4] at h
            have h5 : us.length ≤ 5 := by omega
            have := nth_none (xs := us) (k := 5) (by omega)
            split at h
            · simp at h
            · rename_i q hq
              unfold priceOf adapterOf at hq
              rw [this] at hq
              simp at hq
  · simp at h

theorem priceOf_error {E : Env} {ad pa : Arg} {s : Status} (h : priceOf E ad pa = .error s) :
    s ≠ .ok := by
  unfold priceOf at h; split at h
  · simp at h; subst h; simp
  · split at h
    · simp at h
    · simp at h; subst h; rename_i st _; cases st <;> simp [Status.ofAllowance]

/-- `align` fails only with a failing status. -/
theorem align_error {E : Env} {a b : Nat} {us : List Arg} {s : Status}
    (h : align E a b us = some (.error s)) : s ≠ .ok := by
  unfold align at h
  split at h
  · simp at h
  split at h
  · split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h; subst h; exact priceOf_error ‹_›
    split at h
    · simp at h
    split at h
    · simp [Option.map_eq_some_iff] at h
    split at h
    · simp at h; subst h; exact priceOf_error ‹_›
    · simp [Option.map_eq_some_iff] at h
  · simp at h; subst h; simp

/-- The spend a `WithinAllowance` node reads, when its operands read. -/
def spendOf (E : Env) (xs : List Arg) : Option (Nat × Allowance.Spend) :=
  match (nth xs 0).word, (nth xs 1).uint with
  | some key, some amount => (unitsOf E (xs.drop 2)).map fun u => (key, ⟨amount, u⟩)
  | _, _ => none

/-- **`WithinAllowance` is the `Allowance` model.** A `WithinAllowance` node
    with at most 6 operands that passes read a key and a spend, and its
    records are `Allowance.withinAllowance` of them. -/
theorem withinAllowance_spec {E : Env} {xs : List Arg} {c c' : List Entry}
    (hl : xs.length ≤ 6) (h : withinAllowance E xs c = some (.ok, c')) :
    ∃ key sp, spendOf E xs = some (key, sp) ∧
      Allowance.withinAllowance E.accrued c key sp = .ok c' := by
  unfold withinAllowance at h
  split at h
  · rename_i key amount hk ha
    split at h
    · simp at h
    · rename_i s hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact absurd h.1 (align_error hs)
    · rename_i x d hal
      obtain ⟨u, hu, hau⟩ := align_allowance (by simp; omega) hal
      refine ⟨key, ⟨amount, u⟩, by simp [spendOf, hk, ha, hu], ?_⟩
      simp only [Allowance.withinAllowance, Allowance.charge, hau]
      split at h
      · rename_i c2 hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [hc, h.2]
      · simp at h
      · rename_i s _; simp at h; exact absurd h.1 (by cases s <;> simp [Status.ofAllowance])
      · simp at h
  · simp at h

theorem callExec_error {E : Env} {xs : List Arg} {st : Status}
    (h : callExec E xs = .error st) : st ≠ .ok := by
  unfold callExec at h
  split at h
  · simp at h; subst h; simp
  · split at h
    · simp at h; subst h; simp
    · split at h
      · simp at h; subst h; simp
      · split at h
        · simp at h; subst h; simp
        · simp at h

/-! ## Steps -/

/-- `c'` is `c` after `Allowance.consumeAll` over some spends. -/
def Steps (acc : Nat → Nat) (c c' : List Entry) : Prop :=
  ∃ P, Allowance.consumeAll acc c P = .ok c'

theorem consumeAll_append (acc : Nat → Nat) :
    ∀ (P Q : List (Nat × Allowance.Spend)) (c c1 : List Entry),
      Allowance.consumeAll acc c P = .ok c1 →
      Allowance.consumeAll acc c (P ++ Q) = Allowance.consumeAll acc c1 Q
  | [], Q, c, c1, h => by simp [Allowance.consumeAll] at h; subst h; rfl
  | (k, sp) :: P, Q, c, c1, h => by
    simp only [Allowance.consumeAll, List.cons_append] at h ⊢
    split at h
    · rename_i c2 _; exact consumeAll_append acc P Q c2 c1 h
    · simp at h

theorem Steps.refl (acc : Nat → Nat) (c : List Entry) : Steps acc c c := ⟨[], rfl⟩

theorem Steps.trans {acc : Nat → Nat} {c1 c2 c3 : List Entry} (h1 : Steps acc c1 c2)
    (h2 : Steps acc c2 c3) : Steps acc c1 c3 := by
  obtain ⟨P, hP⟩ := h1; obtain ⟨Q, hQ⟩ := h2
  exact ⟨P ++ Q, by rw [consumeAll_append acc P Q c1 c2 hP, hQ]⟩

theorem Steps.one {acc : Nat → Nat} {c c' : List Entry} {key : Nat} {sp : Allowance.Spend}
    (h : Allowance.withinAllowance acc c key sp = .ok c') : Steps acc c c' :=
  ⟨[(key, sp)], by simp [Allowance.consumeAll, h]⟩

/-! ## The rule tree -/

/-- Every `WithinAllowance` node has at most 6 operands (`Integrity`). -/
def WAOK : Rule → Prop
  | .mk op ops kids => (op = .withinAllowance → ops.length ≤ 6) ∧ ∀ k ∈ kids, WAOK k
termination_by r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem ‹k ∈ kids›
  simp_wf; omega

theorem WAOK_mk {op : Op} {ops : List Operand} {kids : List Rule} :
    WAOK (.mk op ops kids) ↔ (op = .withinAllowance → ops.length ≤ 6) ∧ ∀ k ∈ kids, WAOK k := by
  rw [WAOK]

section
variable {σ : Type} (E : Env) (M : Mem σ)

theorem lengths_go_error {s : σ} {n : Nat} {st : Status} :
    ∀ {os : List Operand}, lengths.go M s n os = .error st → st ≠ .ok
  | [], h => by simp [lengths.go] at h
  | o :: os, h => by
    simp only [lengths.go] at h
    split at h
    · simp at h; subst h; simp
    · split at h
      · simp at h; subst h; simp
      · exact lengths_go_error h

theorem lengths_error {s : σ} {ops : List Operand} {st : Status}
    (h : lengths M s ops = .error st) : st ≠ .ok := by
  unfold lengths at h
  split at h
  · simp at h; subst h; simp
  split at h
  · simp at h; subst h; simp
  · exact lengths_go_error M h

theorem argsAt_length (ret : List Nat) (s : σ) (ops : List Operand) :
    (argsAt E M ret s ops).length = ops.length := by simp [argsAt, args]

mutual
  theorem eval_steps (ret : List Nat) : (r : Rule) → (s : σ) → (c : List Entry) →
      {s' : σ} → {c' : List Entry} → WAOK r → eval E M ret r s c = some (.ok, s', c') →
      Steps E.accrued c c'
    | .mk op ops kids, s, c, s', c', hw, h => by
      rw [WAOK_mk] at hw
      rw [eval.eq_def] at h
      simp only at h
      cases op with
      | and => exact logical_steps ret true c kids s c hw.2 h
      | or => exact logical_steps ret false c kids s c hw.2 h
      | some | every =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · rename_i st hst
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact absurd h.1 (lengths_error M hst)
          · exact iterate_steps ret _ ops k c 0 _ s c (hw.2 k (by simp)) h
      | slice =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i r' s2 c2 he
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, rfl⟩ := h
                exact eval_steps ret k _ c (hw.2 k (by simp)) he
      | call =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · rename_i st hst
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact absurd h.1 (callExec_error hst)
          · exact eval_steps _ k s c (hw.2 k (by simp)) h
      | withinAllowance =>
        simp only at h
        cases hwa : withinAllowance E (argsAt E M ret s ops) c with
        | none => simp [hwa] at h
        | some p =>
          obtain ⟨r, c2⟩ := p
          simp only [hwa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          obtain ⟨key, sp, -, hsp⟩ := withinAllowance_spec
            (by rw [argsAt_length]; exact hw.1 rfl) hwa
          exact Steps.one hsp
      | bitmask | equal | greaterThan | lessThan =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h; exact Steps.refl _ _
      | withinRatio =>
        simp only at h
        cases hr : withinRatio E (argsAt E M ret s ops) with
        | none => simp [hr] at h
        | some _ =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; exact Steps.refl _ _
  termination_by r => (sizeOf r, 0)

  theorem logical_steps (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (s : σ) → (c : List Entry) → {s' : σ} → {c' : List Entry} →
      (∀ k ∈ ks, WAOK k) → logical E M ret all c0 ks s c = some (.ok, s', c') →
      Steps E.accrued (if all then c else c0) c'
    | [], s, c, s', c', _, h => by
      rw [logical] at h
      cases all
      · simp at h
      · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h; exact Steps.refl _ _
    | k :: ks, s, c, s', c', hw, h => by
      rw [logical] at h
      split at h
      · simp at h
      · rename_i r s2 c2 he
        split at h
        · rename_i hne
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          cases all
          · exact eval_steps ret k s c0 (hw k (by simp)) he
          · simp at hne
        · rename_i hne
          have hr := logical_steps ret all c0 ks s2 c2 (fun k hk => hw k (by simp [hk])) h
          cases all
          · exact hr
          · have hk : r = .ok := by simpa using hne
            subst hk
            exact (eval_steps ret k s c (hw k (by simp)) he).trans hr
  termination_by ks => (sizeOf ks, 0)

  theorem iterate_steps (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) : (index n : Nat) → (s : σ) → (c : List Entry) → {s' : σ} →
      {c' : List Entry} → WAOK k → iterate E M ret every ops k c0 index n s c = some (.ok, s', c') →
      Steps E.accrued (if every then c else c0) c'
    | _, 0, s, c, s', c', _, h => by
      rw [iterate] at h
      cases every
      · simp at h
      · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h; exact Steps.refl _ _
    | index, n + 1, s, c, s', c', hw, h => by
      rw [iterate] at h
      split at h
      · simp at h
      · rename_i r s2 c2 he
        split at h
        · rename_i hne
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          cases every
          · exact eval_steps ret k _ c0 hw he
          · simp at hne
        · rename_i hne
          have hr := iterate_steps ret every ops k c0 (index + 1) n s2 c2 hw h
          cases every
          · exact hr
          · have hk : r = .ok := by simpa using hne
            subst hk
            exact (eval_steps ret k _ c hw he).trans hr
  termination_by _ n => (sizeOf k, n + 1)
end

end

end Evaluate
