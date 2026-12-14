import Evaluate.Frame

/-!
# When evaluation panics

`none` in the model is a revert of the whole evaluation: `Panic(0x11)` from
checked arithmetic. It is not caught by `Or` or `Some` (a branch that
panics reverts everything, `logical_panic`), so the team treats it as
intended fail-closed behaviour: it never lets a call through.

* `eval_panic`: on a tree `Integrity` accepted and records that are not
  overdrawn (Core's: it starts from `[]` and passes the evaluator's own
  output on, `Allowance.consume_no_panic`), evaluation panics only at a
  `WithinRatio` or `WithinAllowance` node, and only by an overflow in
  `Units.align` or in `WithinRatio`'s two products.
* `align_panic`, `scaleDecimals_none`, `withinRatio_panic`: exactly which
  products overflow: `10 ** gap` for a decimal gap of 78 or more, the
  scaled amount, the amount times a price, the other side times `1e18` or
  its price, and `relativeAmount * 10000` / `referenceAmount * bound`.
* `callExec` and `priceOf` return statuses (`Except Status`): a `Call`
  target or pricing adapter without code, reverting, or returning the wrong
  size is a failure status, never a revert (by their types).
* `eval_records_wf`: evaluation keeps records not overdrawn, on every
  outcome.
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-! ## Leaves -/

theorem scaleDecimals_none {a b di db : Nat} :
    Allowance.scaleDecimals a b di db = none ↔
      (di < db ∧ (78 ≤ db - di ∨ W ≤ a * 10 ^ (db - di))) ∨
      (db < di ∧ (78 ≤ di - db ∨ W ≤ b * 10 ^ (di - db))) := by
  unfold Allowance.scaleDecimals Allowance.pow10? Allowance.mul?
  have hW : Allowance.W = W := rfl
  by_cases h1 : di < db
  · simp only [h1, ite_true, true_and, show ¬ db < di by omega, false_and, or_false]
    by_cases h2 : db - di < 78
    · simp [h2, hW]; omega
    · simp [h2]; omega
  · by_cases h3 : db < di
    · simp only [h1, ite_false, h3, ite_true, false_and, true_and, false_or]
      by_cases h2 : di - db < 78
      · simp [h2, hW]; omega
      · simp [h2]; omega
    · simp [h1, h3]

/-- **`Units.align` panics exactly on an overflow**: in the decimal scaling,
    in the amount times its price, or in the other side times `1e18` (one
    adapter) or its price (two adapters). -/
theorem align_panic {E : Env} {a b : Nat} {us : List Arg} (h : align E a b us = none) :
    ∃ da db, (nth us 0).uint = some da ∧ (nth us 1).uint = some db ∧
      (Allowance.scaleDecimals a b da db = none ∨
       ∃ a1 b1 p, Allowance.scaleDecimals a b da db = some (a1, b1) ∧
         priceOf E (nth us 2) (nth us 3) = .ok p ∧
         (W ≤ a1 * p ∨ (us.length = 4 ∧ W ≤ b1 * Allowance.ONE) ∨
          (us.length ≠ 4 ∧ ∃ q, priceOf E (nth us 4) (nth us 5) = .ok q ∧ W ≤ b1 * q))) := by
  unfold align at h
  split at h
  · simp at h
  split at h
  · rename_i da db hda hdb
    refine ⟨da, db, hda, hdb, ?_⟩
    split at h
    · exact .inl ‹_›
    · rename_i a1 b1 hs
      right
      split at h
      · simp at h
      split at h
      · simp at h
      · rename_i p hp
        refine ⟨a1, b1, p, hs, hp, ?_⟩
        split at h
        · exact .inl (Allowance.mul?_none ‹_›)
        · split at h
          · rename_i h4
            cases hb : Allowance.mul? b1 Allowance.ONE with
            | none => exact .inr (.inl ⟨h4, Allowance.mul?_none hb⟩)
            | some _ => simp [hb] at h
          · rename_i h4
            split at h
            · simp at h
            · rename_i q hq
              cases hb : Allowance.mul? b1 q with
              | none => exact .inr (.inr ⟨h4, q, hq, Allowance.mul?_none hb⟩)
              | some _ => simp [hb] at h
  · simp at h

/-- **`WithinRatio` panics exactly on an overflow**: in `Units.align`, or in
    `relativeAmount * 10000` against `referenceAmount * minRatio` (or
    `maxRatio`) when that bound is set. -/
theorem withinRatio_panic {E : Env} {xs : List Arg} (h : withinRatio E xs = none) :
    ∃ ref rel minR maxR, (nth xs 0).uint = some ref ∧ (nth xs 1).uint = some rel ∧
      (nth xs 2).uint = some minR ∧ (nth xs 3).uint = some maxR ∧
      (align E ref rel (xs.drop 4) = none ∨
       ∃ r1 l1, align E ref rel (xs.drop 4) = some (.ok (r1, l1)) ∧ r1 ≠ 0 ∧
         ((minR ≠ 0 ∧ (W ≤ l1 * BPS ∨ W ≤ r1 * minR)) ∨
          (maxR ≠ 0 ∧ (W ≤ l1 * BPS ∨ W ≤ r1 * maxR)))) := by
  unfold withinRatio at h
  split at h
  · rename_i ref rel minR maxR h0 h1 h2 h3
    refine ⟨ref, rel, minR, maxR, h0, h1, h2, h3, ?_⟩
    split at h
    · exact .inl ‹_›
    · simp at h
    · rename_i r1 l1 hal
      right
      refine ⟨r1, l1, hal, ?_⟩
      split at h
      · simp at h
      · rename_i hr
        refine ⟨hr, ?_⟩
        by_cases hmin : minR = 0
        · simp only [hmin, ite_true] at h
          right
          by_cases hmax : maxR = 0
          · simp [hmax] at h
          · simp only [hmax, ite_false] at h
            refine ⟨hmax, ?_⟩
            cases hx : Allowance.mul? l1 BPS with
            | none => exact .inl (Allowance.mul?_none hx)
            | some _ =>
              cases hy : Allowance.mul? r1 maxR with
              | none => exact .inr (Allowance.mul?_none hy)
              | some _ => simp [hx, hy] at h
        · simp only [hmin, ite_false] at h
          cases hx : Allowance.mul? l1 BPS with
          | none => exact .inl ⟨hmin, .inl (Allowance.mul?_none hx)⟩
          | some x =>
            cases hy : Allowance.mul? r1 minR with
            | none => exact .inl ⟨hmin, .inr (Allowance.mul?_none hy)⟩
            | some y =>
              simp only [hx, hy] at h
              by_cases hlt : x < y
              · simp [hlt] at h
              · simp only [hlt, decide_false] at h
                right
                by_cases hmax : maxR = 0
                · simp [hmax] at h
                · simp only [hmax, ite_false] at h
                  refine ⟨hmax, ?_⟩
                  cases hy2 : Allowance.mul? r1 maxR with
                  | none => exact .inr (Allowance.mul?_none hy2)
                  | some _ => simp [hx, hy2] at h
  · simp at h

/-- On records not overdrawn, `WithinAllowance` panics only in
    `Units.align`. -/
theorem withinAllowance_panic {E : Env} {xs : List Arg} {c : List Entry} (hc : Allowance.Wf c)
    (h : withinAllowance E xs c = none) :
    ∃ amount, (nth xs 1).uint = some amount ∧ align E amount 1 (xs.drop 2) = none := by
  unfold withinAllowance at h
  split at h
  · rename_i key amount _ ha
    refine ⟨amount, ha, ?_⟩
    split at h
    · assumption
    · simp at h
    · split at h
      · simp at h
      · rename_i hcon; exact absurd hcon (Allowance.consume_no_panic hc _ _)
      · simp at h
      · simp at h
  · simp at h

theorem withinAllowance_wf {E : Env} {xs : List Arg} {c c' : List Entry} {st : Status}
    (hc : Allowance.Wf c) (h : withinAllowance E xs c = some (st, c')) : Allowance.Wf c' := by
  unfold withinAllowance at h
  split at h
  · split at h
    · simp at h
    · simp at h; rw [← h.2]; exact hc
    · split at h
      · simp at h; rw [← h.2]; exact Allowance.consume_wf hc ‹_›
      · simp at h
      · simp at h; rw [← h.2]; exact hc
      · simp at h; rw [← h.2]; exact hc
  · simp at h; rw [← h.2]; exact hc

/-! ## The tree -/

/-- `r'` is a node of `r`. -/
inductive Sub : Rule → Rule → Prop
  | refl (r : Rule) : Sub r r
  | kid {op : Op} {ops : List Operand} {kids : List Rule} {k r : Rule} :
      k ∈ kids → Sub r k → Sub r (.mk op ops kids)

/-- What a panic is: a node whose leaf panicked on the operands it read. -/
def PanicAt (E : Env) (r : Rule) : Prop :=
  ∃ op ops kids R, r = .mk op ops kids ∧
    ((op = .withinRatio ∧ withinRatio E (args E R ops) = none) ∨
     (op = .withinAllowance ∧ ∃ amount, align E amount 1 ((args E R ops).drop 2) = none))

section
variable {σ : Type} (E : Env) (M : Mem σ)

/-- A panic in a branch is not caught by `Or`: it reverts everything. -/
theorem logical_panic (ret : List Nat) (all : Bool) (c0 : List Entry) (k : Rule) (ks : List Rule)
    (s : σ) (c : List Entry) (h : eval E M ret k s (if all then c else c0) = none) :
    logical E M ret all c0 (k :: ks) s c = none := by
  unfold logical; rw [h]

mutual
  theorem eval_records_wf (ret : List Nat) : (r : Rule) → (s : σ) → (c : List Entry) →
      {st : Status} → {s' : σ} → {c' : List Entry} → Allowance.Wf c →
      eval E M ret r s c = some (st, s', c') → Allowance.Wf c'
    | .mk op ops kids, s, c, st, s', c', hc, h => by
      rw [eval.eq_def] at h
      simp only at h
      cases op with
      | and => exact logical_records_wf ret true c kids s c hc hc h
      | or => exact logical_records_wf ret false c kids s c hc hc h
      | some | every =>
        simp only at h
        split at h
        · simp at h
        · split at h
          · simp at h; rw [← h.2.2]; exact hc
          · exact iterate_records_wf ret _ ops _ c 0 _ s c hc hc h
      | slice =>
        simp only at h
        split at h
        · simp at h
        · split at h
          · simp at h; rw [← h.2.2]; exact hc
          · split at h
            · simp at h; rw [← h.2.2]; exact hc
            · split at h
              · simp at h
              · rename_i r' s2 c2 he
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rw [← h.2.2]; exact eval_records_wf ret _ _ c hc he
      | call =>
        simp only at h
        split at h
        · simp at h
        · split at h
          · simp at h; rw [← h.2.2]; exact hc
          · exact eval_records_wf _ _ s c hc h
      | withinAllowance =>
        simp only at h
        cases hwa : withinAllowance E (argsAt E M ret s ops) c with
        | none => simp [hwa] at h
        | some p =>
          obtain ⟨r, c2⟩ := p
          simp only [hwa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2.2]; exact withinAllowance_wf hc hwa
      | bitmask | equal | greaterThan | lessThan =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.2]; exact hc
      | withinRatio =>
        simp only at h
        cases hr : withinRatio E (argsAt E M ret s ops) with
        | none => simp [hr] at h
        | some _ =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2.2]; exact hc
  termination_by r => (sizeOf r, 0)

  theorem logical_records_wf (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (s : σ) → (c : List Entry) → {st : Status} → {s' : σ} →
      {c' : List Entry} → Allowance.Wf c0 → Allowance.Wf c →
      logical E M ret all c0 ks s c = some (st, s', c') → Allowance.Wf c'
    | [], s, c, st, s', c', _, hc, h => by
      unfold logical at h; simp at h; rw [← h.2.2]; exact hc
    | k :: ks, s, c, st, s', c', h0, hc, h => by
      unfold logical at h
      split at h
      · simp at h
      · rename_i r s2 c2 he
        have h2 := eval_records_wf ret k s _ (by cases all <;> simpa) he
        split at h
        · simp at h; rw [← h.2.2]; exact h2
        · exact logical_records_wf ret all c0 ks s2 c2 h0 h2 h
  termination_by ks => (sizeOf ks, 0)

  theorem iterate_records_wf (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) : (index n : Nat) → (s : σ) → (c : List Entry) → {st : Status} →
      {s' : σ} → {c' : List Entry} → Allowance.Wf c0 → Allowance.Wf c →
      iterate E M ret every ops k c0 index n s c = some (st, s', c') → Allowance.Wf c'
    | _, 0, s, c, st, s', c', _, hc, h => by
      unfold iterate at h; simp at h; rw [← h.2.2]; exact hc
    | index, n + 1, s, c, st, s', c', h0, hc, h => by
      unfold iterate at h
      split at h
      · simp at h
      · rename_i r s2 c2 he
        have h2 := eval_records_wf ret k _ _ (by cases every <;> simpa) he
        split at h
        · simp at h; rw [← h.2.2]; exact h2
        · exact iterate_records_wf ret every ops k c0 (index + 1) n s2 c2 h0 h2 h
  termination_by _ n => (sizeOf k, n + 1)
end

/-- Children that `Integrity` requires (`Some`, `Every`, `Slice`, `Call`:
    exactly one). -/
def HasKids : Rule → Prop
  | .mk op _ kids => (op = .some ∨ op = .every ∨ op = .slice ∨ op = .call) → kids ≠ []

mutual
  theorem eval_panic (ret : List Nat) : (r : Rule) → (s : σ) → (c : List Entry) →
      (∀ r', Sub r' r → HasKids r') → Allowance.Wf c → eval E M ret r s c = none →
      ∃ r', Sub r' r ∧ PanicAt E r'
    | .mk op ops kids, s, c, hk, hc, h => by
      have hk0 := hk _ (.refl _)
      simp only [HasKids] at hk0
      have hsub : ∀ k ∈ kids, ∀ r', Sub r' k → HasKids r' := fun k hkm r' hr => hk r' (.kid hkm hr)
      have lift : ∀ k ∈ kids, (∃ r', Sub r' k ∧ PanicAt E r') → ∃ r', Sub r' (.mk op ops kids) ∧ PanicAt E r' :=
        fun k hkm ⟨r', h1, h2⟩ => ⟨r', .kid hkm h1, h2⟩
      rw [eval.eq_def] at h
      simp only at h
      cases op with
      | and =>
        obtain ⟨k, hkm, hp⟩ := logical_panic' ret true c kids s c hsub hc hc h
        exact lift k hkm hp
      | or =>
        obtain ⟨k, hkm, hp⟩ := logical_panic' ret false c kids s c hsub hc hc h
        exact lift k hkm hp
      | some | every =>
        simp only at h
        split at h
        · exact absurd rfl (hk0 (by simp))
        · rename_i k rest
          split at h
          · simp at h
          · obtain hp := iterate_panic' ret _ ops k c 0 _ s c (hsub k (by simp)) hc hc h
            exact lift k (by simp) hp
      | slice =>
        simp only at h
        split at h
        · exact absurd rfl (hk0 (by simp))
        · rename_i k rest
          split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · exact lift k (by simp) (eval_panic ret k _ c (hsub k (by simp)) hc ‹_›)
              · simp at h
      | call =>
        simp only at h
        split at h
        · exact absurd rfl (hk0 (by simp))
        · rename_i k rest
          split at h
          · simp at h
          · exact lift k (by simp) (eval_panic _ k s c (hsub k (by simp)) hc h)
      | withinAllowance =>
        simp only at h
        cases hwa : withinAllowance E (argsAt E M ret s ops) c with
        | some _ => simp [hwa] at h
        | none =>
          obtain ⟨amount, -, ha⟩ := withinAllowance_panic hc hwa
          exact ⟨_, .refl _, _, ops, kids, M.reads s ret, rfl, .inr ⟨rfl, amount, ha⟩⟩
      | withinRatio =>
        simp only at h
        cases hr : withinRatio E (argsAt E M ret s ops) with
        | some _ => simp [hr] at h
        | none => exact ⟨_, .refl _, _, ops, kids, M.reads s ret, rfl, .inl ⟨rfl, hr⟩⟩
      | bitmask | equal | greaterThan | lessThan => simp at h
  termination_by r => (sizeOf r, 0)

  theorem logical_panic' (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (s : σ) → (c : List Entry) →
      (∀ k ∈ ks, ∀ r', Sub r' k → HasKids r') → Allowance.Wf c0 → Allowance.Wf c →
      logical E M ret all c0 ks s c = none → ∃ k ∈ ks, ∃ r', Sub r' k ∧ PanicAt E r'
    | [], _, _, _, _, _, h => by unfold logical at h; simp at h
    | k :: ks, s, c, hk, h0, hc, h => by
      unfold logical at h
      split at h
      · rename_i he
        exact ⟨k, by simp, eval_panic ret k s _ (hk k (by simp)) (by cases all <;> simpa) he⟩
      · rename_i r s2 c2 he
        split at h
        · simp at h
        · obtain ⟨k', hk', hp⟩ := logical_panic' ret all c0 ks s2 c2 (fun k hkm => hk k (by simp [hkm]))
            h0 (eval_records_wf E M ret k s _ (by cases all <;> simpa) he) h
          exact ⟨k', by simp [hk'], hp⟩
  termination_by ks => (sizeOf ks, 0)

  theorem iterate_panic' (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) : (index n : Nat) → (s : σ) → (c : List Entry) →
      (∀ r', Sub r' k → HasKids r') → Allowance.Wf c0 → Allowance.Wf c →
      iterate E M ret every ops k c0 index n s c = none → ∃ r', Sub r' k ∧ PanicAt E r'
    | _, 0, _, _, _, _, _, h => by unfold iterate at h; simp at h
    | index, n + 1, s, c, hk, h0, hc, h => by
      unfold iterate at h
      split at h
      · rename_i he
        exact eval_panic ret k _ _ hk (by cases every <;> simpa) he
      · rename_i r s2 c2 he
        split at h
        · simp at h
        · exact iterate_panic' ret every ops k c0 (index + 1) n s2 c2 hk h0
            (eval_records_wf E M ret k _ _ (by cases every <;> simpa) he) h
  termination_by _ n => (sizeOf k, n + 1)
end

end

/-! ## On a tree `Integrity` accepted -/

theorem treeOK_hasKids (ns : Array FNode) :
    ∀ (sc : Scope) (r : Rule), TreeOK ns sc r → ∀ r', Sub r' r → HasKids r'
  | sc, .mk op ops kids, h, r', hs => by
    rw [TreeOK_mk] at h
    cases hs with
    | refl =>
      simp only [HasKids]
      intro hop
      have := h.1
      unfold nodeOK at this
      rcases hop with rfl | rfl | rfl | rfl <;> simp at this <;> intro hk <;> subst hk <;> simp_all
    | kid hk hs' => exact treeOK_hasKids ns _ _ (h.2 _ hk) r' hs'
termination_by _ r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem hk
  simp_wf; omega

/-- **Panics.** On a tree `Integrity` accepted and records not overdrawn,
    the evaluation reverts only by an overflow at a `WithinRatio` or
    `WithinAllowance` node (`align_panic`, `withinRatio_panic`). -/
theorem evaluate_panic {E : Env} {ns : Array FNode} {rs : Array FRule} {cd : Bytes}
    {cons : List Entry} (hok : rulesOK ns rs) (hc : Allowance.Wf cons)
    (h : evaluate E (build ns) cd (buildR rs 0) cons = none) :
    ∃ r', Sub r' (buildR rs 0) ∧ PanicAt E r' := by
  unfold evaluate at h
  split at h
  · simp at h
  · split at h
    · rename_i he
      exact eval_panic E _ [] _ _ cons (treeOK_hasKids ns _ _ (tree_ok ns rs hok)) hc he
    · simp at h

end Evaluate
