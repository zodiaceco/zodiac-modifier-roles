import Evaluate.Operators

/-!
# What evaluation leaves in the location table

`eval_frame`: `Engine` writes to the location table only by `Slice`
(narrow, then restore) and by `Some` / `Every` (`scanArrayElement`, which
writes the element subtree of the Array). So a slot outside every Array's
element subtree holds, after any evaluation, what it held before: what the
scan recorded.
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

section
variable (E : Env) (cap : Nat → Bool) (cd : Bytes) (shp : Nat → Sh) (P : Nat → Prop)
  (hP : ∀ j e, elemOf shp j = some e → ∀ y ∈ e.ids, ¬ P y)
include hP

theorem elem_frame (L : Loc) (j k : Nat) : ∀ y, P y → (engine cap cd shp).elem L j k y = L y := by
  intro y hy
  simp only [engine]
  cases he : elemOf shp j with
  | none => rfl
  | some e => exact scanElementC_frame cd cap e _ _ _ _ L y (fun hm => hP j e he y hm hy)

theorem scanAll_frame (ops : List Operand) (index : Nat) :
    ∀ (L : Loc), ∀ y, P y → scanAll (engine cap cd shp) L ops index y = L y := by
  induction ops with
  | nil => intro L y _; rfl
  | cons o os ih =>
    intro L y hy
    simp only [scanAll, List.foldl_cons] at ih ⊢
    rw [ih _ y hy, elem_frame cap cd shp P hP L o.index index y hy]

mutual
  theorem eval_frame (ret : List Nat) : (r : Rule) → (L : Loc) → (c : List Entry) →
      {st : Status} → {L' : Loc} → {c' : List Entry} →
      eval E (engine cap cd shp) ret r L c = some (st, L', c') → ∀ y, P y → L' y = L y
    | .mk op ops kids, L, c, st, L', c', h => by
      rw [eval.eq_def] at h
      simp only at h
      cases op with
      | and => exact logical_frame ret true c kids L c h
      | or => exact logical_frame ret false c kids L c h
      | some | every =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            intro y _; rw [h.2.1]
          · exact iterate_frame ret _ ops k c 0 _ L c h
      | slice =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; intro y _; rw [h.2.1]
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; intro y _; rw [h.2.1]
            · split at h
              · simp at h
              · rename_i r' L2 c2 he
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl, -⟩ := h
                intro y hy
                have := eval_frame ret k _ c he y hy
                simp only [engine, Loc.set_apply] at this ⊢
                split
                · rename_i hj; rw [hj]
                · rw [this]; simp_all
      | call =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; intro y _; rw [h.2.1]
          · exact eval_frame _ k L c h
      | withinAllowance =>
        simp only at h
        cases hwa : withinAllowance E (argsAt E (engine cap cd shp) ret L ops) c with
        | none => simp [hwa] at h
        | some p =>
          simp only [hwa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          intro y _; rw [h.2.1]
      | bitmask | equal | greaterThan | lessThan =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        intro y _; rw [h.2.1]
      | withinRatio =>
        simp only at h
        cases hr : withinRatio E (argsAt E (engine cap cd shp) ret L ops) with
        | none => simp [hr] at h
        | some _ =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          intro y _; rw [h.2.1]
  termination_by r => (sizeOf r, 0)

  theorem logical_frame (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (L : Loc) → (c : List Entry) → {st : Status} → {L' : Loc} →
      {c' : List Entry} → logical E (engine cap cd shp) ret all c0 ks L c = some (st, L', c') →
      ∀ y, P y → L' y = L y
    | [], L, c, st, L', c', h => by
      unfold logical at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      intro y _; rw [h.2.1]
    | k :: ks, L, c, st, L', c', h => by
      unfold logical at h
      split at h
      · simp at h
      · rename_i r L2 c2 he
        intro y hy
        have h1 := eval_frame ret k L _ he y hy
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h1]
        · rw [logical_frame ret all c0 ks L2 c2 h y hy, h1]
  termination_by ks => (sizeOf ks, 0)

  theorem iterate_frame (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) : (index n : Nat) → (L : Loc) → (c : List Entry) → {st : Status} →
      {L' : Loc} → {c' : List Entry} →
      iterate E (engine cap cd shp) ret every ops k c0 index n L c = some (st, L', c') →
      ∀ y, P y → L' y = L y
    | _, 0, L, c, st, L', c', h => by
      unfold iterate at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      intro y _; rw [h.2.1]
    | index, n + 1, L, c, st, L', c', h => by
      unfold iterate at h
      split at h
      · simp at h
      · rename_i r L2 c2 he
        intro y hy
        have h1 := eval_frame ret k _ _ he y hy
        rw [scanAll_frame cap cd shp P hP ops index L y hy] at h1
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h1]
        · rw [iterate_frame ret every ops k c0 (index + 1) n L2 c2 h y hy, h1]
  termination_by _ n => (sizeOf k, n + 1)
end

end

end Evaluate
