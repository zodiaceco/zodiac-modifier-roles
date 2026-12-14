import Evaluate.Relate

/-!
# Faithful evaluation: `Engine` reads the current value

**Main theorem** (`evaluate_faithful`): for every condition `Integrity`
accepts and every calldata that encodes a value `v` the shapes describe,
`Engine.evaluate` returns what the same rule walk returns on `v` directly
(`evaluateSpec`): each `Calldata` operand on node `j` reads `bytesOf` the
component of `v` at `j` (`compAt`), with the element the enclosing `Some` /
`Every` is at for each Array on the way, cut to the open `Slice` window;
each `Length` operand that component's length (or the window's); a cleared
variant branch reads nothing (`Malformed`). Calldata that encodes no value
is `Malformed` (`DecoderFaithfulness.strict_reading`).

So no operand ever reads a stale element slot from another iteration, an
element of an Array that is not being iterated, or an unset slot other
than a cleared variant branch. This is what `Integrity`'s rule scoping
(`specs/integrity.md` §5) is for: the proof uses exactly `_inScope` for
every `Calldata` / `Length` operand, and `Some` / `Every`'s "not already
iterated" (`c`).

Structure: `TreeT` is what the proof needs of `Integrity` on the tree
(`treeT_of_ok`); `eng_frame` / `spec_frame`: what an evaluation leaves of
the tables; `sim`: the two walks agree whenever the tables are related
(`Rel`, `Relate.lean`).
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-! ## What the proof needs of `Integrity` -/

section
variable (R : Sh)

/-- The Arrays a node hands to its child as iterated. -/
def nextI (op : Op) (ops : List Operand) (I : List Nat) : List Nat :=
  if op = .some ∨ op = .every then ops.map (·.index) ++ I else I

/-- `Integrity` on one node, on the tree: `Calldata` / `Length` operands in
    scope; `Some` / `Every` over in-scope Arrays not yet iterated; a `Slice`
    target in scope. -/
def NodeT (I : List Nat) (op : Op) (ops : List Operand) : Prop :=
  (∀ o ∈ ops, (o.src = .calldata ∨ o.src = .length) → o.index ∈ scopeIds I R) ∧
  ((op = .some ∨ op = .every) → ∀ o ∈ ops, o.src = .calldata ∧ o.index ∉ I ∧
    ∃ e, SubSh (.array o.index e) R) ∧
  (op = .slice → (∃ o ∈ ops, o.src = .calldata ∧ (ops.getD 0 default).index = o.index) ∧
    (ops.getD 0 default).index ∈ scopeIds I R)

def TreeT : List Nat → Rule → Prop
  | I, .mk op ops kids => NodeT R I op ops ∧ ∀ k ∈ kids, TreeT (nextI op ops I) k
termination_by _ r => sizeOf r
decreasing_by have := List.sizeOf_lt_of_mem ‹k ∈ kids›; simp_wf; omega

theorem TreeT_mk {I : List Nat} {op : Op} {ops : List Operand} {kids : List Rule} :
    TreeT R I (.mk op ops kids) ↔ NodeT R I op ops ∧ ∀ k ∈ kids, TreeT R (nextI op ops I) k := by
  rw [TreeT]

end

section
variable (ns : Array FNode) (hok : shapesOK ns)
include hok

theorem nodeT_of_ok {sc : Scope} {op : Op} {ops : List Operand} {n : Nat}
    (h : nodeOK ns sc op ops n) : NodeT (build ns 0) sc.iterated op ops := by
  unfold nodeOK at h
  obtain ⟨-, hin, h⟩ := h
  have hsc : ∀ o ∈ ops, (o.src = .calldata ∨ o.src = .length) → o.index < ns.size ∧
      o.index ∈ scopeIds sc.iterated (build ns 0) := by
    intro o ho hs
    have := List.all_eq_true.mp hin o ho
    unfold inScope at this
    rcases hs with hs | hs <;> rw [hs] at this <;> simp only [decide_eq_true_eq] at this <;>
      exact ⟨this.1, inScope_tree ns hok _ _ this.1 (fun a ha => by
        simpa using List.all_eq_true.mp this.2.2 a ha)⟩
  refine ⟨fun o ho hs => (hsc o ho hs).2, fun hop o ho => ?_, fun hop => ?_⟩
  · rcases hop with rfl | rfl <;>
    · simp only [List.all_eq_true, decide_eq_true_eq] at h
      have h2 := h.2.2 o ho
      unfold isKind shapeEnc at h2
      by_cases hcd : o.src = .calldata
      · simp only [hcd, ite_true] at h2
        have hlt := (hsc o ho (.inl hcd)).1
        obtain ⟨e, he⟩ := build_array ns hok hlt h2.2
        refine ⟨hcd, fun hI => ?_, e, he ▸ build_sub ns hok _ hlt⟩
        have hc := h2.1
        simp [isArr, hcd, h2.2, hI] at hc
      · simp [hcd] at h2
  · subst hop
    rcases ops with _ | ⟨o, ops⟩
    · simp [matchK] at h
    · rw [show "cn|n".toList = ['c', 'n', '|', 'n'] from rfl] at h
      have hm : isKind ns sc o 'c' = true ∧ matchK ns sc ops ['n', '|', 'n'] = true := by
        simpa [matchK] using h.2.1
      have := hm.1
      unfold isKind at this
      simp only [decide_eq_true_eq] at this
      exact ⟨⟨o, by simp, this.1, rfl⟩, (hsc o (by simp) (.inl this.1)).2⟩

theorem treeT_of_ok : ∀ (sc : Scope) (r : Rule), TreeOK ns sc r → TreeT (build ns 0) sc.iterated r
  | sc, .mk op ops kids, h => by
    rw [TreeOK_mk] at h
    rw [TreeT_mk]
    refine ⟨nodeT_of_ok ns hok h.1, fun k hk => ?_⟩
    have := treeT_of_ok _ k (h.2 k hk)
    have heq : nextI op ops sc.iterated = (nextScope ns sc op ops).iterated := by
      unfold nextI nextScope; cases op <;> simp
    rw [heq]; exact this
termination_by _ r => sizeOf r
decreasing_by have := List.sizeOf_lt_of_mem hk; simp_wf; omega

end

/-! ## Frames -/

section
variable (E : Env) (cap : Nat → Bool) (cd : Bytes) {R : Sh} (v : Val) {shp : Nat → Sh} (hn : R.ids.Nodup)
  (hshp : ∀ t, SubSh t R → shp t.id = t)

/-- Operands a `Some` / `Every` iterates: Arrays not iterated yet. -/
def IterOps (R : Sh) (I : List Nat) (ops : List Operand) : Prop :=
  ∀ o ∈ ops, o.index ∉ I ∧ ∃ e, SubSh (.array o.index e) R

include hn hshp in
theorem scanAll_eng_frame {I : List Nat} {ops : List Operand} (hops : IterOps R I ops) (k : Nat) :
    ∀ (L : Loc), ∀ j ∈ scopeIds I R, scanAll (engine cap cd shp) L ops k j = L j := by
  induction ops with
  | nil => intro L j _; rfl
  | cons o os ih =>
    intro L j hj
    simp only [scanAll, List.foldl_cons] at ih ⊢
    rw [ih (fun o' ho' => hops o' (by simp [ho'])) _ j hj]
    obtain ⟨hI, e, hs⟩ := hops o (by simp)
    have hsh : shp o.index = .array o.index e := hshp _ hs
    simp only [engine, elemOf, hsh]
    exact scanElementC_frame cd cap e _ _ _ _ L j (fun hm => hI (scope_elem hn hs hm hj))

theorem scanAll_spec {ops : List Operand} (k : Nat) : ∀ (S : SpecSt),
    (scanAll (spec R v) S ops k).w = S.w ∧
      ∀ b, (∀ o ∈ ops, o.index ≠ b) → (scanAll (spec R v) S ops k).β b = S.β b := by
  induction ops with
  | nil => intro S; exact ⟨rfl, fun _ _ => rfl⟩
  | cons o os ih =>
    intro S
    simp only [scanAll, List.foldl_cons] at ih ⊢
    obtain ⟨h1, h2⟩ := ih ((spec R v).elem S o.index k)
    refine ⟨h1, fun b hb => ?_⟩
    rw [h2 b (fun o' ho' => hb o' (by simp [ho']))]
    simp only [spec]
    rw [if_neg (Ne.symm (hb o (by simp)))]

theorem iterOps_of {I : List Nat} {op : Op} {ops : List Operand} (h : NodeT R I op ops)
    (hop : op = .some ∨ op = .every) : IterOps R I ops :=
  fun o ho => let h' := h.2.1 hop o ho; ⟨h'.2.1, h'.2.2⟩

theorem nextI_iter {op : Op} {ops : List Operand} {I : List Nat} (hop : op = .some ∨ op = .every) :
    nextI op ops I = ops.map (·.index) ++ I := by
  unfold nextI; rw [if_pos hop]

theorem nextI_other {op : Op} {ops : List Operand} {I : List Nat} (hop : ¬(op = .some ∨ op = .every)) :
    nextI op ops I = I := by
  unfold nextI; rw [if_neg hop]

theorem sub_nextI (op : Op) (ops : List Operand) (I : List Nat) : ∀ x ∈ I, x ∈ nextI op ops I := by
  intro x hx; unfold nextI; split <;> simp [hx]

include hn hshp

mutual
  theorem eng_frame (ret : List Nat) : (r : Rule) → (I : List Nat) → (L : Loc) → (c : List Entry) →
      {st : Status} → {L' : Loc} → {c' : List Entry} → TreeT R I r →
      eval E (engine cap cd shp) ret r L c = some (st, L', c') → ∀ j ∈ scopeIds I R, L' j = L j
    | .mk op ops kids, I, L, c, st, L', c', ht, h => by
      rw [TreeT_mk] at ht
      rw [eval.eq_def] at h
      simp only at h
      cases op with
      | and => exact logical_frame' ret true c kids I L c (by simpa [nextI] using ht.2) h
      | or => exact logical_frame' ret false c kids I L c (by simpa [nextI] using ht.2) h
      | some | every =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            intro j _; rw [h.2.1]
          · exact iterate_frame' ret _ ops k c I 0 _ L c (iterOps_of ht.1 (by simp))
              (by have := ht.2 k (by simp); rwa [nextI_iter (by simp)] at this) h
      | slice =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; intro j _; rw [h.2.1]
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; intro j _; rw [h.2.1]
            · split at h
              · simp at h
              · rename_i r' L2 c2 he
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl, -⟩ := h
                intro j hj
                have := eng_frame ret k I _ c
                  (by have := ht.2 k (by simp); rwa [nextI_other (by simp)] at this) he j hj
                simp only [engine, Loc.set_apply] at this ⊢
                split
                · rename_i hjt; rw [hjt]
                · rw [this]; simp_all
      | call =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; intro j _; rw [h.2.1]
          · exact eng_frame _ k I L c
              (by have := ht.2 k (by simp); rwa [nextI_other (by simp)] at this) h
      | withinAllowance =>
        simp only at h
        cases hwa : withinAllowance E (argsAt E (engine cap cd shp) ret L ops) c with
        | none => simp [hwa] at h
        | some p =>
          simp only [hwa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          intro j _; rw [h.2.1]
      | bitmask | equal | greaterThan | lessThan =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        intro j _; rw [h.2.1]
      | withinRatio =>
        simp only at h
        cases hr : withinRatio E (argsAt E (engine cap cd shp) ret L ops) with
        | none => simp [hr] at h
        | some _ =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          intro j _; rw [h.2.1]
  termination_by r => (sizeOf r, 0)

  theorem logical_frame' (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (I : List Nat) → (L : Loc) → (c : List Entry) → {st : Status} → {L' : Loc} →
      {c' : List Entry} → (∀ k ∈ ks, TreeT R I k) →
      logical E (engine cap cd shp) ret all c0 ks L c = some (st, L', c') → ∀ j ∈ scopeIds I R, L' j = L j
    | [], I, L, c, st, L', c', _, h => by
      unfold logical at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      intro j _; rw [h.2.1]
    | k :: ks, I, L, c, st, L', c', ht, h => by
      unfold logical at h
      split at h
      · simp at h
      · rename_i r L2 c2 he
        intro j hj
        have h1 := eng_frame ret k I L _ (ht k (by simp)) he j hj
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h1]
        · rw [logical_frame' ret all c0 ks I L2 c2 (fun k hk => ht k (by simp [hk])) h j hj, h1]
  termination_by ks => (sizeOf ks, 0)

  theorem iterate_frame' (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) (I : List Nat) : (index n : Nat) → (L : Loc) → (c : List Entry) →
      {st : Status} → {L' : Loc} → {c' : List Entry} → IterOps R I ops →
      TreeT R (ops.map (·.index) ++ I) k →
      iterate E (engine cap cd shp) ret every ops k c0 index n L c = some (st, L', c') →
      ∀ j ∈ scopeIds I R, L' j = L j
    | _, 0, L, c, st, L', c', _, _, h => by
      unfold iterate at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      intro j _; rw [h.2.1]
    | index, n + 1, L, c, st, L', c', hops, ht, h => by
      unfold iterate at h
      split at h
      · simp at h
      · rename_i r L2 c2 he
        intro j hj
        have h1 := eng_frame ret k _ _ _ ht he j
          (scopeIds_mono (fun x hx => by simp [hx]) R j hj)
        rw [scanAll_eng_frame cap cd hn hshp hops index L j hj] at h1
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h1]
        · rw [iterate_frame' ret every ops k c0 I (index + 1) n L2 c2 hops ht h j hj, h1]
  termination_by _ n => (sizeOf k, n + 1)
end

end

section
variable (E : Env) {R : Sh} (v : Val)

/-- What the specification's walk leaves: the same windows, and the same
    bindings for the Arrays iterated around it. -/
def SpecKeep (I : List Nat) (S S' : SpecSt) : Prop := S'.w = S.w ∧ ∀ b ∈ I, S'.β b = S.β b

theorem SpecKeep.refl (I : List Nat) (S : SpecSt) : SpecKeep I S S := ⟨rfl, fun _ _ => rfl⟩

theorem SpecKeep.trans {I : List Nat} {S1 S2 S3 : SpecSt} (h1 : SpecKeep I S1 S2) (h2 : SpecKeep I S2 S3) :
    SpecKeep I S1 S3 := ⟨h2.1.trans h1.1, fun b hb => (h2.2 b hb).trans (h1.2 b hb)⟩

theorem SpecKeep.mono {I I' : List Nat} {S S' : SpecSt} (h : SpecKeep I' S S') (hI : ∀ x ∈ I, x ∈ I') :
    SpecKeep I S S' := ⟨h.1, fun b hb => h.2 b (hI b hb)⟩

mutual
  theorem spec_frame (ret : List Nat) : (r : Rule) → (I : List Nat) → (S : SpecSt) → (c : List Entry) →
      {st : Status} → {S' : SpecSt} → {c' : List Entry} → TreeT R I r →
      eval E (spec R v) ret r S c = some (st, S', c') → SpecKeep I S S'
    | .mk op ops kids, I, S, c, st, S', c', ht, h => by
      rw [TreeT_mk] at ht
      rw [eval.eq_def] at h
      simp only at h
      cases op with
      | and => exact logical_sframe ret true c kids I S c (by simpa [nextI] using ht.2) h
      | or => exact logical_sframe ret false c kids I S c (by simpa [nextI] using ht.2) h
      | some | every =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact .refl _ _
          · exact iterate_sframe ret _ ops k c I 0 _ S c (iterOps_of ht.1 (by simp))
              (by have := ht.2 k (by simp); rwa [nextI_iter (by simp)] at this) h
      | slice =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact .refl _ _
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact .refl _ _
            · split at h
              · simp at h
              · rename_i r' S2 c2 he
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl, -⟩ := h
                have hk := spec_frame ret k I _ c
                  (by have := ht.2 k (by simp); rwa [nextI_other (by simp)] at this) he
                refine ⟨?_, fun b hb => ?_⟩
                · funext i
                  simp only [spec]
                  split
                  · rename_i hi; rw [hi]
                  · rw [hk.1]; simp only [spec]; rw [if_neg ‹_›]
                · simp only [spec]; rw [hk.2 b hb]; rfl
      | call =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact .refl _ _
          · exact spec_frame _ k I S c
              (by have := ht.2 k (by simp); rwa [nextI_other (by simp)] at this) h
      | withinAllowance =>
        simp only at h
        cases hwa : withinAllowance E (argsAt E (spec R v) ret S ops) c with
        | none => simp [hwa] at h
        | some p =>
          simp only [hwa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2.1]; exact .refl _ _
      | bitmask | equal | greaterThan | lessThan =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]; exact .refl _ _
      | withinRatio =>
        simp only at h
        cases hr : withinRatio E (argsAt E (spec R v) ret S ops) with
        | none => simp [hr] at h
        | some _ =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2.1]; exact .refl _ _
  termination_by r => (sizeOf r, 0)

  theorem logical_sframe (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (I : List Nat) → (S : SpecSt) → (c : List Entry) → {st : Status} →
      {S' : SpecSt} → {c' : List Entry} → (∀ k ∈ ks, TreeT R I k) →
      logical E (spec R v) ret all c0 ks S c = some (st, S', c') → SpecKeep I S S'
    | [], I, S, c, st, S', c', _, h => by
      unfold logical at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]; exact .refl _ _
    | k :: ks, I, S, c, st, S', c', ht, h => by
      unfold logical at h
      split at h
      · simp at h
      · rename_i r S2 c2 he
        have h1 := spec_frame ret k I S _ (ht k (by simp)) he
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact h1
        · exact h1.trans (logical_sframe ret all c0 ks I S2 c2 (fun k hk => ht k (by simp [hk])) h)
  termination_by ks => (sizeOf ks, 0)

  theorem iterate_sframe (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) (I : List Nat) : (index n : Nat) → (S : SpecSt) → (c : List Entry) →
      {st : Status} → {S' : SpecSt} → {c' : List Entry} → IterOps R I ops →
      TreeT R (ops.map (·.index) ++ I) k →
      iterate E (spec R v) ret every ops k c0 index n S c = some (st, S', c') → SpecKeep I S S'
    | _, 0, S, c, st, S', c', _, _, h => by
      unfold iterate at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]; exact .refl _ _
    | index, n + 1, S, c, st, S', c', hops, ht, h => by
      unfold iterate at h
      split at h
      · simp at h
      · rename_i r S2 c2 he
        have hs := scanAll_spec (R := R) v index (ops := ops) S
        have h0 : SpecKeep I S (scanAll (spec R v) S ops index) :=
          ⟨hs.1, fun b hb => hs.2 b (fun o ho he' => (hops o ho).1 (he' ▸ hb))⟩
        have h1 := h0.trans ((spec_frame ret k _ _ _ ht he).mono (fun x hx => by simp [hx]))
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact h1
        · exact h1.trans (iterate_sframe ret every ops k c0 I (index + 1) n S2 c2 hops ht h)
  termination_by _ n => (sizeOf k, n + 1)
end

end

/-! ## The simulation -/

/-- Status and records of an outcome. -/
def proj {σ : Type} (o : Outcome σ) : Option (Status × List Entry) := o.map fun x => (x.1, x.2.2)

theorem rel_perm {cap : Nat → Bool} {cd : Bytes} {R : Sh} {v : Val} {I I' : List Nat} {L : Loc} {S : SpecSt}
    (h : ∀ x, x ∈ I ↔ x ∈ I') (hr : Rel cap cd R v I L S) : Rel cap cd R v I' L S := by
  have hs := scopeIds_congr h R
  exact ⟨fun t ht hsc hc => hr.slots t ht (hs ▸ hsc) hc, fun j hj => hr.wins j (hs ▸ hj),
    fun b hb => hs ▸ hr.iter b ((h b).mpr hb)⟩

theorem lengths_congr {σ1 σ2 : Type} (M1 : Mem σ1) (M2 : Mem σ2) (s1 : σ1) (s2 : σ2) :
    ∀ (ops : List Operand), (∀ o ∈ ops, M1.ln s1 o.index = M2.ln s2 o.index) →
      lengths M1 s1 ops = lengths M2 s2 ops
  | [], _ => rfl
  | o :: os, h => by
    unfold lengths
    simp only
    rw [h o (by simp)]
    cases M2.ln s2 o.index with
    | none => rfl
    | some n =>
      simp only
      have : ∀ os' : List Operand, (∀ o ∈ os', M1.ln s1 o.index = M2.ln s2 o.index) →
          lengths.go M1 s1 n os' = lengths.go M2 s2 n os' := by
        intro os'
        induction os' with
        | nil => intro _; rfl
        | cons o' os' ih =>
          intro h'
          simp only [lengths.go]
          rw [h' o' (by simp), ih (fun o ho => h' o (by simp [ho]))]
      exact this os (fun o' ho' => h o' (by simp [ho']))

section
variable (E : Env) {cap : Nat → Bool} {cd : Bytes} (hcd : cd.length < 2 ^ 200) {R : Sh} (hwR : R.WF) (hn : R.ids.Nodup)
  {v : Val} {shp : Nat → Sh} (hshp : ∀ t, SubSh t R → shp t.id = t)

include hn in
theorem spec_ln_keep {I : List Nat} {S S' : SpecSt} (hk : SpecKeep I S S') {a : Nat}
    (ha : a ∈ scopeIds I R) : (spec R v).ln S' a = (spec R v).ln S a := by
  simp only [spec]
  rw [hk.1, compAt_congr S'.β a S.β R v (fun b e hs he => hk.2 b (scope_elem hn hs he ha))]

include hn in
theorem args_eq {I : List Nat} {L : Loc} {S : SpecSt} (hr : Rel cap cd R v I L S) (ret : List Nat)
    {ops : List Operand} (hops : ∀ o ∈ ops, (o.src = .calldata ∨ o.src = .length) → o.index ∈ scopeIds I R)
    (hcs : ∀ o ∈ ops, (o.src = .calldata ∨ o.src = .length) → cap o.index = true) :
    argsAt E (engine cap cd shp) ret L ops = argsAt E (spec R v) ret S ops := by
  unfold argsAt args
  apply List.map_congr_left
  intro o ho
  simp only [Prod.mk.injEq, true_and]
  unfold asBytes
  cases hs : o.src with
  | calldata =>
    simp only [Mem.reads, engine, spec]
    exact rd_eq hr (hops o ho (.inl hs)) (hcs o ho (.inl hs))
  | length =>
    simp only [Mem.reads, engine, spec]
    rw [ln_eq hr (hops o ho (.inr hs)) (hcs o ho (.inr hs))]
  | _ => rfl

include hcd hwR hn hshp

/-- `scanAll` over the Arrays of a `Some` / `Every` relates the tables for
    its child. -/
theorem scanAll_rel (I0 : List Nat) (k : Nat) :
    ∀ (ops : List Operand) (acc : List Nat) (L : Loc) (S : SpecSt),
      Rel cap cd R v (acc ++ I0) L S → (∀ b ∈ acc, b ∈ scopeIds I0 R) →
      (∀ j, j ∉ scopeIds I0 R → S.w j = none) → (∀ b ∈ I0, b ∈ scopeIds I0 R) →
      (∀ o ∈ ops, o.index ∈ scopeIds I0 R ∧ o.index ∉ I0 ∧ ∃ e, SubSh (.array o.index e) R) →
      (∀ o ∈ ops, cap o.index = true) →
      (∀ o ∈ ops, ∃ len, (spec R v).ln S o.index = some len ∧ k < len) →
      Rel cap cd R v ((ops.map (·.index)).reverse ++ acc ++ I0)
        (scanAll (engine cap cd shp) L ops k) (scanAll (spec R v) S ops k)
  | [], acc, L, S, hr, _, _, _, _, _, _ => by simpa [scanAll] using hr
  | o :: os, acc, L, S, hr, hacc, hw0, hi0, hops, hcs, hln => by
    obtain ⟨hsc, hI0, e, hsub⟩ := hops o (by simp)
    obtain ⟨len, hl, hk⟩ := hln o (by simp)
    have hr' := elem_rel hcd hwR hn hshp hr (scopeIds_mono (fun x hx => by simp [hx]) R _ hsc)
      (hcs o (by simp)) hsub
      (fun b hb hbe => by
        have hb0 : b ∈ scopeIds I0 R := by
          rcases List.mem_append.mp hb with hb | hb
          · exact hacc b hb
          · exact hi0 b hb
        exact hI0 (scope_elem hn hsub hbe hb0))
      (fun j hj => hw0 j (fun hjs => hI0 (scope_elem hn hsub hj hjs))) hl hk
    have hkeep : SpecKeep I0 S ((spec R v).elem S o.index k) :=
      ⟨rfl, fun b hb => by
        simp only [spec]
        have : b ≠ o.index := fun h => hI0 (h ▸ hb)
        rw [if_neg this]⟩
    have := scanAll_rel I0 k os (o.index :: acc) ((engine cap cd shp).elem L o.index k)
      ((spec R v).elem S o.index k) (by simpa using hr')
      (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hsc
        · exact hacc b hb)
      (fun j hj => hw0 j hj) hi0 (fun o' ho' => hops o' (by simp [ho']))
      (fun o' ho' => hcs o' (by simp [ho']))
      (fun o' ho' => by
        obtain ⟨len', hl', hk'⟩ := hln o' (by simp [ho'])
        exact ⟨len', by rw [spec_ln_keep hn hkeep (hops o' (by simp [ho'])).1]; exact hl', hk'⟩)
    simp only [scanAll, List.foldl_cons] at this ⊢
    simpa using this

omit hcd hwR hn hshp in
theorem proj_restore {σ : Type} (f : σ → σ) : ∀ (o : Outcome σ),
    proj (match o with | none => none | some (r, s', c') => some (r, f s', c')) = proj o
  | none => rfl
  | some (r, s', c') => rfl

omit hcd hwR hn hshp in
theorem proj_map {σ : Type} (s : σ) : ∀ (o : Option (Status × List Entry)),
    proj (o.map fun (r, c') => (r, s, c')) = o
  | none => rfl
  | some (r, c') => rfl

omit hcd hwR hn hshp in
theorem proj_map1 {σ : Type} (s : σ) (c : List Entry) : ∀ (o : Option Status),
    proj (o.map fun r => (r, s, c)) = o.map fun r => (r, c)
  | none => rfl
  | some r => rfl

omit hcd hwR hn hshp in
theorem bounds_le {start : Arg} {fin : Option Arg} {len st en : Nat}
    (h : bounds start fin len = some (st, en)) : st ≤ en ∧ en ≤ len := by
  obtain ⟨s, e, -, -, h1, h2, h3, rfl, rfl⟩ := bounds_ok.mp h
  omega

mutual
  theorem sim_eval (ret : List Nat) : (r : Rule) → (I : List Nat) → (L : Loc) → (S : SpecSt) →
      (c : List Entry) → (∀ j ∈ captures r, cap j = true) → TreeT R I r → Rel cap cd R v I L S →
      proj (eval E (engine cap cd shp) ret r L c) = proj (eval E (spec R v) ret r S c)
    | .mk op ops kids, I, L, S, c, hC, ht, hr => by
      rw [TreeT_mk] at ht
      have hcs : ∀ o ∈ ops, (o.src = .calldata ∨ o.src = .length) → cap o.index = true :=
        fun o ho hs => hC _ (captures_op ho hs)
      have hck : ∀ k ∈ kids, ∀ j ∈ captures k, cap j = true := fun k hk j hj => hC j (captures_kid hk hj)
      have hargs := args_eq E (shp := shp) hn hr ret ht.1.1 hcs
      rw [eval.eq_def, eval.eq_def]
      simp only
      cases op with
      | and => exact sim_logical ret true c kids I L S c hck (by simpa [nextI] using ht.2) hr
      | or => exact sim_logical ret false c kids I L S c hck (by simpa [nextI] using ht.2) hr
      | some | every =>
        simp only
        cases kids with
        | nil => rfl
        | cons k rest =>
          simp only
          have hscope : ∀ o ∈ ops, o.index ∈ scopeIds I R :=
            fun o ho => ht.1.1 o ho (.inl (ht.1.2.1 (by simp) o ho).1)
          have hcap : ∀ o ∈ ops, cap o.index = true :=
            fun o ho => hcs o ho (.inl (ht.1.2.1 (by simp) o ho).1)
          rw [lengths_congr (engine cap cd shp) (spec R v) L S ops
            (fun o ho => by simp only [engine, spec]; exact ln_eq hr (hscope o ho) (hcap o ho))]
          cases hl : lengths (spec R v) S ops with
          | error st => rfl
          | ok n =>
            exact sim_iterate ret _ ops k c I 0 n L S c (iterOps_of ht.1 (by simp)) hscope hcap
              (hck k (by simp))
              (by have := ht.2 k (by simp); rwa [nextI_iter (by simp)] at this) hr
              (fun o ho => lengths_ok (spec R v) hl o ho) (by omega)
      | slice =>
        simp only
        cases kids with
        | nil => rfl
        | cons k rest =>
          simp only
          have hts := (ht.1.2.2 rfl).2
          have htc : cap (ops.getD 0 default).index = true := by
            obtain ⟨o, ho, hsrc, hoi⟩ := (ht.1.2.2 rfl).1
            rw [hoi]; exact hcs o ho (.inl hsrc)
          have hl : (engine cap cd shp).ln L (ops.getD 0 default).index =
              (spec R v).ln S (ops.getD 0 default).index := by
            simp only [engine, spec]; exact ln_eq hr hts htc
          rw [hl, hargs]
          cases hln : (spec R v).ln S (ops.getD 0 default).index with
          | none => rfl
          | some len =>
            simp only
            cases hb : bounds (nth (argsAt E (spec R v) ret S ops) 1)
                (if ops.length = 3 then some (nth (argsAt E (spec R v) ret S ops) 2) else none) len with
            | none => rfl
            | some p =>
              obtain ⟨st, en⟩ := p
              simp only
              obtain ⟨hle1, hle2⟩ := bounds_le hb
              have ih := sim_eval ret k I ((engine cap cd shp).narrow L (ops.getD 0 default).index st en)
                ((spec R v).narrow S (ops.getD 0 default).index st en) c (hck k (by simp))
                (by have := ht.2 k (by simp); rwa [nextI_other (by simp)] at this)
                (narrow_rel hr hts htc hln hle1 hle2)
              generalize eval E (engine cap cd shp) ret k
                ((engine cap cd shp).narrow L (ops.getD 0 default).index st en) c = o1 at ih ⊢
              generalize eval E (spec R v) ret k
                ((spec R v).narrow S (ops.getD 0 default).index st en) c = o2 at ih ⊢
              rcases o1 with _ | ⟨r1, L2, c1⟩ <;> rcases o2 with _ | ⟨r2, S2, c2⟩ <;> simp_all [proj]
      | call =>
        simp only
        cases kids with
        | nil => rfl
        | cons k rest =>
          simp only
          rw [hargs]
          cases callExec E (argsAt E (spec R v) ret S ops) with
          | error st => rfl
          | ok ws =>
            exact sim_eval ws k I L S c (hck k (by simp))
              (by have := ht.2 k (by simp); rwa [nextI_other (by simp)] at this) hr
      | withinAllowance => simp only; rw [hargs, proj_map, proj_map]
      | withinRatio => simp only; rw [hargs, proj_map1, proj_map1]
      | bitmask | equal | greaterThan | lessThan => simp only; rw [hargs]; rfl
  termination_by r => (sizeOf r, 0)

  theorem sim_logical (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (I : List Nat) → (L : Loc) → (S : SpecSt) → (c : List Entry) →
      (∀ k ∈ ks, ∀ j ∈ captures k, cap j = true) → (∀ k ∈ ks, TreeT R I k) → Rel cap cd R v I L S →
      proj (logical E (engine cap cd shp) ret all c0 ks L c) = proj (logical E (spec R v) ret all c0 ks S c)
    | [], _, _, _, _, _, _, _ => by unfold logical; rfl
    | k :: ks, I, L, S, c, hck, ht, hr => by
      unfold logical
      have ih := sim_eval ret k I L S (if all then c else c0) (hck k (by simp)) (ht k (by simp)) hr
      cases h1 : eval E (engine cap cd shp) ret k L (if all then c else c0) with
      | none =>
        cases h2 : eval E (spec R v) ret k S (if all then c else c0) with
        | none => rfl
        | some _ => rw [h1, h2] at ih; simp [proj] at ih
      | some p1 =>
        cases h2 : eval E (spec R v) ret k S (if all then c else c0) with
        | none => rw [h1, h2] at ih; simp [proj] at ih
        | some p2 =>
          obtain ⟨r1, L2, c1⟩ := p1
          obtain ⟨r2, S2, c2⟩ := p2
          rw [h1, h2] at ih
          simp only [proj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ih
          obtain ⟨rfl, rfl⟩ := ih
          simp only
          split
          · rfl
          · have hr2 : Rel cap cd R v I L2 S2 := by
              have hs := spec_frame E v ret k I S _ (ht k (by simp)) h2
              exact rel_congr hn hr (fun j hj => eng_frame E cap cd hn hshp ret k I L _ (ht k (by simp)) h1 j hj)
                hs.1 hs.2
            exact sim_logical ret all c0 ks I L2 S2 c1 (fun k hk => hck k (by simp [hk])) (fun k hk => ht k (by simp [hk])) hr2
  termination_by ks => (sizeOf ks, 0)

  theorem sim_iterate (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) (I : List Nat) : (index n : Nat) → (L : Loc) → (S : SpecSt) → (c : List Entry) →
      IterOps R I ops → (∀ o ∈ ops, o.index ∈ scopeIds I R) → (∀ o ∈ ops, cap o.index = true) →
      (∀ j ∈ captures k, cap j = true) → TreeT R (ops.map (·.index) ++ I) k →
      Rel cap cd R v I L S → ∀ {N : Nat}, (∀ o ∈ ops, (spec R v).ln S o.index = some N) → index + n = N →
      proj (iterate E (engine cap cd shp) ret every ops k c0 index n L c) =
        proj (iterate E (spec R v) ret every ops k c0 index n S c)
    | _, 0, _, _, _, _, _, _, _, _, _, _, _, _ => by unfold iterate; rfl
    | index, n + 1, L, S, c, hops, hscope, hcap, hck, ht, hr, N, hln, hN => by
      unfold iterate
      -- the element scans relate the tables for the child
      have hr1 : Rel cap cd R v (ops.map (·.index) ++ I)
          (scanAll (engine cap cd shp) L ops index) (scanAll (spec R v) S ops index) := by
        have := scanAll_rel hcd hwR hn hshp I index ops [] L S (by simpa using hr) (by simp)
          hr.wins hr.iter (fun o ho => ⟨hscope o ho, hops o ho⟩) hcap
          (fun o ho => ⟨N, hln o ho, by omega⟩)
        exact rel_perm (I := (ops.map (·.index)).reverse ++ [] ++ I) (fun x => by simp) this
      have ih := sim_eval ret k _ _ _ (if every then c else c0) hck ht hr1
      cases h1 : eval E (engine cap cd shp) ret k (scanAll (engine cap cd shp) L ops index) (if every then c else c0) with
      | none =>
        cases h2 : eval E (spec R v) ret k (scanAll (spec R v) S ops index) (if every then c else c0) with
        | none => rfl
        | some _ => rw [h1, h2] at ih; simp [proj] at ih
      | some p1 =>
        cases h2 : eval E (spec R v) ret k (scanAll (spec R v) S ops index) (if every then c else c0) with
        | none => rw [h1, h2] at ih; simp [proj] at ih
        | some p2 =>
          obtain ⟨r1, L2, c1⟩ := p1
          obtain ⟨r2, S2, c2⟩ := p2
          rw [h1, h2] at ih
          simp only [proj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ih
          obtain ⟨rfl, rfl⟩ := ih
          simp only
          split
          · rfl
          · have hs := scanAll_spec (R := R) v index (ops := ops) S
            have h0 : SpecKeep I S (scanAll (spec R v) S ops index) :=
              ⟨hs.1, fun b hb => hs.2 b (fun o ho he' => (hops o ho).1 (he' ▸ hb))⟩
            have hkeep := h0.trans ((spec_frame E v ret k _ _ _ ht h2).mono (fun x hx => by simp [hx]))
            have hr2 : Rel cap cd R v I L2 S2 :=
              rel_congr hn hr (fun j hj => by
                rw [eng_frame E cap cd hn hshp ret k _ _ _ ht h1 j (scopeIds_mono (fun x hx => by simp [hx]) R j hj),
                  scanAll_eng_frame cap cd hn hshp hops index L j hj]) hkeep.1 hkeep.2
            exact sim_iterate ret every ops k c0 I (index + 1) n L2 S2 c1 hops hscope hcap hck ht hr2
              (fun o ho => by rw [spec_ln_keep hn hkeep (hscope o ho)]; exact hln o ho) (by omega)
  termination_by _ n => (sizeOf k, n + 1)
end

end

/-! ## Main theorem -/

/-- **Faithful evaluation.** For every condition `Integrity` accepts
    (`shapesOK`, `rulesOK`) and every calldata that is the content of a value
    `v` the shapes describe, `Engine.evaluate` returns exactly what the rule
    walk returns on `v` itself (`evaluateSpec`): the same status, the same
    records, and a panic exactly when it panics. Every `Calldata` /
    `Length` operand reads the component of `v` at its node, at the current
    element of every enclosing `Some` / `Every`, in the open `Slice` window;
    never a stale element slot, never an unset slot except a cleared variant
    branch. -/
theorem evaluate_faithful (E : Env) {ns : Array FNode} {rs : Array FRule}
    (hok : shapesOK ns) (hrs : rulesOK ns rs) {cd : Bytes} (hcd : cd.length < 2 ^ 200)
    {v : Val} (hd : Desc (build ns 0) v) (hc : content v = cd) (cons : List Entry) :
    evaluate E (build ns) cd (buildR rs 0) cons = evaluateSpec E (build ns 0) v (buildR rs 0) cons := by
  obtain ⟨hb, hw, hn⟩ := integrity_wf ns hok
  have h0 : 0 < ns.size := by have := hok.1; omega
  have hshp : ∀ t, SubSh t (build ns 0) → build ns t.id = t :=
    fun t ht => (sub_build ns hok ht 0 h0 rfl).symm
  obtain ⟨hok', hgood⟩ := scan_locations cd hcd (build ns 0) v hb hw hn hd hc
  have hat : At cd 0 (content v) := by rw [hc]; simpa using At_take cd 0 cd.length (by omega)
  generalize hcap : capOf (buildR rs 0) = cap
  have hrel : Rel cap cd (build ns 0) v [] (scanCap cap cd (build ns 0)).2 SpecSt.init := by
    refine ⟨fun t ht hsc hct => ?_, fun _ _ => rfl, fun b hb => by simp at hb⟩
    rw [scanCap_slot cd cap _ hw hn hok' hct]
    exact slot_goodB _ cd hcd (build ns 0) v 0 _ hb hgood hd hat hw hn t ht hsc
  have hsim := sim_eval E hcd hw hn hshp [] (buildR rs 0) [] _ SpecSt.init cons
    (fun j hj => by rw [← hcap]; exact capOf_iff.mpr hj)
    (treeT_of_ok ns hok rootScope _ (tree_ok ns rs hrs)) hrel
  unfold evaluate evaluateSpec
  rw [hcap, scanCap_accepts cd cap _ hw hn, if_neg (by simp [hok'])]
  revert hsim
  generalize eval E (engine cap cd (build ns)) [] (buildR rs 0) (scanCap cap cd (build ns 0)).2 cons = o1
  generalize eval E (spec (build ns 0) v) [] (buildR rs 0) SpecSt.init cons = o2
  rcases o1 with _ | ⟨r1, L2, c1⟩ <;> rcases o2 with _ | ⟨r2, S2, c2⟩ <;> simp [proj]

/-- Calldata that encodes no value the shapes describe is `Malformed`
    (`DecoderFaithfulness.strict_reading`). -/
theorem evaluate_malformed (E : Env) {ns : Array FNode} (hok : shapesOK ns) (r : Rule)
    {cd : Bytes} (hcd : cd.length < 2 ^ 200) (h : ¬∃ v, Desc (build ns 0) v ∧ content v = cd)
    (cons : List Entry) : evaluate E (build ns) cd r cons = some (.malformed, cons) := by
  obtain ⟨-, hw, hn⟩ := integrity_wf ns hok
  unfold evaluate
  rw [scanCap_accepts cd _ _ hw hn]
  have : (scan cd (build ns 0)).1 = false := by
    cases hs : (scan cd (build ns 0)).1
    · rfl
    · exact absurd ((strict_reading ns hok cd hcd).mp hs) h
  rw [if_pos this]

end Evaluate
