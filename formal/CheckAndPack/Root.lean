import CheckAndPack.Basic

/-!
# The root's parent does not matter

`Integrity` and `Packer` never read the parent of entry `0`. Two flat
conditions equal up to it (`ShapesEq`, `RulesEq`) are accepted alike and
pack to the same bytes.
-/

namespace CheckAndPack
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate ConditionPacking

/-- Equal up to the parent of entry `0`. -/
structure ShapesEq (a b : Array FNode) : Prop where
  size : a.size = b.size
  enc : ∀ j, enc' a j = enc' b j
  lead : ∀ j : Nat, (a[j]! : FNode).lead = (b[j]! : FNode).lead
  parent : ∀ j, 1 ≤ j → par a j = par b j

section
variable {a b : Array FNode} (h : ShapesEq a b)
include h

theorem ShapesEq.kids (i : Nat) : kids a i = kids b i := by
  unfold Scan.kids; rw [h.size]
  apply List.filter_congr
  intro j _
  by_cases hj : i < j
  · simp [hj, h.parent j (by omega)]
  · simp [hj]

theorem ShapesEq.childCount (i : Nat) : childCount a i = childCount b i := by
  unfold Scan.childCount; rw [h.size]
  congr 1; apply List.filter_congr
  intro j _
  by_cases hj : 1 ≤ j
  · simp [h.parent j hj]
  · simp [hj]

theorem ShapesEq.nextChild : ∀ i, nextChild a i = nextChild b i
  | 0 => rfl
  | i + 1 => by simp only [Scan.nextChild, ShapesEq.nextChild i, h.childCount i]

theorem ShapesEq.bfs (hb : bfsOK a) : bfsOK b := by
  intro i h1 hi
  have := hb i h1 (by rw [h.size]; exact hi)
  rw [h.parent i h1] at this
  refine ⟨this.1, ?_⟩
  rcases this.2 with h2 | h2
  · exact .inl h2
  · by_cases hi1 : i = 1
    · exact .inl hi1
    · rw [h.parent (i - 1) (by omega)] at h2; exact .inr h2

theorem ShapesEq.shapesOK (hs : shapesOK a) : shapesOK b := by
  obtain ⟨h0, hb, hn⟩ := hs
  refine ⟨by rw [← h.size]; exact h0, h.bfs hb, fun i hi => ?_⟩
  have := hn i (by rw [h.size]; exact hi)
  unfold Scan.nodeOK at this ⊢
  by_cases hi0 : i = 0
  · simpa [hi0, h.enc, h.childCount] using this
  · simpa [hi0, h.enc, h.childCount, h.parent i (by omega)] using this

theorem ShapesEq.build (i : Nat) : build a i = build b i := by
  induction hm : a.size - i using Nat.strongRecOn generalizing i with
  | _ m ih =>
    have hk : ∀ j ∈ Scan.kids b i, Scan.build a j = Scan.build b j := by
      intro j hj
      rw [← h.kids] at hj
      have := (mem_kids a).mp hj
      exact ih (a.size - j) (by omega) j rfl
    rw [build_eq, build_eq, h.enc, h.lead, h.kids, List.map_congr_left hk]
    cases enc' b i with
    | array =>
      simp only
      revert hk
      cases Scan.kids b i with
      | nil => intro _; rfl
      | cons j t => intro hk; simp only [hk j (by simp)]
    | _ => rfl

theorem ShapesEq.enclF : ∀ f j, enclF a f j = enclF b f j
  | 0, _ => rfl
  | f + 1, j => by
    unfold Evaluate.enclF
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ite_false, h.parent j (by omega), h.enc, ShapesEq.enclF f]

theorem ShapesEq.nodeOK (sc : Scope) (op : Op) (ops : List Operand) (c : Nat) :
    Evaluate.nodeOK a sc op ops c ↔ Evaluate.nodeOK b sc op ops c := by
  have h1 : shapeEnc a = shapeEnc b := by funext o; simp [shapeEnc, h.enc]
  have h2 : isArr a = isArr b := by funext o; simp [isArr, h.enc]
  have h3 : isKind a = isKind b := by funext s o k; simp only [isKind, h1, h2]
  have h4 : inScope a = inScope b := by
    funext s o; simp only [inScope, encl, h.enclF, h.enc, h.size]
    cases o.src <;> rfl
  have h5 : ∀ ops ks, matchK a sc ops ks = matchK b sc ops ks := by
    intro ops
    induction ops with
    | nil =>
      intro ks
      cases ks with
      | nil => rfl
      | cons k ks =>
        by_cases hk : k = '|'
        · subst hk; rfl
        · simp [matchK]
    | cons o os ih =>
      intro ks
      induction ks with
      | nil => rfl
      | cons k ks ihk =>
        by_cases hk : k = '|'
        · subst hk; simpa only [matchK] using ihk
        · rw [matchK.eq_5 _ _ _ _ _ _ hk, matchK.eq_5 _ _ _ _ _ _ hk, ih, h3]
  unfold Evaluate.nodeOK
  simp only [h1, h3, h4, h5]

theorem ShapesEq.nextScope : nextScope a = nextScope b := by
  have h2 : isArr a = isArr b := by funext o; simp [isArr, h.enc]
  funext s op ops; simp only [Evaluate.nextScope, h2]

end

/-- Equal up to the parent of entry `0`. -/
structure RulesEq (r s : Array FRule) : Prop where
  size : r.size = s.size
  op : ∀ j : Nat, (r[j]! : FRule).op = (s[j]! : FRule).op
  ops : ∀ j : Nat, (r[j]! : FRule).ops = (s[j]! : FRule).ops
  parent : ∀ j, 1 ≤ j → rpar r j = rpar s j

theorem RulesEq.list {r s : Array FRule} (h : RulesEq r s) {α : Type} (f : List Operand → α) :
    r.toList.map (fun x => f x.ops) = s.toList.map (fun x => f x.ops) := by
  apply List.ext_getElem
  · simp [h.size]
  · intro i h1 h2
    have := h.ops i
    simp only [List.length_map, Array.length_toList] at h1 h2
    simp only [List.getElem_map, Array.getElem_toList]
    simpa [h1, h2] using congrArg f this

theorem integrity_congr {a b : Array FNode} {r s : Array FRule} (h : ShapesEq a b)
    (g : RulesEq r s) (hI : integrityOK a r) : integrityOK b s := by
  obtain ⟨hs, hsz, ha, hne, hrs, hbfs, hnode, hlit, hsum⟩ := hI
  have hcc : ∀ i, rchildCount r i = rchildCount s i := by
    intro i; unfold rchildCount; rw [g.size]
    congr 1; apply List.filter_congr
    intro j _
    by_cases hj : 1 ≤ j
    · simp [g.parent j hj]
    · simp [hj]
  have hsc : ∀ f i, scopeF a r f i = scopeF b s f i := by
    intro f
    induction f with
    | zero => intro i; rfl
    | succ f ih =>
      intro i
      unfold scopeF
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ite_false, g.parent i (by omega), ih, g.op, g.ops, h.nextScope]
  refine ⟨h.shapesOK hs, by rw [← h.size]; exact hsz, ?_, by rw [← g.size]; exact hne,
    by rw [← g.size]; exact hrs, ?_, ?_, ?_, ?_⟩
  · unfold arraysOK at ha ⊢; simpa only [h.size, h.enc] using ha
  · intro i h1 hi
    have := hbfs i h1 (by rw [g.size]; exact hi)
    rw [g.parent i h1] at this
    refine ⟨this.1, ?_⟩
    rcases this.2 with h2 | h2
    · exact .inl h2
    · by_cases hi1 : i = 1
      · exact .inl hi1
      · rw [g.parent (i - 1) (by omega)] at h2; exact .inr h2
  · intro i hi
    have := hnode i (by rw [g.size]; exact hi)
    rw [h.nodeOK] at this
    simpa only [scopeOf, hsc, hcc, g.op, g.ops] using this
  · have e : r.toList.flatMap (·.ops) = s.toList.flatMap (·.ops) := by
      simp only [List.flatMap_def]; rw [g.list (fun x => x)]
    unfold litOffsetsOK at hlit ⊢; rw [← e]; exact hlit
  · rw [← g.list List.length]; exact hsum

end CheckAndPack
