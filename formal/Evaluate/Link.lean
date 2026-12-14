import Evaluate.Slots

/-!
# The packed shape array as a tree

For a shape array `Integrity` accepts (`shapesOK`):

* `sub_build`: every node of `build ns 0` is `build ns` of its index, so
  `ctx.rootShape.atIndex(j)` (`build ns j`) is node `j` of the tree;
* `build_sub`: every index is a node of the tree;
* `inScope_tree`: `Integrity._inScope` (every enclosing Array of the
  operand's shape is iterated, by `encl`) puts the shape in the tree's
  scope (`scopeIds`).
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

def _root_.DecoderFaithfulness.Scan.Sh.kids : Sh → List Sh
  | .word _ => []
  | .buffer _ _ ks => ks
  | .tuple _ ks => ks
  | .array _ e => [e]

section
variable (ns : Array FNode)

theorem build_id (i : Nat) : (build ns i).id = i := by
  rw [build_eq]
  cases enc' ns i <;> (try rfl)
  simp only
  cases kids ns i <;> rfl

/-- The children of `build ns i` are `build ns` of its children (an Array
    has its one child). -/
theorem build_kids (hok : shapesOK ns) (i : Nat) (hi : i < ns.size) :
    (build ns i).kids = (kids ns i).map (build ns) := by
  rw [build_eq]
  cases he : enc' ns i
  · have hn := hok.2.2 i hi
    simp only [DecoderFaithfulness.Scan.nodeOK, he] at hn
    have hc : childCount ns i = 0 := by simpa using hn.1
    have := kids_length ns hok.2.1 i
    rw [hc] at this
    simp [Sh.kids, List.eq_nil_of_length_eq_zero this]
  · simp [Sh.kids]
  · have hn := hok.2.2 i hi
    simp only [DecoderFaithfulness.Scan.nodeOK, he] at hn
    have hc : childCount ns i = 1 := by simpa using hn.2.2.1
    obtain ⟨j, hj⟩ := kids_one ns hok.2.1 hc
    simp [hj, Sh.kids]
  · simp [Sh.kids]

theorem mem_kids_sub {s t : Sh} (h : t ∈ s.kids) : SubSh t s := by
  cases s with
  | word => simp [Sh.kids] at h
  | buffer => exact .buffer h (.refl _)
  | tuple => exact .tuple h (.refl _)
  | array => simp [Sh.kids] at h; subst h; exact .array (.refl _)

/-- Every node of the tree is `build ns` of its index. -/
theorem sub_build (hok : shapesOK ns) : ∀ {t s : Sh}, SubSh t s →
    ∀ i, i < ns.size → s = build ns i → t = build ns t.id := by
  intro t s h
  induction h with
  | refl s => intro i _ hs; rw [hs, build_id]
  | @buffer i' lead ks k t hk _ ih =>
    intro i hi hs
    have hks : ks = (kids ns i).map (build ns) := by
      have := build_kids ns hok i hi; rw [← hs] at this; simpa [Sh.kids] using this
    rw [hks] at hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact ih j ((mem_kids ns).mp hj).1 rfl
  | @tuple i' ks k t hk _ ih =>
    intro i hi hs
    have hks : ks = (kids ns i).map (build ns) := by
      have := build_kids ns hok i hi; rw [← hs] at this; simpa [Sh.kids] using this
    rw [hks] at hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact ih j ((mem_kids ns).mp hj).1 rfl
  | @array i' e t _ ih =>
    intro i hi hs
    have hks : [e] = (kids ns i).map (build ns) := by
      have := build_kids ns hok i hi; rw [← hs] at this; simpa [Sh.kids] using this
    have he : e ∈ (kids ns i).map (build ns) := by rw [← hks]; simp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact ih j ((mem_kids ns).mp hj).1 rfl

/-- Every index is a node of the tree. -/
theorem build_sub (hok : shapesOK ns) : ∀ j, j < ns.size → SubSh (build ns j) (build ns 0) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    cases j with
    | zero => exact .refl _
    | succ m =>
      have hp := (hok.2.1 (m + 1) (by omega) hj).1
      have hpj : m + 1 ∈ kids ns (par ns (m + 1)) := (mem_kids ns).mpr ⟨hj, hp, rfl⟩
      have hin : build ns (m + 1) ∈ (build ns (par ns (m + 1))).kids := by
        rw [build_kids ns hok _ (by omega)]; exact List.mem_map.mpr ⟨_, hpj, rfl⟩
      exact (mem_kids_sub hin).trans (ih _ hp (by omega))

theorem build_array (hok : shapesOK ns) {j : Nat} (hj : j < ns.size) (he : enc' ns j = .array) :
    ∃ e, build ns j = .array j e := by
  have hn := hok.2.2 j hj
  simp only [DecoderFaithfulness.Scan.nodeOK, he] at hn
  have hc : childCount ns j = 1 := by simpa using hn.2.2.1
  obtain ⟨k, hk⟩ := kids_one ns hok.2.1 hc
  rw [build_eq]; simp only [he, hk]; exact ⟨_, rfl⟩

theorem build_not_array (hok : shapesOK ns) {j : Nat} (he : enc' ns j ≠ .array) :
    ∀ e, build ns j ≠ .array j e := by
  intro e h
  rw [build_eq] at h
  cases hh : enc' ns j <;> simp_all <;> split at h <;> simp_all

/-! ## Scope -/

theorem enclF_eq (hb : bfsOK ns) : ∀ (f j : Nat), j < ns.size → j ≤ f → enclF ns f j = encl ns j := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro j hj hf
    unfold encl
    cases f with
    | zero => have : j = 0 := by omega
              subst this; simp [enclF]
    | succ f =>
      cases j with
      | zero => simp [enclF]
      | succ j =>
        simp only [enclF, Nat.add_one_ne_zero, ite_false]
        have hp := (hb (j + 1) (by omega) hj).1
        rw [ih f (by omega) _ (by omega) (by omega), ih j (by omega) _ (by omega) (by omega)]

theorem encl_step (hb : bfsOK ns) {j : Nat} (h1 : 1 ≤ j) (hj : j < ns.size) :
    encl ns j = (if enc' ns (par ns j) = .array then [par ns j] else []) ++ encl ns (par ns j) := by
  have hp := (hb j h1 hj).1
  conv => lhs; unfold encl
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [enclF, Nat.add_one_ne_zero, ite_false]
  rw [enclF_eq ns hb m _ (by omega) (by omega)]

theorem id_mem_scope (I : List Nat) (s : Sh) : s.id ∈ scopeIds I s := by
  cases s <;> simp [scopeIds, Sh.id]

/-- A child of an in-scope node is in scope, unless the node is an Array
    that is not iterated. -/
theorem scope_child (I : List Nat) {tp tk s : Sh} (h : SubSh tp s) (htk : tk ∈ tp.kids)
    (harr : ∀ i e, tp = .array i e → i ∈ I) : s.ids.Nodup →
    tp.id ∈ scopeIds I s → tk.id ∈ scopeIds I s := by
  induction h with
  | refl s =>
    intro _ _
    cases s with
    | word => simp [Sh.kids] at htk
    | buffer i lead ks =>
      simp only [scopeIds, List.mem_cons]
      exact .inr (mem_scopeAll.mpr ⟨tk, htk, id_mem_scope I tk⟩)
    | tuple i ks =>
      simp only [scopeIds, List.mem_cons]
      exact .inr (mem_scopeAll.mpr ⟨tk, htk, id_mem_scope I tk⟩)
    | array i e =>
      simp only [Sh.kids, List.mem_singleton] at htk; subst tk
      simp only [scopeIds, List.mem_cons]
      rw [if_pos (harr i e rfl)]
      exact .inr (id_mem_scope I _)
  | @buffer i lead ks k t hk hs ih =>
    intro hn hsc
    have hne : t.id ≠ i := fun h => by
      simp only [Sh.ids, List.nodup_cons] at hn
      exact hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, hs.id_mem⟩)
    simp only [Sh.ids, List.nodup_cons] at hn
    simp only [scopeIds, List.mem_cons, hne, false_or] at hsc ⊢
    obtain ⟨k', hk', hsc'⟩ := mem_scopeAll.mp hsc
    have hkk : k' = k := same_branch hn.2 hk' hk (scopeIds_sub_ids I k' _ hsc') hs.id_mem
    subst hkk
    exact .inr (mem_scopeAll.mpr ⟨k', hk', ih htk harr (nodup_of_mem hn.2 hk') hsc'⟩)
  | @tuple i ks k t hk hs ih =>
    intro hn hsc
    have hne : t.id ≠ i := fun h => by
      simp only [Sh.ids, List.nodup_cons] at hn
      exact hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, hs.id_mem⟩)
    simp only [Sh.ids, List.nodup_cons] at hn
    simp only [scopeIds, List.mem_cons, hne, false_or] at hsc ⊢
    obtain ⟨k', hk', hsc'⟩ := mem_scopeAll.mp hsc
    have hkk : k' = k := same_branch hn.2 hk' hk (scopeIds_sub_ids I k' _ hsc') hs.id_mem
    subst hkk
    exact .inr (mem_scopeAll.mpr ⟨k', hk', ih htk harr (nodup_of_mem hn.2 hk') hsc'⟩)
  | @array i e t hs ih =>
    intro hn hsc
    simp only [Sh.ids, List.nodup_cons] at hn
    have hne : t.id ≠ i := fun h => hn.1 (h ▸ hs.id_mem)
    simp only [scopeIds, List.mem_cons, hne, false_or] at hsc ⊢
    split at hsc
    · rename_i hi; simp only [hi, ite_true]; exact .inr (ih htk harr hn.2 hsc)
    · simp at hsc

/-- **`Integrity._inScope` on the tree.** A shape whose enclosing Arrays
    (`encl`) are all iterated is in the tree's scope. -/
theorem inScope_tree (hok : shapesOK ns) (I : List Nat) : ∀ j, j < ns.size →
    (∀ a ∈ encl ns j, a ∈ I) → j ∈ scopeIds I (build ns 0) := by
  have hn := (integrity_wf ns hok).2.2
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj hall
    cases j with
    | zero => have := id_mem_scope I (build ns 0); rwa [build_id] at this
    | succ m =>
      have hp := (hok.2.1 (m + 1) (by omega) hj).1
      rw [encl_step ns hok.2.1 (by omega) hj] at hall
      have hpI := ih _ hp (by omega) (fun a ha => hall a (List.mem_append_right _ ha))
      have hpj : m + 1 ∈ kids ns (par ns (m + 1)) := (mem_kids ns).mpr ⟨hj, hp, rfl⟩
      have hin : build ns (m + 1) ∈ (build ns (par ns (m + 1))).kids := by
        rw [build_kids ns hok _ (by omega)]; exact List.mem_map.mpr ⟨_, hpj, rfl⟩
      have := scope_child I (build_sub ns hok _ (by omega)) hin (fun i e he => by
          have hi : i = par ns (m + 1) := by
            have := build_id ns (par ns (m + 1)); rw [he] at this; exact this
          subst hi
          have hpa : enc' ns (par ns (m + 1)) = .array := Classical.byContradiction fun hc =>
            build_not_array ns hok hc e he
          exact hall _ (List.mem_append_left _ (by simp [hpa])))
        hn (by rw [build_id]; exact hpI)
      rwa [build_id] at this

end

end Evaluate
