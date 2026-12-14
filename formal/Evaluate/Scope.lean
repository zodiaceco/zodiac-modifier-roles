import Evaluate.Unique

/-!
# Scope on the shape tree

* `scopeIds I s`: the nodes of `s` whose every enclosing `Array` is in `I`
  (iterated): `Integrity`'s `_inScope` on the tree (`inScope_tree`).
* `SubSh t s`: `t` is a node of `s`. For the tree `Packer` lays out,
  the node with index `j` is `build ns j` (`sub_build`, `build_sub`).
* What `compAt` depends on: nothing outside the subtree (`compAt_out`),
  the element bindings of the enclosing Arrays only (`compAt_congr`), and
  below an Array, the element it is bound to (`compAt_factor`).
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

mutual
  /-- The nodes whose enclosing Arrays are all in `I`. -/
  def scopeIds (I : List Nat) : Sh → List Nat
    | .word i => [i]
    | .buffer i _ ks => i :: scopeAll I ks
    | .tuple i ks => i :: scopeAll I ks
    | .array i e => i :: (if i ∈ I then scopeIds I e else [])
  def scopeAll (I : List Nat) : List Sh → List Nat
    | [] => []
    | k :: ks => scopeIds I k ++ scopeAll I ks
end

/-- `t` is a node of `s`. -/
inductive SubSh : Sh → Sh → Prop
  | refl (s : Sh) : SubSh s s
  | buffer {i lead : Nat} {ks : List Sh} {k t : Sh} : k ∈ ks → SubSh t k → SubSh t (.buffer i lead ks)
  | tuple {i : Nat} {ks : List Sh} {k t : Sh} : k ∈ ks → SubSh t k → SubSh t (.tuple i ks)
  | array {i : Nat} {e t : Sh} : SubSh t e → SubSh t (.array i e)

theorem SubSh.trans {a b c : Sh} (h1 : SubSh a b) (h2 : SubSh b c) : SubSh a c := by
  induction h2 with
  | refl => exact h1
  | buffer hk _ ih => exact .buffer hk (ih h1)
  | tuple hk _ ih => exact .tuple hk (ih h1)
  | array _ ih => exact .array (ih h1)

theorem mem_idsAll {j : Nat} : ∀ {ks : List Sh}, j ∈ idsAll ks ↔ ∃ k ∈ ks, j ∈ k.ids
  | [] => by simp [idsAll]
  | k :: ks => by simp [idsAll, mem_idsAll]

theorem mem_scopeAll {I : List Nat} {j : Nat} : ∀ {ks : List Sh},
    j ∈ scopeAll I ks ↔ ∃ k ∈ ks, j ∈ scopeIds I k
  | [] => by simp [scopeAll]
  | k :: ks => by simp [scopeAll, mem_scopeAll]

theorem SubSh.id_mem {t s : Sh} (h : SubSh t s) : t.id ∈ s.ids := by
  induction h with
  | refl s => cases s <;> simp [Sh.id, Sh.ids]
  | buffer hk _ ih => simp only [Sh.ids, List.mem_cons]; exact .inr (mem_idsAll.mpr ⟨_, hk, ih⟩)
  | tuple hk _ ih => simp only [Sh.ids, List.mem_cons]; exact .inr (mem_idsAll.mpr ⟨_, hk, ih⟩)
  | array _ ih => simp only [Sh.ids, List.mem_cons]; exact .inr ih

theorem SubSh.ids_sub {t s : Sh} (h : SubSh t s) : ∀ x ∈ t.ids, x ∈ s.ids := by
  induction h with
  | refl => exact fun x hx => hx
  | buffer hk _ ih => intro x hx; simp only [Sh.ids, List.mem_cons]; exact .inr (mem_idsAll.mpr ⟨_, hk, ih x hx⟩)
  | tuple hk _ ih => intro x hx; simp only [Sh.ids, List.mem_cons]; exact .inr (mem_idsAll.mpr ⟨_, hk, ih x hx⟩)
  | array _ ih => intro x hx; simp only [Sh.ids, List.mem_cons]; exact .inr (ih x hx)

theorem id_mem_ids (s : Sh) : s.id ∈ s.ids := (SubSh.refl s).id_mem

/-- Every slot index of `s` is a node of `s`. -/
theorem exists_sub : ∀ (s : Sh) (j : Nat), j ∈ s.ids → ∃ t, SubSh t s ∧ t.id = j
  | .word i, j, h => by simp [Sh.ids] at h; subst h; exact ⟨_, .refl _, rfl⟩
  | .buffer i lead ks, j, h => by
    simp only [Sh.ids, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, .refl _, rfl⟩
    · obtain ⟨k, hk, hj⟩ := mem_idsAll.mp h
      obtain ⟨t, ht, rfl⟩ := exists_sub k j hj
      exact ⟨t, .buffer hk ht, rfl⟩
  | .tuple i ks, j, h => by
    simp only [Sh.ids, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, .refl _, rfl⟩
    · obtain ⟨k, hk, hj⟩ := mem_idsAll.mp h
      obtain ⟨t, ht, rfl⟩ := exists_sub k j hj
      exact ⟨t, .tuple hk ht, rfl⟩
  | .array i e, j, h => by
    simp only [Sh.ids, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, .refl _, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := exists_sub e j h
      exact ⟨t, .array ht, rfl⟩
termination_by s => sizeOf s
decreasing_by all_goals (try have := List.sizeOf_lt_of_mem hk); all_goals (simp_wf; omega)

theorem scopeIds_sub_ids (I : List Nat) : ∀ (s : Sh), ∀ x ∈ scopeIds I s, x ∈ s.ids
  | .word i, x, h => by simpa [scopeIds, Sh.ids] using h
  | .buffer i _ ks, x, h => by
    simp only [scopeIds, List.mem_cons, Sh.ids] at h ⊢
    rcases h with h | h
    · exact .inl h
    · obtain ⟨k, hk, hx⟩ := mem_scopeAll.mp h
      exact .inr (mem_idsAll.mpr ⟨k, hk, scopeIds_sub_ids I k x hx⟩)
  | .tuple i ks, x, h => by
    simp only [scopeIds, List.mem_cons, Sh.ids] at h ⊢
    rcases h with h | h
    · exact .inl h
    · obtain ⟨k, hk, hx⟩ := mem_scopeAll.mp h
      exact .inr (mem_idsAll.mpr ⟨k, hk, scopeIds_sub_ids I k x hx⟩)
  | .array i e, x, h => by
    simp only [scopeIds, List.mem_cons, Sh.ids] at h ⊢
    rcases h with h | h
    · exact .inl h
    · split at h
      · exact .inr (scopeIds_sub_ids I e x h)
      · simp at h
termination_by s => sizeOf s
decreasing_by all_goals (try have := List.sizeOf_lt_of_mem hk); all_goals (simp_wf; omega)

/-- **In scope, an element node's Array is iterated.** -/
theorem scope_elem {I : List Nat} : ∀ {s : Sh} {a : Nat} {e : Sh} {j : Nat},
    s.ids.Nodup → SubSh (.array a e) s → j ∈ e.ids → j ∈ scopeIds I s → a ∈ I := by
  intro s
  induction s using Sh.rec (motive_2 := fun ks => ∀ {a e j}, (idsAll ks).Nodup →
      (∃ k ∈ ks, SubSh (.array a e) k) → j ∈ e.ids → j ∈ scopeAll I ks → a ∈ I) with
  | word i =>
    intro a e j _ hs hj _
    cases hs
  | buffer i lead ks ih =>
    intro a e j hn hs hj hsc
    cases hs with
    | buffer hk hs =>
      simp only [scopeIds, List.mem_cons] at hsc
      rcases hsc with rfl | hsc
      · exfalso
        simp only [Sh.ids] at hn
        have hin := (SubSh.array (i := a) (SubSh.refl e)).ids_sub j hj
        exact (List.nodup_cons.mp hn).1 (mem_idsAll.mpr ⟨_, hk, (hs.ids_sub) j hin⟩)
      · exact ih (List.nodup_cons.mp hn).2 ⟨_, hk, hs⟩ hj hsc
  | tuple i ks ih =>
    intro a e j hn hs hj hsc
    cases hs with
    | tuple hk hs =>
      simp only [scopeIds, List.mem_cons] at hsc
      rcases hsc with rfl | hsc
      · exfalso
        simp only [Sh.ids] at hn
        have hin := (SubSh.array (i := a) (SubSh.refl e)).ids_sub j hj
        exact (List.nodup_cons.mp hn).1 (mem_idsAll.mpr ⟨_, hk, (hs.ids_sub) j hin⟩)
      · exact ih (List.nodup_cons.mp hn).2 ⟨_, hk, hs⟩ hj hsc
  | array i e' ih =>
    intro a e j hn hs hj hsc
    simp only [Sh.ids] at hn
    have hn' := List.nodup_cons.mp hn
    cases hs with
    | refl =>
      simp only [scopeIds, List.mem_cons] at hsc
      rcases hsc with rfl | hsc
      · exact absurd hj hn'.1
      · split at hsc
        · assumption
        · simp at hsc
    | array hs =>
      simp only [scopeIds, List.mem_cons] at hsc
      rcases hsc with rfl | hsc
      · exfalso
        have hin := (SubSh.array (i := a) (SubSh.refl e)).ids_sub j hj
        exact hn'.1 (hs.ids_sub j hin)
      · split at hsc
        · exact ih hn'.2 hs hj hsc
        · simp at hsc
  | nil => rename_i _ h _ _; simp at h
  | cons k ks ihk ihks =>
    rename_i a e j hn hs hj hsc
    simp only [idsAll] at hn
    rw [List.nodup_append] at hn
    simp only [scopeAll, List.mem_append] at hsc
    obtain ⟨k', hk', hs'⟩ := hs
    rcases List.mem_cons.mp hk' with rfl | hk'
    · rcases hsc with hsc | hsc
      · exact ihk hn.1 hs' hj hsc
      · exfalso
        have hin := (SubSh.array (i := a) (SubSh.refl e)).ids_sub j hj
        have h1 := hs'.ids_sub j hin
        obtain ⟨k2, hk2, hj2⟩ := mem_scopeAll.mp hsc
        exact hn.2.2 j h1 j (mem_idsAll.mpr ⟨k2, hk2, scopeIds_sub_ids I k2 j hj2⟩) rfl
    · rcases hsc with hsc | hsc
      · exfalso
        have hin := (SubSh.array (i := a) (SubSh.refl e)).ids_sub j hj
        have h1 := hs'.ids_sub j hin
        exact hn.2.2 j (scopeIds_sub_ids I k j hsc) j (mem_idsAll.mpr ⟨k', hk', h1⟩) rfl
      · exact ihks hn.2.1 ⟨k', hk', hs'⟩ hj hsc

/-! ## `compAt` -/

section
variable (β : Nat → Nat)

/-- The singleton-buffer step of `compAt`. -/
noncomputable def bufStep (j : Nat) (k : Sh) (x : Val) : Option Val :=
  match x with
  | .call _ args => compAt β j k (paramsVal k args)
  | _ => none

theorem compAt_word (j i : Nat) (x : Val) : compAt β j (.word i) x = if i = j then some x else none := by
  rw [compAt]

theorem compAt_tuple (j i : Nat) (ks : List Sh) (x : Val) :
    compAt β j (.tuple i ks) x =
      if i = j then some x else match x with | .tuple vs => compL β j ks vs | _ => none := by
  cases x <;> simp [compAt]

theorem compAt_array (j i : Nat) (e : Sh) (x : Val) :
    compAt β j (.array i e) x =
      if i = j then some x else match x with
        | .array vs => (vs[β i]?).bind (compAt β j e) | _ => none := by
  cases x with
  | array vs => rw [compAt]; split <;> simp_all; split <;> simp_all
  | _ => simp [compAt]

theorem compAt_buffer1 (j i lead : Nat) (k : Sh) (x : Val) :
    compAt β j (.buffer i lead [k]) x = if i = j then some x else bufStep β j k x := by
  cases x <;> simp [compAt, bufStep]

theorem compAt_bufferV (j i lead : Nat) (ks : List Sh) (h : ∀ k, ks ≠ [k]) (x : Val) :
    compAt β j (.buffer i lead ks) x = if i = j then some x else compV β j ks (content x) := by
  rw [compAt.eq_8]; intro k hk; exact h k hk

theorem compAt_self (s : Sh) (x : Val) : compAt β s.id s x = some x := by
  cases s with
  | word i => simp [compAt_word, Sh.id]
  | tuple i ks => simp [compAt_tuple, Sh.id]
  | array i e => simp [compAt_array, Sh.id]
  | buffer i lead ks =>
    by_cases h : ∃ k, ks = [k]
    · obtain ⟨k, rfl⟩ := h; simp [compAt_buffer1, Sh.id]
    · simp [compAt_bufferV β _ _ _ ks (fun k hk => h ⟨k, hk⟩), Sh.id]

/-- `compAt` is `none` outside the subtree. -/
theorem compAt_out (j : Nat) : ∀ (s : Sh) (x : Val), j ∉ s.ids → compAt β j s x = none := by
  intro s
  induction s using Sh.rec (motive_2 := fun ks => ∀ (vs : List Val) (b : Bytes), j ∉ idsAll ks →
      compL β j ks vs = none ∧ compV β j ks b = none) with
  | word i => intro x h; simp only [Sh.ids, List.mem_singleton] at h; simp [compAt_word, Ne.symm h]
  | tuple i ks ih =>
    intro x h
    simp only [Sh.ids, List.mem_cons, not_or] at h
    rw [compAt_tuple, if_neg (Ne.symm h.1)]
    cases x <;> simp [(ih _ [] h.2).1]
  | array i e ih =>
    intro x h
    simp only [Sh.ids, List.mem_cons, not_or] at h
    rw [compAt_array, if_neg (Ne.symm h.1)]
    cases x with
    | array vs => cases vs[β i]? <;> simp [ih _ h.2]
    | _ => simp
  | buffer i lead ks ih =>
    intro x h
    simp only [Sh.ids, List.mem_cons, not_or] at h
    by_cases hk : ∃ k, ks = [k]
    · obtain ⟨k, rfl⟩ := hk
      rw [compAt_buffer1, if_neg (Ne.symm h.1)]
      unfold bufStep
      cases x with
      | call pre args =>
        have := (ih [paramsVal k args] [] h.2).1
        simpa [compL, Option.or_none] using this
      | _ => rfl
    · rw [compAt_bufferV β _ _ _ ks (fun k h' => hk ⟨k, h'⟩), if_neg (Ne.symm h.1)]
      exact (ih [] _ h.2).2
  | nil => rename_i vs b _; constructor <;> (cases vs <;> simp [compL, compV])
  | cons k ks ihk ihks =>
    rename_i vs b h
    simp only [idsAll, List.mem_append, not_or] at h
    constructor
    · cases vs with
      | nil => simp [compL]
      | cons y ys => rw [compL, ihk y h.1, (ihks ys b h.2).1]; rfl
    · rw [compV, (ihks [] b h.2).2]
      split
      · rw [ihk _ h.1]; rfl
      · rfl

/-- `compAt` reads the element bindings of the enclosing Arrays only. -/
theorem compAt_congr (j : Nat) (β' : Nat → Nat) : ∀ (s : Sh) (x : Val),
    (∀ a e, SubSh (.array a e) s → j ∈ e.ids → β a = β' a) →
    compAt β j s x = compAt β' j s x := by
  intro s
  induction s using Sh.rec (motive_2 := fun ks => ∀ (vs : List Val) (b : Bytes),
      (∀ a e, (∃ k ∈ ks, SubSh (.array a e) k) → j ∈ e.ids → β a = β' a) →
      compL β j ks vs = compL β' j ks vs ∧ compV β j ks b = compV β' j ks b) with
  | word i => intro x _; simp [compAt_word]
  | tuple i ks ih =>
    intro x h
    rw [compAt_tuple, compAt_tuple]
    cases x <;> simp [(ih _ [] (fun a e ⟨k, hk, hs⟩ => h a e (.tuple hk hs))).1]
  | array i e ih =>
    intro x h
    rw [compAt_array, compAt_array]
    split
    · rfl
    · rename_i hij
      cases x with
      | array vs =>
        simp only
        by_cases hj : j ∈ e.ids
        · rw [h i e (.refl _) hj]
          cases vs[β' i]? with
          | none => rfl
          | some y => simp [ih y (fun a e' hs he' => h a e' (.array hs) he')]
        · cases vs[β i]? <;> cases vs[β' i]? <;> simp [compAt_out β j e _ hj, compAt_out β' j e _ hj]
      | _ => rfl
  | buffer i lead ks ih =>
    intro x h
    have h' : ∀ a e, (∃ k ∈ ks, SubSh (.array a e) k) → j ∈ e.ids → β a = β' a :=
      fun a e ⟨k, hk, hs⟩ => h a e (.buffer hk hs)
    by_cases hk : ∃ k, ks = [k]
    · obtain ⟨k, rfl⟩ := hk
      rw [compAt_buffer1, compAt_buffer1]
      unfold bufStep
      cases x with
      | call pre args =>
        have := (ih [paramsVal k args] [] h').1
        simp only [compL, Option.or_none] at this
        simp only [this]
      | _ => rfl
    · rw [compAt_bufferV β _ _ _ ks (fun k h' => hk ⟨k, h'⟩),
        compAt_bufferV β' _ _ _ ks (fun k h' => hk ⟨k, h'⟩), (ih [] _ h').2]
  | nil => rename_i vs b _; constructor <;> (cases vs <;> simp [compL, compV])
  | cons k ks ihk ihks =>
    rename_i vs b h
    have h1 : ∀ a e, SubSh (.array a e) k → j ∈ e.ids → β a = β' a :=
      fun a e hs he => h a e ⟨k, by simp, hs⟩ he
    have h2 : ∀ a e, (∃ k ∈ ks, SubSh (.array a e) k) → j ∈ e.ids → β a = β' a :=
      fun a e ⟨k', hk', hs⟩ he => h a e ⟨k', by simp [hk'], hs⟩ he
    constructor
    · cases vs with
      | nil => simp [compL]
      | cons y ys => rw [compL, compL, ihk y h1, (ihks ys b h2).1]
    · rw [compV, compV, (ihks [] b h2).2]
      split
      · rw [ihk _ h1]
      · rfl

theorem compL_out (j : Nat) : ∀ (ks : List Sh) (vs : List Val), j ∉ idsAll ks → compL β j ks vs = none
  | [], vs, _ => by cases vs <;> simp [compL]
  | k :: ks, [], _ => by simp [compL]
  | k :: ks, y :: ys, h => by
    simp only [idsAll, List.mem_append, not_or] at h
    rw [compL, compAt_out β j k y h.1, compL_out j ks ys h.2]; rfl

theorem compV_out (j : Nat) : ∀ (ks : List Sh) (b : Bytes), j ∉ idsAll ks → compV β j ks b = none
  | [], b, _ => by simp [compV]
  | k :: ks, b, h => by
    simp only [idsAll, List.mem_append, not_or] at h
    rw [compV, compV_out j ks b h.2]
    split
    · rw [compAt_out β j k _ h.1]; rfl
    · rfl

theorem disjoint_of_nodup {k : Sh} {ks : List Sh} (h : (idsAll (k :: ks)).Nodup) {x : Nat}
    (hx : x ∈ k.ids) : x ∉ idsAll ks := by
  simp only [idsAll] at h
  rw [List.nodup_append] at h
  exact fun hm => h.2.2 x hx x hm rfl

/-- In a tuple, node `j` of field `n` reads in that field's value. -/
theorem compL_pos (j : Nat) : ∀ (ks : List Sh) (vs : List Val) (n : Nat) (k : Sh),
    (idsAll ks).Nodup → ks[n]? = some k → j ∈ k.ids → compL β j ks vs = vs[n]?.bind (compAt β j k)
  | [], _, _, _, _, h, _ => by simp at h
  | k0 :: ks, [], n, k, _, _, _ => by simp [compL]
  | k0 :: ks, y :: ys, 0, k, hn, hk, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
    rw [compL, compL_out β j ks ys (disjoint_of_nodup hn hj)]
    simp
  | k0 :: ks, y :: ys, n + 1, k, hn, hk, hj => by
    simp only [List.getElem?_cons_succ] at hk
    have hjk : j ∈ idsAll ks := mem_idsAll.mpr ⟨k, List.mem_of_getElem? hk, hj⟩
    have hj0 : j ∉ k0.ids := fun h => disjoint_of_nodup hn h hjk
    simp only [idsAll] at hn
    rw [compL, compAt_out β j k0 y hj0, compL_pos j ks ys n k (List.nodup_append.mp hn).2.1 hk hj]
    simp

/-- The variant step of `compV` for branch `k`. -/
noncomputable def varStep (j : Nat) (k : Sh) (b : Bytes) : Option Val :=
  haveI := Classical.propDecidable
  if h : ∃ y, Desc k y ∧ content y = b then compAt β j k (Classical.choose h) else none

/-- In a variant `Buffer`, node `j` of branch `k` reads in that branch. -/
theorem compV_find (j : Nat) : ∀ (ks : List Sh) (k : Sh) (b : Bytes),
    (idsAll ks).Nodup → k ∈ ks → j ∈ k.ids → compV β j ks b = varStep β j k b
  | [], _, _, _, h, _ => by simp at h
  | k0 :: ks, k, b, hn, hk, hj => by
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [compV, compV_out β j ks b (disjoint_of_nodup hn hj)]
      unfold varStep; simp only [Option.or_none]
    · have hjk : j ∈ idsAll ks := mem_idsAll.mpr ⟨k, hk, hj⟩
      have hj0 : j ∉ k0.ids := fun h => disjoint_of_nodup hn h hjk
      simp only [idsAll] at hn
      rw [compV, compV_find j ks k b (List.nodup_append.mp hn).2.1 hk hj]
      split
      · rw [compAt_out β j k0 _ hj0]; rfl
      · rfl

theorem nodup_of_mem {k : Sh} : ∀ {ks : List Sh}, (idsAll ks).Nodup → k ∈ ks → k.ids.Nodup
  | k0 :: ks, hn, hk => by
    simp only [idsAll] at hn
    rw [List.nodup_append] at hn
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hn.1
    · exact nodup_of_mem hn.2.1 hk

theorem SubSh.not_root {t s : Sh} (h : SubSh t s) (hn : s.ids.Nodup) (hne : t ≠ s) :
    t.id ≠ s.id := by
  cases h with
  | refl => exact absurd rfl hne
  | buffer hk hs =>
    simp only [Sh.ids, List.nodup_cons, Sh.id] at hn ⊢
    exact fun he => hn.1 (he ▸ mem_idsAll.mpr ⟨_, hk, hs.id_mem⟩)
  | tuple hk hs =>
    simp only [Sh.ids, List.nodup_cons, Sh.id] at hn ⊢
    exact fun he => hn.1 (he ▸ mem_idsAll.mpr ⟨_, hk, hs.id_mem⟩)
  | array hs =>
    simp only [Sh.ids, List.nodup_cons, Sh.id] at hn ⊢
    exact fun he => hn.1 (he ▸ hs.id_mem)

/-- The value an Array node's element nodes read, from the Array's value. -/
noncomputable def elemStep (β : Nat → Nat) (a : Nat) (e : Sh) (j : Nat) (c : Val) : Option Val :=
  match c with
  | .array vs => vs[β a]?.bind (compAt β j e)
  | _ => none

/-- **Below an Array, the bound element.** The component of an element node
    is that node's component in element `β a` of the Array's value. -/
theorem compAt_factor (a : Nat) (e : Sh) (j : Nat) {s t : Sh} (h : SubSh t s) (ht : t = .array a e) :
    ∀ (x : Val), s.ids.Nodup → j ∈ e.ids →
      compAt β j s x = (compAt β a s x).bind (elemStep β a e j) := by
  induction h with
  | refl =>
    subst ht
    intro x hn hj
    simp only [Sh.ids, List.nodup_cons] at hn
    have hja : a ≠ j := fun h => hn.1 (h ▸ hj)
    rw [compAt_array, if_neg hja]
    have := compAt_self β (.array a e) x
    simp only [Sh.id] at this
    rw [this]
    cases x <;> simp [elemStep]
  | @buffer i lead ks k _ hk hs ih =>
    subst ht
    intro x hn hj
    have hjk : j ∈ k.ids := hs.ids_sub j ((SubSh.array (i := a) (.refl e)).ids_sub j (by simp [Sh.ids, hj]))
    have hak : a ∈ k.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hij : i ≠ j := fun h => hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, hjk⟩)
    have hia : i ≠ a := fun h => hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, hak⟩)
    have hnk : k.ids.Nodup := nodup_of_mem hn.2 hk
    by_cases h1 : ∃ k', ks = [k']
    · obtain ⟨k', rfl⟩ := h1
      simp only [List.mem_singleton] at hk; subst hk
      rw [compAt_buffer1, compAt_buffer1, if_neg hij, if_neg hia]
      unfold bufStep
      cases x with
      | call pre args => exact ih rfl _ hnk hj
      | _ => rfl
    · rw [compAt_bufferV β _ _ _ ks (fun k h' => h1 ⟨k, h'⟩), compAt_bufferV β _ _ _ ks (fun k h' => h1 ⟨k, h'⟩),
        if_neg hij, if_neg hia, compV_find β j ks k _ hn.2 hk hjk, compV_find β a ks k _ hn.2 hk hak]
      unfold varStep
      split
      · exact ih rfl _ hnk hj
      · rfl
  | @tuple i ks k _ hk hs ih =>
    subst ht
    intro x hn hj
    have hjk : j ∈ k.ids := hs.ids_sub j ((SubSh.array (i := a) (.refl e)).ids_sub j (by simp [Sh.ids, hj]))
    have hak : a ∈ k.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hij : i ≠ j := fun h => hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, hjk⟩)
    have hia : i ≠ a := fun h => hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, hak⟩)
    have hnk : k.ids.Nodup := nodup_of_mem hn.2 hk
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.mp hk
    rw [compAt_tuple, compAt_tuple, if_neg hij, if_neg hia]
    cases x with
    | tuple vs =>
      simp only
      rw [compL_pos β j ks vs n k hn.2 hn' hjk, compL_pos β a ks vs n k hn.2 hn' hak]
      cases vs[n]? with
      | none => rfl
      | some y => simp only [Option.bind_some]; exact ih rfl y hnk hj
    | _ => rfl
  | @array i e' _ hs ih =>
    subst ht
    intro x hn hj
    have hje : j ∈ e'.ids := hs.ids_sub j ((SubSh.array (i := a) (.refl e)).ids_sub j (by simp [Sh.ids, hj]))
    have hae : a ∈ e'.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hij : i ≠ j := fun h => hn.1 (h ▸ hje)
    have hia : i ≠ a := fun h => hn.1 (h ▸ hae)
    rw [compAt_array, compAt_array, if_neg hij, if_neg hia]
    cases x with
    | array vs =>
      simp only
      cases vs[β i]? with
      | none => rfl
      | some y => simp only [Option.bind_some]; exact ih rfl y hn.2 hj
    | _ => rfl

theorem descL_get : ∀ {ks : List Sh} {vs : List Val} {n : Nat} {k : Sh} {y : Val},
    DescL ks vs → ks[n]? = some k → vs[n]? = some y → Desc k y
  | k0 :: ks, y0 :: ys, 0, k, y, h, hk, hy => by
    rw [DescL] at h; simp at hk hy; subst hk; subst hy; exact h.1
  | k0 :: ks, y0 :: ys, n + 1, k, y, h, hk, hy => by
    rw [DescL] at h; simp at hk hy; exact descL_get h.2 hk hy
  | [], _, _, _, _, _, hk, _ => by simp at hk
  | _ :: _, [], _, _, _, _, _, hy => by simp at hy

theorem descAll_get : ∀ {e : Sh} {vs : List Val} {n : Nat} {y : Val},
    DescAll e vs → vs[n]? = some y → Desc e y
  | e, y0 :: ys, 0, y, h, hy => by rw [DescAll] at h; simp at hy; subst hy; exact h.1
  | e, y0 :: ys, n + 1, y, h, hy => by rw [DescAll] at h; simp at hy; exact descAll_get h.2 hy
  | _, [], _, _, _, hy => by simp at hy

theorem varStep_desc {P : Prop} {j : Nat} {k : Sh} {b : Bytes} {c : Val}
    (IH : ∀ y, Desc k y → compAt β j k y = some c → P) (h : varStep β j k b = some c) : P := by
  unfold varStep at h
  split at h
  · rename_i hy; exact IH _ (Classical.choose_spec hy).1 h
  · simp at h

/-- A component is described by its node. -/
theorem compAt_desc {t s : Sh} (h : SubSh t s) : ∀ (x c : Val), s.ids.Nodup → Desc s x →
    compAt β t.id s x = some c → Desc t c := by
  induction h with
  | refl s =>
    intro x c _ hd hc
    rw [compAt_self] at hc; simp at hc; subst hc; exact hd
  | @buffer i lead ks k t hk hs ih =>
    intro x c hn hd hc
    have htk : t.id ∈ k.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hit : i ≠ t.id := fun h => hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, htk⟩)
    have hnk : k.ids.Nodup := nodup_of_mem hn.2 hk
    by_cases h1 : ∃ k', ks = [k']
    · obtain ⟨k', rfl⟩ := h1
      simp only [List.mem_singleton] at hk; subst hk
      rw [compAt_buffer1, if_neg hit] at hc
      unfold bufStep at hc
      cases x with
      | call pre args =>
        refine ih _ c hnk ?_ hc
        cases k with
        | word j =>
          rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
          · simp [Desc] at hd
          · cases a <;> simp [Desc] at hd
            simp [paramsVal, Desc, hd.2]
          · simp [Desc] at hd
        | tuple j ks' => rw [Desc] at hd; simp only [paramsVal]; rw [Desc]; exact hd.2
        | _ => simp [Desc] at hd
      | _ => simp at hc
    · rw [compAt_bufferV β _ _ _ ks (fun k h' => h1 ⟨k, h'⟩), if_neg hit,
        compV_find β _ ks k _ hn.2 hk htk] at hc
      exact varStep_desc β (fun y hy hc' => ih y c hnk hy hc') hc
  | @tuple i ks k t hk hs ih =>
    intro x c hn hd hc
    have htk : t.id ∈ k.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hit : i ≠ t.id := fun h => hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, htk⟩)
    have hnk : k.ids.Nodup := nodup_of_mem hn.2 hk
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.mp hk
    rw [compAt_tuple, if_neg hit] at hc
    cases x with
    | tuple vs =>
      simp only at hc
      rw [compL_pos β _ ks vs n k hn.2 hn' htk] at hc
      rw [Desc] at hd
      cases hy : vs[n]? with
      | none => simp [hy] at hc
      | some y => simp only [hy, Option.bind_some] at hc; exact ih y c hnk (descL_get hd.2 hn' hy) hc
    | _ => simp at hc
  | @array i e t hs ih =>
    intro x c hn hd hc
    have hte : t.id ∈ e.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hit : i ≠ t.id := fun h => hn.1 (h ▸ hte)
    rw [compAt_array, if_neg hit] at hc
    cases x with
    | array vs =>
      simp only at hc
      rw [Desc] at hd
      cases hy : vs[β i]? with
      | none => simp [hy] at hc
      | some y => simp only [hy, Option.bind_some] at hc; exact ih y c hn.2 (descAll_get hd hy) hc
    | _ => simp at hc

end

end Evaluate
