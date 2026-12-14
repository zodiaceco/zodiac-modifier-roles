import Evaluate.Link

/-!
# Relating the contract's location table to the value

`Rel I L S`: under the iterated Arrays `I`, every in-scope captured node's slot in
the contract's table `L` is `SlotFor` its component in the specification's
state `S` (element bindings, `Slice` windows); nodes out of scope have no
window; iterated Arrays are in scope.

The operations `Engine` performs keep `Rel`, and reads agree under it:

* `rd_eq`, `ln_eq`: a `Calldata` / `Length` read of an in-scope node is the
  same in both tables;
* `narrow_rel`: `Slice` narrows both alike;
* `elem_rel`: `scanArrayElement` on an in-scope, not yet iterated Array
  records, for the element's nodes, the element the specification binds
  (`DecoderFaithfulness.scanElement_good`);
* `rel_congr`: changes outside the scope, to bindings of non-iterated
  Arrays, and restored windows do not matter.
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

section
variable (cap : Nat → Bool) (cd : Bytes) (R : Sh) (v : Val)

structure Rel (I : List Nat) (L : Loc) (S : SpecSt) : Prop where
  slots : ∀ t, SubSh t R → t.id ∈ scopeIds I R → cap t.id = true →
    SlotFor cd (L t.id) (compAt S.β t.id R v) (S.w t.id) t
  wins : ∀ j, j ∉ scopeIds I R → S.w j = none
  iter : ∀ b ∈ I, b ∈ scopeIds I R

end

/-! ## Scope lemmas -/

theorem scopeIds_mono {I I' : List Nat} (h : ∀ x ∈ I, x ∈ I') :
    ∀ (s : Sh), ∀ j ∈ scopeIds I s, j ∈ scopeIds I' s := by
  intro s
  induction s using Sh.rec (motive_2 := fun ks => ∀ j ∈ scopeAll I ks, j ∈ scopeAll I' ks) with
  | word => exact fun j hj => by simpa [scopeIds] using hj
  | buffer i lead ks ih =>
    intro j hj; simp only [scopeIds, List.mem_cons] at hj ⊢
    rcases hj with hj | hj
    · exact .inl hj
    · exact .inr (ih j hj)
  | tuple i ks ih =>
    intro j hj; simp only [scopeIds, List.mem_cons] at hj ⊢
    rcases hj with hj | hj
    · exact .inl hj
    · exact .inr (ih j hj)
  | array i e ih =>
    intro j hj; simp only [scopeIds, List.mem_cons] at hj ⊢
    rcases hj with hj | hj
    · exact .inl hj
    · split at hj
      · rename_i hi; rw [if_pos (h i hi)]; exact .inr (ih j hj)
      · simp at hj
  | nil => rename_i j hj; simp [scopeAll] at hj
  | cons k ks ihk ihks =>
    rename_i j hj; simp only [scopeAll, List.mem_append] at hj ⊢
    rcases hj with hj | hj
    · exact .inl (ihk j hj)
    · exact .inr (ihks j hj)

theorem scopeIds_congr {I I' : List Nat} (h : ∀ x, x ∈ I ↔ x ∈ I') (s : Sh) :
    scopeIds I s = scopeIds I' s := by
  induction s using Sh.rec (motive_2 := fun ks => scopeAll I ks = scopeAll I' ks) with
  | word => rfl
  | buffer i lead ks ih => simp only [scopeIds, ih]
  | tuple i ks ih => simp only [scopeIds, ih]
  | array i e ih => simp only [scopeIds, ih, h]
  | nil => rfl
  | cons k ks ihk ihks => simp only [scopeAll, ihk, ihks]

/-- Arrays not in the subtree do not matter for its scope. -/
theorem scopeIds_irrel {I : List Nat} : ∀ (s : Sh), (∀ b ∈ I, b ∉ s.ids) → scopeIds I s = scopeIds [] s := by
  intro s
  induction s using Sh.rec (motive_2 := fun ks => (∀ b ∈ I, b ∉ idsAll ks) → scopeAll I ks = scopeAll [] ks) with
  | word => intro _; rfl
  | buffer i lead ks ih =>
    intro h; simp only [scopeIds]
    rw [ih (fun b hb hm => h b hb (by simp [Sh.ids, hm]))]
  | tuple i ks ih =>
    intro h; simp only [scopeIds]
    rw [ih (fun b hb hm => h b hb (by simp [Sh.ids, hm]))]
  | array i e ih =>
    intro h; simp only [scopeIds, List.not_mem_nil, ite_false]
    rw [if_neg (fun hi => h i hi (by simp [Sh.ids]))]
  | nil => rfl
  | cons k ks ihk ihks =>
    rename_i h; simp only [scopeAll]
    rw [ihk (fun b hb hm => h b hb (by simp [idsAll, hm])),
      ihks (fun b hb hm => h b hb (by simp [idsAll, hm]))]

/-- In scope and inside a node: in scope within the node. -/
theorem scope_sub {I : List Nat} {t s : Sh} (h : SubSh t s) : s.ids.Nodup →
    ∀ j ∈ scopeIds I s, j ∈ t.ids → j ∈ scopeIds I t := by
  induction h with
  | refl => exact fun _ j hj _ => hj
  | @buffer i lead ks k t hk hs ih =>
    intro hn j hj hjt
    simp only [Sh.ids, List.nodup_cons] at hn
    have hjk : j ∈ k.ids := hs.ids_sub j hjt
    have hne : j ≠ i := fun h => hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, hjk⟩)
    simp only [scopeIds, List.mem_cons, hne, false_or] at hj
    obtain ⟨k', hk', hj'⟩ := mem_scopeAll.mp hj
    have hkk : k' = k := same_branch hn.2 hk' hk (scopeIds_sub_ids I k' _ hj') hjk
    subst hkk
    exact ih (nodup_of_mem hn.2 hk') j hj' hjt
  | @tuple i ks k t hk hs ih =>
    intro hn j hj hjt
    simp only [Sh.ids, List.nodup_cons] at hn
    have hjk : j ∈ k.ids := hs.ids_sub j hjt
    have hne : j ≠ i := fun h => hn.1 (h ▸ mem_idsAll.mpr ⟨k, hk, hjk⟩)
    simp only [scopeIds, List.mem_cons, hne, false_or] at hj
    obtain ⟨k', hk', hj'⟩ := mem_scopeAll.mp hj
    have hkk : k' = k := same_branch hn.2 hk' hk (scopeIds_sub_ids I k' _ hj') hjk
    subst hkk
    exact ih (nodup_of_mem hn.2 hk') j hj' hjt
  | @array i e t hs ih =>
    intro hn j hj hjt
    simp only [Sh.ids, List.nodup_cons] at hn
    have hje : j ∈ e.ids := hs.ids_sub j hjt
    have hne : j ≠ i := fun h => hn.1 (h ▸ hje)
    simp only [scopeIds, List.mem_cons, hne, false_or] at hj
    split at hj
    · exact ih hn.2 j hj hjt
    · simp at hj

/-- Two nodes with one index are one node. -/
theorem sub_unique {t1 t2 s : Sh} (h1 : SubSh t1 s) (h2 : SubSh t2 s) (hn : s.ids.Nodup)
    (he : t1.id = t2.id) : t1 = t2 := by
  induction h1 generalizing t2 with
  | refl s =>
    exact Classical.byContradiction fun hne => h2.not_root hn (Ne.symm hne) he.symm
  | @buffer i lead ks k t hk hs ih =>
    have hn' := hn
    simp only [Sh.ids, List.nodup_cons] at hn'
    cases h2 with
    | refl =>
      have : t.id = i := he
      exact absurd (this ▸ mem_idsAll.mpr ⟨k, hk, hs.id_mem⟩) hn'.1
    | buffer hk2 hs2 =>
      rename_i k2
      have hkk : k = k2 := same_branch hn'.2 hk hk2 hs.id_mem (he ▸ hs2.id_mem)
      subst hkk
      exact ih hs2 (nodup_of_mem hn'.2 hk) he
  | @tuple i ks k t hk hs ih =>
    have hn' := hn
    simp only [Sh.ids, List.nodup_cons] at hn'
    cases h2 with
    | refl =>
      have : t.id = i := he
      exact absurd (this ▸ mem_idsAll.mpr ⟨k, hk, hs.id_mem⟩) hn'.1
    | tuple hk2 hs2 =>
      rename_i k2
      have hkk : k = k2 := same_branch hn'.2 hk hk2 hs.id_mem (he ▸ hs2.id_mem)
      subst hkk
      exact ih hs2 (nodup_of_mem hn'.2 hk) he
  | @array i e t hs ih =>
    have hn' := hn
    simp only [Sh.ids, List.nodup_cons] at hn'
    cases h2 with
    | refl =>
      have : t.id = i := he
      exact absurd (this ▸ hs.id_mem) hn'.1
    | array hs2 => exact ih hs2 hn'.2 he

/-! ## Reads and writes under `Rel` -/

theorem readSlot_window {cd : Bytes} {off : Nat} {bs : Bytes} (h : At cd off bs) {a b n : Nat}
    (hab : a + b ≤ bs.length) :
    readSlot cd (.set off n a (a + b) true) = some ((bs.drop a).take b) := by
  simp only [readSlot, Option.some.injEq, Nat.add_sub_cancel_left]
  have h1 := h.1
  rw [← h1, List.drop_take, List.take_take, ← List.drop_drop]
  congr 1; omega

theorem readSlot_at {cd : Bytes} {off : Nat} {bs : Bytes} (h : At cd off bs) :
    readSlot cd (.plain off bs.length) = some bs := by
  simp [readSlot, h.1]

theorem lenOf_plain {c : Val} (h : ∀ vs, c ≠ .array vs) : lenOf c = (bytesOf c).length := by
  cases c with
  | array vs => exact absurd rfl (h vs)
  | _ => rfl

theorem array_count_le {i : Nat} {e : Sh} {vs : List Val} (hd : Desc (.array i e) (.array vs)) :
    vs.length ≤ (enc (.array vs)).length := by
  rw [Desc] at hd
  have := headLen_ge e vs hd
  rw [enc_array, List.length_append, show encTuple vs = (encParts vs (headLen vs)).1 ++
    (encParts vs (headLen vs)).2 from rfl, List.length_append, encParts_fst_length]
  omega

section
variable {cap : Nat → Bool} {cd : Bytes} {R : Sh} {v : Val} {I : List Nat} {L : Loc} {S : SpecSt}

/-- The node with index `j`, when `j` is in scope. -/
theorem node_of_scope {j : Nat} (h : j ∈ scopeIds I R) : ∃ t, SubSh t R ∧ t.id = j :=
  exists_sub R j (scopeIds_sub_ids I R j h)

/-- **Reads agree.** -/
theorem rd_eq (hr : Rel cap cd R v I L S) {j : Nat} (hj : j ∈ scopeIds I R) (hc : cap j = true) :
    readSlot cd (L j) = (compAt S.β j R v).map fun c => view c (S.w j) := by
  obtain ⟨t, ht, rfl⟩ := node_of_scope hj
  have hs := hr.slots t ht hj hc
  revert hs
  cases compAt S.β t.id R v with
  | none => intro hs; simp only [SlotFor] at hs; simp [hs, readSlot]
  | some c =>
    intro hs
    simp only [SlotFor] at hs
    obtain ⟨hd, hs⟩ := hs
    cases c with
    | array vs =>
      obtain ⟨off, hat, hsl, hab⟩ := hs
      cases t with
      | array i e =>
        have hle := array_count_le hd
        rw [hsl, Option.map_some]
        unfold arrSlot view
        cases hw : S.w (Sh.array i e).id with
        | none => simp only [bytesOf]; simp [readSlot, hat.1]
        | some ab =>
          obtain ⟨a, b⟩ := ab
          simp only [bytesOf]
          exact readSlot_window hat (by have := hab a b hw; omega)
      | _ => simp [Desc] at hd
    | _ =>
      obtain ⟨off, hat, hsl, hab⟩ := hs
      rw [hsl, Option.map_some]
      unfold plainSlot view
      cases hw : S.w t.id with
      | none => exact readSlot_at hat
      | some ab => obtain ⟨a, b⟩ := ab; exact readSlot_window hat (hab a b hw)

/-- **Lengths agree.** -/
theorem ln_eq (hr : Rel cap cd R v I L S) {j : Nat} (hj : j ∈ scopeIds I R) (hc : cap j = true) :
    (L j).length = (compAt S.β j R v).map fun c => ((S.w j).map Prod.snd).getD (lenOf c) := by
  obtain ⟨t, ht, rfl⟩ := node_of_scope hj
  have hs := hr.slots t ht hj hc
  revert hs
  cases compAt S.β t.id R v with
  | none => intro hs; simp only [SlotFor] at hs; simp [hs, Slot.length]
  | some c =>
    intro hs
    simp only [SlotFor] at hs
    obtain ⟨-, hs⟩ := hs
    cases c with
    | array vs =>
      obtain ⟨off, -, hsl, -⟩ := hs
      rw [hsl]; unfold arrSlot
      cases S.w t.id <;> simp [Slot.length, lenOf]
    | _ =>
      obtain ⟨off, -, hsl, -⟩ := hs
      rw [hsl, Option.map_some, lenOf_plain (by simp)]
      unfold plainSlot
      cases S.w t.id <;> simp [Slot.length]

/-- **`Slice` narrows both alike.** -/
theorem narrow_rel (hr : Rel cap cd R v I L S) {j : Nat} (hj : j ∈ scopeIds I R) (hc : cap j = true) {len st en : Nat}
    (hl : (compAt S.β j R v).map (fun c => ((S.w j).map Prod.snd).getD (lenOf c)) = some len)
    (hst : st ≤ en) (hen : en ≤ len) :
    Rel cap cd R v I (L.set j ((L j).narrow st en))
      { S with w := fun i => if i = j then some (winStart S.w j + st, en - st) else S.w i } := by
  refine ⟨fun t ht hsc hct => ?_, fun j' hj' => ?_, hr.iter⟩
  · simp only [Loc.set_apply]
    by_cases htj : t.id = j
    · subst htj
      simp only [ite_true]
      have hs := hr.slots t ht hsc hct
      revert hs hl
      cases compAt S.β t.id R v with
      | none => intro hl; simp at hl
      | some c =>
        intro hl hs
        simp only [Option.map_some, Option.some.injEq] at hl
        simp only [SlotFor] at hs ⊢
        obtain ⟨hd, hs⟩ := hs
        refine ⟨hd, ?_⟩
        unfold winStart
        cases c with
        | array vs =>
          obtain ⟨off, hat, hsl, hab⟩ := hs
          refine ⟨off, hat, ?_, ?_⟩
          · rw [hsl]; unfold arrSlot
            cases hw : S.w t.id with
            | none => simp [Slot.narrow]; omega
            | some ab => obtain ⟨a0, b0⟩ := ab; simp [Slot.narrow]; omega
          · intro a b hab'
            simp only [Option.some.injEq, Prod.mk.injEq] at hab'
            obtain ⟨rfl, rfl⟩ := hab'
            cases hw : S.w t.id with
            | none => simp [hw, lenOf] at hl ⊢; omega
            | some ab =>
              obtain ⟨a0, b0⟩ := ab
              have := hab a0 b0 hw
              simp [hw] at hl ⊢; omega
        | _ =>
          obtain ⟨off, hat, hsl, hab⟩ := hs
          refine ⟨off, hat, ?_, ?_⟩
          · rw [hsl]; unfold plainSlot
            cases hw : S.w t.id with
            | none => simp [Slot.narrow]; omega
            | some ab => obtain ⟨a0, b0⟩ := ab; simp [Slot.narrow]; omega
          · intro a b hab'
            simp only [Option.some.injEq, Prod.mk.injEq] at hab'
            obtain ⟨rfl, rfl⟩ := hab'
            cases hw : S.w t.id with
            | none => simp [hw, lenOf] at hl ⊢; omega
            | some ab =>
              obtain ⟨a0, b0⟩ := ab
              have := hab a0 b0 hw
              simp [hw] at hl ⊢; omega
    · simp only [htj, ite_false]
      exact hr.slots t ht hsc hct
  · have : j' ≠ j := fun h => hj' (h ▸ hj)
    simp only [this, ite_false]
    exact hr.wins j' hj'

/-- **Outside the scope nothing matters.** -/
theorem rel_congr (hn : R.ids.Nodup) (hr : Rel cap cd R v I L S) {L' : Loc} {S' : SpecSt}
    (hL : ∀ j ∈ scopeIds I R, L' j = L j) (hw : S'.w = S.w) (hb : ∀ b ∈ I, S'.β b = S.β b) :
    Rel cap cd R v I L' S' := by
  refine ⟨fun t ht hsc hct => ?_, fun j hj => by rw [hw]; exact hr.wins j hj, hr.iter⟩
  rw [hL _ hsc, hw, compAt_congr S'.β t.id S.β R v (fun a e hs he => hb a (scope_elem hn hs he hsc))]
  exact hr.slots t ht hsc hct

end

theorem wf_sub {t s : Sh} (h : SubSh t s) (hw : s.WF) : t.WF := by
  induction h with
  | refl => exact hw
  | @buffer i lead ks k t hk _ ih =>
    apply ih
    rcases ks with _ | ⟨k1, _ | ⟨k2, ks⟩⟩
    · simp at hk
    · simp at hk; subst hk; simp only [Sh.WF] at hw; exact hw.2
    · simp only [Sh.WF] at hw; exact wfAll_mem hw.2 hk
  | tuple hk _ ih => apply ih; simp only [Sh.WF] at hw; exact wfAll_mem hw.2 hk
  | array _ ih => apply ih; simp only [Sh.WF] at hw; exact hw

theorem nodup_sub {t s : Sh} (h : SubSh t s) (hn : s.ids.Nodup) : t.ids.Nodup := by
  induction h with
  | refl => exact hn
  | buffer hk _ ih => apply ih; simp only [Sh.ids, List.nodup_cons] at hn; exact nodup_of_mem hn.2 hk
  | tuple hk _ ih => apply ih; simp only [Sh.ids, List.nodup_cons] at hn; exact nodup_of_mem hn.2 hk
  | array _ ih => apply ih; simp only [Sh.ids, List.nodup_cons] at hn; exact hn.2

/-- Iterating one more Array changes the scope only inside its element. -/
theorem scope_cons {a j : Nat} {I : List Nat} : ∀ (s : Sh), j ∈ scopeIds (a :: I) s →
    (∀ e, SubSh (.array a e) s → j ∉ e.ids) → j ∈ scopeIds I s := by
  intro s
  induction s using Sh.rec (motive_2 := fun ks => j ∈ scopeAll (a :: I) ks →
      (∀ e, (∃ k ∈ ks, SubSh (.array a e) k) → j ∉ e.ids) → j ∈ scopeAll I ks) with
  | word => intro h _; simpa [scopeIds] using h
  | buffer i lead ks ih =>
    intro h hh; simp only [scopeIds, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact .inr (ih h (fun e ⟨k, hk, hs⟩ => hh e (.buffer hk hs)))
  | tuple i ks ih =>
    intro h hh; simp only [scopeIds, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact .inr (ih h (fun e ⟨k, hk, hs⟩ => hh e (.tuple hk hs)))
  | array i e ih =>
    intro h hh; simp only [scopeIds, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl h
    · split at h
      · rename_i hi
        by_cases hia : i = a
        · subst hia; exact absurd (scopeIds_sub_ids _ e j h) (hh e (.refl _))
        · have hiI : i ∈ I := by simpa [hia] using hi
          rw [if_pos hiI]; exact .inr (ih h (fun e' hs => hh e' (.array hs)))
      · simp at h
  | nil => rename_i h _; simp [scopeAll] at h
  | cons k ks ihk ihks =>
    rename_i h hh
    simp only [scopeAll, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (ihk h (fun e hs => hh e ⟨k, by simp, hs⟩))
    · exact .inr (ihks h (fun e ⟨k', hk', hs⟩ => hh e ⟨k', by simp [hk'], hs⟩))

section
variable {cap : Nat → Bool} {cd : Bytes} (hcd : cd.length < 2 ^ 200) {R : Sh} (hwR : R.WF) (hn : R.ids.Nodup)
  {v : Val} {shp : Nat → Sh} (hshp : ∀ t, SubSh t R → shp t.id = t)
include hcd hwR hn hshp

/-- **`scanArrayElement` records the bound element.** On an in-scope Array
    `a` that is not iterated yet, scanning element `k` of its range relates
    the tables again, with `a` iterated and bound to element
    `start + k` of its value. -/
theorem elem_rel {I : List Nat} {L : Loc} {S : SpecSt} (hr : Rel cap cd R v I L S) {a k : Nat} {e : Sh}
    (ha : a ∈ scopeIds I R) (hca : cap a = true) (hsub : SubSh (.array a e) R) (hI : ∀ b ∈ I, b ∉ e.ids)
    (hwe : ∀ j ∈ e.ids, S.w j = none) {len : Nat}
    (hl : (compAt S.β a R v).map (fun c => ((S.w a).map Prod.snd).getD (lenOf c)) = some len)
    (hk : k < len) :
    Rel cap cd R v (a :: I) ((engine cap cd shp).elem L a k) ((spec R v).elem S a k) := by
  have hea : shp a = .array a e := hshp _ hsub
  have hnA : (Sh.array a e).ids.Nodup := nodup_sub hsub hn
  have hae : a ∉ e.ids := by simp only [Sh.ids, List.nodup_cons] at hnA; exact hnA.1
  have hnE : e.ids.Nodup := by simp only [Sh.ids, List.nodup_cons] at hnA; exact hnA.2
  have hwE : e.WF := by have := wf_sub hsub hwR; simpa [Sh.WF] using this
  -- the Array's slot and value
  have hs := hr.slots _ hsub ha hca
  simp only [Sh.id] at hs
  revert hs hl
  cases hc : compAt S.β a R v with
  | none => intro hl; simp at hl
  | some c =>
    intro hl hs
    simp only [Option.map_some, Option.some.injEq] at hl
    simp only [SlotFor] at hs
    obtain ⟨hd, hs⟩ := hs
    cases c with
    | array vs =>
      rw [Desc] at hd
      obtain ⟨off, hat, hsl, hab⟩ := hs
      have hcnt : winCount (S.w a) vs.length = len := by
        simp only [winCount, lenOf] at hl ⊢; exact hl
      have hst : winStart S.w a + k < vs.length := by
        unfold winStart
        cases hw : S.w a with
        | none => simp [hw, winCount] at hcnt ⊢; omega
        | some ab =>
          obtain ⟨x, y⟩ := ab
          have := hab x y hw
          simp [hw, winCount] at hcnt ⊢; omega
      have helem : (engine cap cd shp).elem L a k =
          scanElementC cap cd e off (enc (.array vs)).length (winStart S.w a) k L := by
        simp only [engine, elemOf, hea, hsl]
        unfold arrSlot winStart
        cases S.w a <;> simp [Slot.off, Slot.len, Slot.start]
      have hslotC : ∀ j, cap j = true → scanElementC cap cd e off (enc (.array vs)).length
          (winStart S.w a) k L j = scanElement cd e off (enc (.array vs)).length (winStart S.w a) k L j :=
        fun j hj => scanElementC_slot cd cap hcd e vs off (winStart S.w a) k L hwE hnE hd hat hst hj
      obtain ⟨hgood, hpos⟩ := scanElement_good cd hcd e vs off (winStart S.w a) k L hwE hnE hd hat hst
      generalize hL' : scanElement cd e off (enc (.array vs)).length (winStart S.w a) k L = L' at hgood
      rw [helem]
      generalize hβ' : (fun i => if i = a then winStart S.w a + k else S.β i) = β'
      have hS' : (spec R v).elem S a k = { S with β := β' } := by rw [← hβ']; rfl
      rw [hS']
      have hβa : β' a = winStart S.w a + k := by rw [← hβ']; simp
      have hβo : ∀ i, i ≠ a → β' i = S.β i := by intro i hi; rw [← hβ']; simp [hi]
      -- the enclosing Arrays of a node outside `a`'s element are not `a`
      have hcong : ∀ j, j ∉ e.ids → compAt β' j R v = compAt S.β j R v := by
        intro j hj
        refine compAt_congr β' j S.β R v (fun a' e' hs' he' => hβo a' fun h => ?_)
        subst h
        have := sub_unique hs' hsub hn rfl
        simp only [Sh.array.injEq, true_and] at this
        exact hj (this ▸ he')
      refine ⟨fun t ht hsc hct => ?_, fun j hj => ?_, fun b hb => ?_⟩
      · by_cases hte : t.id ∈ e.ids
        · have h1 := scope_sub hsub hn t.id hsc (by simp [Sh.ids, hte])
          have hta : t.id ≠ a := fun h => hae (h ▸ hte)
          simp only [scopeIds, List.mem_cons, hta, false_or, List.mem_cons_self, ite_true] at h1
          rw [scopeIds_irrel e (fun b hb => by
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hae
            · exact hI b hb)] at h1
          obtain ⟨t', ht', hid⟩ := exists_sub e t.id hte
          have htt : t' = t := sub_unique ((SubSh.array ht').trans hsub) ht hn hid
          subst htt
          have hx : vs[winStart S.w a + k]? = some vs[winStart S.w a + k] := by simp [hst]
          have hslot := slot_good β' cd hcd e _ _ L' hgood (descAll_get hd hx) hpos hwE hnE t' ht' h1
          rw [compAt_factor β' a e t'.id hsub rfl v hn hte, hcong a hae, hc]
          simp only [Option.bind_some, elemStep, hβa, hx]
          rw [hwe _ hte, hslotC _ hct, hL']
          exact hslot
        · have hscI : t.id ∈ scopeIds I R := scope_cons R hsc (fun e' hs' hm => hte (by
            have := sub_unique hs' hsub hn rfl
            simp only [Sh.array.injEq, true_and] at this
            exact this ▸ hm))
          rw [scanElementC_frame cd cap e _ _ _ _ L t.id hte, hcong t.id hte]
          exact hr.slots t ht hscI hct
      · exact hr.wins j (fun h => hj (scopeIds_mono (fun x hx => by simp [hx]) R j h))
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact scopeIds_mono (fun x hx => by simp [hx]) R b ha
        · exact scopeIds_mono (fun x hx => by simp [hx]) R b (hr.iter b hb)
    | _ => simp [Desc] at hd

end

end Evaluate
