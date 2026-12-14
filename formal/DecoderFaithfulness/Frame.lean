import DecoderFaithfulness.Lemmas

/-! # Frame: the scanner only writes the slots of the subtree it scans -/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

@[simp] theorem Loc.set_apply (L : Loc) (i j : Nat) (s : Slot) :
    L.set i s j = if j = i then s else L j := rfl

mutual
  theorem clear_apply : (s : Sh) → (L : Loc) → (j : Nat) →
      clear s L j = if j ∈ s.ids then .unset else L j
    | .word i, L, j => by simp [clear, Sh.ids]
    | .buffer i _ ks, L, j => by
      simp only [clear, Sh.ids, clearAll_apply ks, Loc.set_apply, List.mem_cons]
      by_cases h1 : j ∈ idsAll ks <;> by_cases h2 : j = i <;> simp [h1, h2]
    | .tuple i ks, L, j => by
      simp only [clear, Sh.ids, clearAll_apply ks, Loc.set_apply, List.mem_cons]
      by_cases h1 : j ∈ idsAll ks <;> by_cases h2 : j = i <;> simp [h1, h2]
    | .array i e, L, j => by
      simp only [clear, Sh.ids, clear_apply e, Loc.set_apply, List.mem_cons]
      by_cases h1 : j ∈ e.ids <;> by_cases h2 : j = i <;> simp [h1, h2]
  theorem clearAll_apply : (ks : List Sh) → (L : Loc) → (j : Nat) →
      clearAll ks L j = if j ∈ idsAll ks then .unset else L j
    | [], L, j => by simp [clearAll, idsAll]
    | k :: ks, L, j => by
      simp only [clearAll, idsAll, clearAll_apply ks, clear_apply k, List.mem_append]
      by_cases h1 : j ∈ k.ids <;> by_cases h2 : j ∈ idsAll ks <;> simp [h1, h2]
end

theorem clear_cleared (s : Sh) (L : Loc) : Cleared (clear s L) s := by
  intro i hi; rw [clear_apply]; simp [hi]

theorem clear_frame {s : Sh} {L : Loc} {j : Nat} (h : j ∉ s.ids) : clear s L j = L j := by
  rw [clear_apply]; simp [h]

/-- `j` is outside the subtree. -/
abbrev Out (ids : List Nat) (L L' : Loc) : Prop := ∀ j, j ∉ ids → L' j = L j

theorem Out.refl (ids : List Nat) (L : Loc) : Out ids L L := fun _ _ => rfl

theorem Out.trans {ids : List Nat} {L1 L2 L3 : Loc} (h1 : Out ids L1 L2) (h2 : Out ids L2 L3) :
    Out ids L1 L3 := fun j hj => (h2 j hj).trans (h1 j hj)

theorem Out.mono {a b : List Nat} {L L' : Loc} (h : Out a L L') (hab : ∀ x ∈ a, x ∈ b) :
    Out b L L' := fun j hj => h j (fun ha => hj (hab j ha))

theorem Out.set {ids : List Nat} {L : Loc} {i : Nat} (s : Slot) (h : i ∈ ids) :
    Out ids L (L.set i s) := by
  intro j hj; simp only [Loc.set_apply]; split
  · subst_vars; exact absurd h hj
  · rfl

mutual
  theorem walk_frame (cd : Bytes) : (s : Sh) → (off len : Nat) → (L : Loc) →
      Out s.ids L (walk cd s off len L).2
    | .word i, off, len, L => by
      simp only [walk]; split
      · exact Out.refl _ _
      · exact Out.set _ (by simp [Sh.ids])
    | .buffer i lead ks, off, len, L => by
      simp only [walk]
      split
      · exact Out.refl _ _
      split
      · exact Out.refl _ _
      split
      · exact Out.refl _ _
      exact buffer_frame cd (.buffer i lead ks) _ _ L
    | .tuple i ks, off, len, L => by
      simp only [walk]
      split
      · exact Out.refl _ _
      have hf := fields_frame cd ks off len 0 (headSize ks) L
      split
      · next h => rw [h] at hf; exact hf.mono (by intro x hx; simp_all [Sh.ids, idsAll])
      · next h =>
        rw [h] at hf
        exact (hf.mono (by intro x hx; simp_all [Sh.ids, idsAll])).trans (Out.set _ (by simp [Sh.ids]))
    | .array i e, off, len, L => by
      simp only [walk]
      by_cases h1 : len < 32
      · rw [if_pos h1]; exact Out.refl _ _
      rw [if_neg h1]
      by_cases h2 : rd cd off len > (len - 32) / (if e.inlineSize > 0 then e.inlineSize else 32)
      · rw [if_pos h2]; exact Out.refl _ _
      rw [if_neg h2]
      have he : Out (Sh.ids (.array i e)) L
          (if e.inlineSize = 0 then
            elems cd e (off + 32) (len - 32) (rd cd off len) 0
              (rd cd off len * (if e.inlineSize > 0 then e.inlineSize else 32)) L
          else (some (rd cd off len * (if e.inlineSize > 0 then e.inlineSize else 32)), L)).2 := by
        by_cases h3 : e.inlineSize = 0
        · rw [if_pos h3]
          exact (elems_frame cd e _ _ _ _ _ L).mono (by intro x hx; simp_all [Sh.ids, idsAll])
        · rw [if_neg h3]; exact Out.refl _ _
      revert he
      generalize (if e.inlineSize = 0 then
            elems cd e (off + 32) (len - 32) (rd cd off len) 0
              (rd cd off len * (if e.inlineSize > 0 then e.inlineSize else 32)) L
          else (some (rd cd off len * (if e.inlineSize > 0 then e.inlineSize else 32)), L)) = r
      intro he
      rcases r with ⟨_ | en, L1⟩
      · exact he
      · exact he.trans (Out.set _ (by simp [Sh.ids]))
  termination_by s => (sizeOf s, 5)

  theorem fields_frame (cd : Bytes) : (ks : List Sh) → (off len head cursor : Nat) →
      (L : Loc) → Out (idsAll ks) L (fields cd ks off len head cursor L).2
    | [], _, _, _, _, L => by simp only [fields]; exact Out.refl _ _
    | k :: ks, off, len, head, cursor, L => by
      simp only [fields]
      split
      · have hw := (walk_frame cd k (off + head) k.inlineSize L).mono
          (b := idsAll (k :: ks)) (by simp [idsAll]; intro x hx; exact Or.inl hx)
        split
        · exact hw
        · exact hw.trans ((fields_frame cd ks _ _ _ _ _).mono (by simp [idsAll]; intro x hx; exact Or.inr hx))
      · have ht := (tail_frame cd k off len head cursor L).mono
          (b := idsAll (k :: ks)) (by simp [idsAll]; intro x hx; exact Or.inl hx)
        split
        · exact ht
        · exact ht.trans ((fields_frame cd ks _ _ _ _ _).mono (by simp [idsAll]; intro x hx; exact Or.inr hx))
  termination_by ks => (sizeOf ks, 3)

  theorem elems_frame (cd : Bytes) (e : Sh) : (off len n i c : Nat) → (L : Loc) →
      Out e.ids L (elems cd e off len n i c L).2
    | _, _, 0, _, _, L => by simp only [elems]; exact Out.refl _ _
    | off, len, n + 1, i, c, L => by
      simp only [elems]
      have ht := tail_frame cd e off len (i * 32) c L
      split
      · exact ht
      · exact ht.trans (elems_frame cd e off len n (i + 1) _ _)
  termination_by _ _ n => (sizeOf e, n + 7)

  theorem tail_frame (cd : Bytes) (s : Sh) (off len head cursor : Nat) (L : Loc) :
      Out s.ids L (tail cd s off len head cursor L).2 := by
    simp only [tail]
    split
    · exact Out.refl _ _
    · exact walk_frame cd s _ _ L
  termination_by (sizeOf s, 6)

  theorem buffer_frame (cd : Bytes) : (s : Sh) → (off len : Nat) → (L : Loc) →
      Out s.ids L (buffer cd s off len L).2
    | .buffer i lead [k], off, len, L => by
      simp only [buffer]
      have hw := (walk_frame cd k (off + lead) (len - lead) L).mono
        (b := Sh.ids (.buffer i lead [k])) (by intro x hx; simp_all [Sh.ids, idsAll])
      split
      · exact Out.refl _ _
      split
      · exact hw
      · exact hw.trans (Out.set _ (by simp [Sh.ids]))
    | .buffer i lead [], off, len, L => by
      simp only [buffer]
      exact ((variants_frame cd [] off len L).mono (by intro x hx; simp_all [Sh.ids, idsAll])).trans
        (Out.set _ (by simp [Sh.ids]))
    | .buffer i lead (k1 :: k2 :: ks), off, len, L => by
      simp only [buffer]
      exact ((variants_frame cd (k1 :: k2 :: ks) off len L).mono (by intro x hx; simp_all [Sh.ids, idsAll])).trans
        (Out.set _ (by simp [Sh.ids]))
    | .word _, _, _, L | .tuple _ _, _, _, L | .array _ _, _, _, L => by
      simp only [buffer]; exact Out.refl _ _
  termination_by s => (sizeOf s, 4)

  theorem variants_frame (cd : Bytes) : (ks : List Sh) → (off len : Nat) → (L : Loc) →
      Out (idsAll ks) L (variants cd ks off len L)
    | [], _, _, L => by simp only [variants]; exact Out.refl _ _
    | k :: ks, off, len, L => by
      simp only [variants]
      have hb : Out (idsAll (k :: ks)) L
          (if (buffer cd k off len L).1 then (buffer cd k off len L).2
           else clear k (buffer cd k off len L).2) := by
        have h1 := buffer_frame cd k off len L
        split
        · exact h1.mono (by simp [idsAll]; intro x hx; exact Or.inl hx)
        · exact (h1.trans (fun j hj => clear_frame hj)).mono
            (by simp [idsAll]; intro x hx; exact Or.inl hx)
      exact hb.trans ((variants_frame cd ks off len _).mono
        (by simp [idsAll]; intro x hx; exact Or.inr hx))
  termination_by ks => (sizeOf ks, 3)
end

end DecoderFaithfulness.Scan

/-! ## Locations survive writes outside the subtree -/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

/-- `L'` agrees with `L` on `ids`. -/
abbrev Same (ids : List Nat) (L L' : Loc) : Prop := ∀ j ∈ ids, L' j = L j

theorem Same.mono {a b : List Nat} {L L' : Loc} (h : Same b L L') (hab : ∀ x ∈ a, x ∈ b) :
    Same a L L' := fun j hj => h j (hab j hj)

theorem Same.of_out {a b : List Nat} {L L' : Loc} (h : Out b L L')
    (hd : ∀ x ∈ a, x ∉ b) : Same a L L' := fun j hj => h j (hd j hj)

theorem cleared_congr {s : Sh} {L L' : Loc} (h : Same s.ids L L') (hc : Cleared L s) :
    Cleared L' s := fun i hi => (h i hi).trans (hc i hi)

mutual
  theorem good_congr : (s : Sh) → (v : Val) → (off : Nat) → (L L' : Loc) →
      Same s.ids L L' → Good L s v off → Good L' s v off
    | .word i, _, off, L, L', h, hg => by
      simp only [Good] at hg ⊢; rw [h i (by simp [Sh.ids]), hg]
    | .tuple i ks, .tuple vs, off, L, L', h, hg => by
      simp only [Good] at hg ⊢
      exact ⟨by rw [h i (by simp [Sh.ids]), hg.1],
        goodFields_congr ks vs off 0 _ L L' (h.mono (by intro x hx; simp [Sh.ids, hx])) hg.2⟩
    | .array i _, .array vs, off, L, L', h, hg => by
      simp only [Good] at hg ⊢; rw [h i (by simp [Sh.ids]), hg]
    | .buffer i lead ks, v, off, L, L', h, hg => by
      simp only [Good] at hg ⊢
      exact goodB_congr _ v _ L L' h hg
    | .tuple _ _, .word _, _, _, _, _, hg | .tuple _ _, .array _, _, _, _, _, hg
    | .tuple _ _, .bytes _, _, _, _, _, hg | .tuple _ _, .call _ _, _, _, _, _, hg
    | .array _ _, .word _, _, _, _, _, hg | .array _ _, .tuple _, _, _, _, _, hg
    | .array _ _, .bytes _, _, _, _, _, hg | .array _ _, .call _ _, _, _, _, _, hg => by
      simp [Good] at hg
  termination_by s v => (sizeOf s, 2, sizeOf v)

  theorem goodB_congr : (s : Sh) → (v : Val) → (off : Nat) → (L L' : Loc) →
      Same s.ids L L' → GoodB L s v off → GoodB L' s v off
    | .buffer i lead [k], .call pre args, off, L, L', h, hg => by
      simp only [GoodB] at hg ⊢
      refine ⟨by rw [h i (by simp [Sh.ids]), hg.1], ?_⟩
      have hk : Same k.ids L L' := h.mono (by intro x hx; simp [Sh.ids, idsAll, hx])
      exact good_congr k _ _ L L' hk hg.2
    | .buffer _ _ [_], .word _, _, _, _, _, hg | .buffer _ _ [_], .tuple _, _, _, _, _, hg
    | .buffer _ _ [_], .array _, _, _, _, _, hg | .buffer _ _ [_], .bytes _, _, _, _, _, hg => by
      simp [GoodB] at hg
    | .buffer i lead [], v, off, L, L', h, hg => by
      simp only [GoodB] at hg ⊢
      exact ⟨by rw [h i (by simp [Sh.ids]), hg.1], by simp [GoodVariants]⟩
    | .buffer i lead (k1 :: k2 :: ks), v, off, L, L', h, hg => by
      simp only [GoodB] at hg ⊢
      exact ⟨by rw [h i (by simp [Sh.ids]), hg.1],
        goodVariants_congr _ _ _ L L' (h.mono (by intro x hx; simp_all [Sh.ids, idsAll])) hg.2⟩
    | .word _, _, _, _, _, _, hg | .tuple _ _, _, _, _, _, _, hg
    | .array _ _, _, _, _, _, _, hg => by simp [GoodB] at hg
  termination_by s v => (sizeOf s, 1, sizeOf v)

  theorem goodFields_congr : (ks : List Sh) → (vs : List Val) → (off head cursor : Nat) →
      (L L' : Loc) → Same (idsAll ks) L L' →
      GoodFields L ks vs off head cursor → GoodFields L' ks vs off head cursor
    | [], [], _, _, _, _, _, _, _ => by simp [GoodFields]
    | k :: ks, v :: vs, off, head, cursor, L, L', h, hg => by
      have hk : Same k.ids L L' := h.mono (by intro x hx; simp [idsAll, hx])
      have hr : Same (idsAll ks) L L' := h.mono (by intro x hx; simp [idsAll, hx])
      simp only [GoodFields] at hg ⊢
      split at hg
      · next hs => rw [if_pos hs]; exact ⟨good_congr k v _ L L' hk hg.1,
          goodFields_congr ks vs _ _ _ L L' hr hg.2⟩
      · next hs => rw [if_neg hs]; exact ⟨good_congr k v _ L L' hk hg.1,
          goodFields_congr ks vs _ _ _ L L' hr hg.2⟩
    | [], _ :: _, _, _, _, _, _, _, hg | _ :: _, [], _, _, _, _, _, _, hg => by
      simp [GoodFields] at hg
  termination_by ks vs => (sizeOf ks, 0, sizeOf vs)

  theorem goodVariants_congr : (ks : List Sh) → (b : Bytes) → (off : Nat) → (L L' : Loc) →
      Same (idsAll ks) L L' → GoodVariants L ks b off → GoodVariants L' ks b off
    | [], _, _, _, _, _, _ => by simp [GoodVariants]
    | k :: ks, b, off, L, L', h, hg => by
      have hk : Same k.ids L L' := h.mono (by intro x hx; simp [idsAll, hx])
      have hr : Same (idsAll ks) L L' := h.mono (by intro x hx; simp [idsAll, hx])
      simp only [GoodVariants] at hg ⊢
      refine ⟨?_, goodVariants_congr ks b off L L' hr hg.2⟩
      rcases hg.1 with ⟨v, hd, hc, hgb⟩ | ⟨hn, hcl⟩
      · exact Or.inl ⟨v, hd, hc, goodB_congr k v off L L' hk hgb⟩
      · exact Or.inr ⟨hn, cleared_congr hk hcl⟩
  termination_by ks => (sizeOf ks, 0, 0)
end

end DecoderFaithfulness.Scan
