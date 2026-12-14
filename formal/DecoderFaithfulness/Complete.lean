import DecoderFaithfulness.Sound

/-!
# Completeness and locations

Every standard encoding of a value the shape describes is accepted, and the
location table then holds, for each node, where the ABI spec puts the
component of the value that node stands for (`Good`). Variant branches that
fit are recorded as their value; the others are cleared.
-/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

/-! ## Distinct slot indices -/

theorem nodup_cons_ids {i : Nat} {l : List Nat} (h : (i :: l).Nodup) : i ∉ l ∧ l.Nodup :=
  List.nodup_cons.mp h

theorem nodup_append_ids {a b : List Nat} (h : (a ++ b).Nodup) :
    a.Nodup ∧ b.Nodup ∧ ∀ x ∈ a, x ∉ b := by
  rw [List.nodup_append] at h
  exact ⟨h.1, h.2.1, fun x hx hb => h.2.2 x hx x hb rfl⟩

/-- Static elements: heads of `inlineSize` each, no tails. -/
theorem headLen_static (e : Sh) (hd : e.dyn = false) :
    (vs : List Val) → DescAll e vs →
    headLen vs = vs.length * e.inlineSize ∧ Val.allStatic vs = true
  | [], _ => by simp [headLen, Val.allStatic]
  | v :: vs, h => by
    rw [DescAll] at h
    have hs : v.isStatic = true := by have := dyn_of_desc e v h.1; rw [hd] at this; simpa using this.symm
    have hsz : e.inlineSize = (enc v).length := by
      have := inlineSize_of_desc h.1; simp [hs] at this; exact this
    have ih := headLen_static e hd vs h.2
    refine ⟨?_, by simp [Val.allStatic, hs, ih.2]⟩
    simp only [headLen, hs, ite_true, ih.1, List.length_cons, Nat.succ_mul, hsz]; omega

theorem same_set {ids : List Nat} {i : Nat} (h : i ∉ ids) (L : Loc) (sl : Slot) :
    Same ids L (L.set i sl) := by
  intro j hj
  simp only [Loc.set_apply]
  split
  · next e => subst e; exact absurd hj h
  · rfl

/-- Every element takes at least one word in the head. -/
theorem headLen_ge (e : Sh) : (vs : List Val) → DescAll e vs → 32 * vs.length ≤ headLen vs
  | [], _ => by simp [headLen]
  | v :: vs, h => by
    rw [DescAll] at h
    have := enc_ge32 e v h.1
    have ih := headLen_ge e vs h.2
    simp only [headLen, List.length_cons]
    split <;> omega

mutual
  theorem walk_complete (cd : Bytes) (hcd : cd.length < 2 ^ 200) :
      (s : Sh) → (v : Val) → (off len : Nat) → (L : Loc) → s.WF → s.ids.Nodup →
      off + len ≤ cd.length → Desc s v → At cd off (enc v) → (enc v).length ≤ len →
      (walk cd s off len L).1 = (enc v).length ∧ Good (walk cd s off len L).2 s v off
    | .word i, .word w, off, len, L, _, _, _, hd, _, hl => by
      simp [Desc] at hd
      simp only [enc, hd] at hl ⊢
      have h1 : ¬len < 32 := by omega
      simp [walk, h1, Good]
    | .buffer i lead ks, v, off, len, L, hw, hn, hb, hd, hat, hl => by
      have henc := enc_buffer hd
      rw [henc] at hat hl ⊢
      rw [length_encBytes] at hl ⊢
      unfold encBytes at hat
      rw [At_append, At_append] at hat
      simp only [List.length_append, length_word] at hat
      obtain ⟨⟨hw0, hc0⟩, hz0⟩ := hat
      have hc := ceil32_ge (content v).length
      have hc2 := ceil32_lt (content v).length
      have hcl : (content v).length < 2 ^ 256 := by have := hc0.2; omega
      have hrd : rd cd off len = (content v).length := rd_of_At hw0 (by omega) hcl
      have hpad : ((content v).length + 31) &&& notU31 = ceil32 (content v).length :=
        roundUp_eq _ (by have := hc0.2; omega)
      have hz : rd cd (off + 32 + (content v).length) (ceil32 (content v).length - (content v).length) = 0 := by
        rw [rd_zero_iff _ _ _ (by omega) (by have := hz0.2; simp only [length_zeros] at this; omega)]
        have := hz0.1; simp only [length_zeros] at this
        rw [show off + 32 + (content v).length = off + (32 + (content v).length) by omega]; exact this
      obtain ⟨hok, hgood⟩ := buffer_complete cd hcd (.buffer i lead ks) v (off + 32)
        (content v).length L rfl hw hn (by have := hc0.2; omega) hd (by simpa using hc0) rfl
      have h1 : ¬len < 32 := by omega
      have h2 : ¬(content v).length > len - 32 := by omega
      have h3 : ¬(decide (ceil32 (content v).length > len - 32) ||
          rd cd (off + 32 + (content v).length) (ceil32 (content v).length - (content v).length)
            != 0) = true := by
        simp [hz]; omega
      simp only [walk, h1, ite_false, hrd, h2, hpad, h3, Bool.false_eq_true, hok, ite_true, Good]
      exact ⟨by first | trivial | rfl, hgood⟩
    | .tuple i ks, .tuple vs, off, len, L, hw, hn, hb, hd, hat, hl => by
      simp only [Sh.WF] at hw
      rw [Desc] at hd
      have hhl : headSize ks = headLen vs := headSize_eq ks vs hd.2
      have hencT : enc (.tuple vs) =
          (encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2 := by rw [enc_tuple]; rfl
      have hlenT : (enc (.tuple vs)).length = headLen vs + (encParts vs (headLen vs)).2.length := by
        rw [hencT, List.length_append, encParts_fst_length]
      rw [hencT] at hat
      rw [At_append, encParts_fst_length] at hat
      rw [hlenT] at hl
      obtain ⟨hni, hnd⟩ := nodup_cons_ids hn
      obtain ⟨hf1, hf2⟩ := fields_complete cd hcd ks vs off len 0 (headLen vs) L hw.2 hnd hb hd.2
        (by simpa using hat.1) hat.2 (by omega) (by omega)
      have h1 : ¬headSize ks > len := by omega
      simp only [walk, h1, ite_false]
      rw [hhl, show fields cd ks off len 0 (headLen vs) L =
        (some (headLen vs + (encParts vs (headLen vs)).2.length),
          (fields cd ks off len 0 (headLen vs) L).2) from Prod.ext hf1 rfl]
      refine ⟨hlenT.symm, ?_⟩
      simp only [Good, Loc.set_apply, ite_true]
      refine ⟨by rw [encTuple_length], ?_⟩
      exact goodFields_congr ks vs off 0 _ _ _ (same_set hni _ _) hf2
    | .array i e, .array vs, off, len, L, hw, hn, hb, hd, hat, hl => by
      simp only [Sh.WF] at hw
      rw [Desc] at hd
      obtain ⟨hni, hnd⟩ := nodup_cons_ids hn
      have hencA : enc (.array vs) = word vs.length ++
          ((encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2) := by rw [enc_array]; rfl
      have hlenA : (enc (.array vs)).length =
          32 + (headLen vs + (encParts vs (headLen vs)).2.length) := by
        rw [hencA]; simp only [List.length_append, length_word, encParts_fst_length]
      rw [hencA] at hat
      rw [At_append, At_append, encParts_fst_length] at hat
      simp only [length_word] at hat
      rw [hlenA] at hl
      obtain ⟨hw0, hh0, ht0⟩ := hat
      have hge := headLen_ge e vs hd
      have hcnt : vs.length < 2 ^ 256 := by have := ht0.2; omega
      have hrd : rd cd off len = vs.length := rd_of_At hw0 (by omega) hcnt
      have h1 : ¬len < 32 := by omega
      by_cases h3 : e.inlineSize = 0
      · have hed := inlineSize_zero hw h3
        have hc : headLen vs = vs.length * 32 := by rw [headLen_dyn e hed vs hd]; omega
        rw [hc] at hh0 ht0 hl hlenA
        have hnde : e.ids.Nodup := by simpa using hnd
        have h2 : ¬vs.length > (len - 32) / 32 := by
          have : vs.length * 32 ≤ len - 32 := by omega
          exact Nat.not_lt.mpr ((Nat.le_div_iff_mul_le (by decide)).mpr this)
        have hh0' : At cd (off + 32 + 0 * 32) (encParts vs (vs.length * 32)).1 := by
          rw [Nat.zero_mul, Nat.add_zero]; exact hh0
        have hb' : off + 32 + (len - 32) ≤ cd.length := by omega
        have hn' : 0 * 32 + vs.length * 32 ≤ len - 32 := by omega
        have htl' : vs.length * 32 + (encParts vs (vs.length * 32)).2.length ≤ len - 32 := by omega
        have hel : (elems cd e (off + 32) (len - 32) vs.length 0 (vs.length * 32) L).1 =
            some (vs.length * 32 + (encParts vs (vs.length * 32)).2.length) := by
          obtain ⟨N, hN⟩ : ∃ N, vs.length = N := ⟨_, rfl⟩
          have ht0' : At cd (off + 32 + vs.length * 32) (encParts vs (vs.length * 32)).2 := by
            have e1 : off + 32 + vs.length * 32 = off + (32 + vs.length * 32) := by omega
            first | exact ht0 | (rw [e1]; exact ht0)
          have := elems_complete cd hcd e (off + 32) (len - 32) N 0 (vs.length * 32) L vs
            hw hnde h3 hb' hN hd hh0' ht0' (by rw [← hN]; exact hn') htl'
          rw [← hN] at this; exact this
        simp only [walk, h1, ite_false, hrd, h3, Nat.lt_irrefl, h2, ite_true]
        rw [show elems cd e (off + 32) (len - 32) vs.length 0 (vs.length * 32) L =
          (some (vs.length * 32 + (encParts vs (vs.length * 32)).2.length),
            (elems cd e (off + 32) (len - 32) vs.length 0 (vs.length * 32) L).2) from Prod.ext hel rfl]
        refine ⟨hlenA.symm, ?_⟩
        simp only [Good, Loc.set_apply, ite_true]
        rw [hlenA]
      · have hed : e.dyn = false := by
          cases h : e.dyn
          · rfl
          · simp [Sh.inlineSize, h] at h3
        have hpos : e.inlineSize > 0 := by omega
        obtain ⟨hhs, hst⟩ := headLen_static e hed vs hd
        have hnil := encParts_snd_nil vs (headLen vs) hst
        rw [hnil, hhs] at hlenA
        rw [hnil, hhs] at hl
        simp only [List.length_nil, Nat.add_zero] at hlenA hl
        have h2 : ¬vs.length > (len - 32) / e.inlineSize := by
          have : vs.length * e.inlineSize ≤ len - 32 := by omega
          exact Nat.not_lt.mpr ((Nat.le_div_iff_mul_le hpos).mpr this)
        simp only [walk, h1, ite_false, hrd, h3, hpos, ite_true, h2]
        refine ⟨hlenA.symm, ?_⟩
        simp only [Good, Loc.set_apply, ite_true]
        rw [hlenA]
    | .word _, .tuple _, _, _, _, _, _, _, hd, _, _ | .word _, .array _, _, _, _, _, _, _, hd, _, _
    | .word _, .bytes _, _, _, _, _, _, _, hd, _, _ | .word _, .call _ _, _, _, _, _, _, _, hd, _, _
    | .tuple _ _, .word _, _, _, _, _, _, _, hd, _, _ | .tuple _ _, .array _, _, _, _, _, _, _, hd, _, _
    | .tuple _ _, .bytes _, _, _, _, _, _, _, hd, _, _
    | .tuple _ _, .call _ _, _, _, _, _, _, _, hd, _, _
    | .array _ _, .word _, _, _, _, _, _, _, hd, _, _ | .array _ _, .tuple _, _, _, _, _, _, _, hd, _, _
    | .array _ _, .bytes _, _, _, _, _, _, _, hd, _, _
    | .array _ _, .call _ _, _, _, _, _, _, _, hd, _, _ => by simp [Desc] at hd
  termination_by s => (sizeOf s, 5)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; simp only [Sh.buffer.sizeOf_spec, Sh.tuple.sizeOf_spec,
          Sh.array.sizeOf_spec, Sh.word.sizeOf_spec]; omega)
      | (apply Prod.Lex.right; omega)

  theorem fields_complete (cd : Bytes) (hcd : cd.length < 2 ^ 200) :
      (ks : List Sh) → (vs : List Val) → (off len head cursor : Nat) → (L : Loc) →
      WFAll ks → (idsAll ks).Nodup → off + len ≤ cd.length → DescL ks vs →
      At cd (off + head) (encParts vs cursor).1 → At cd (off + cursor) (encParts vs cursor).2 →
      head + headLen vs ≤ len → cursor + (encParts vs cursor).2.length ≤ len →
      (fields cd ks off len head cursor L).1 = some (cursor + (encParts vs cursor).2.length) ∧
      GoodFields (fields cd ks off len head cursor L).2 ks vs off head cursor
    | [], [], off, len, head, cursor, L, _, _, _, _, _, _, _, _ => by
      simp [fields, encParts, GoodFields]
    | k :: ks, v :: vs, off, len, head, cursor, L, hw, hn, hb, hd, hh, ht, hhl, htl => by
      simp only [WFAll] at hw
      rw [DescL] at hd
      simp only [idsAll] at hn
      obtain ⟨hnk, hns, hdis⟩ := nodup_append_ids hn
      have hsz := inlineSize_of_desc hd.1
      have hge := enc_ge32 k v hd.1
      cases hs : v.isStatic
      · -- dynamic field: an offset word in the head, the value in the tails
        simp only [hs, Bool.false_eq_true, ite_false] at hsz
        rw [encParts_cons_dyn hs] at hh ht htl ⊢
        rw [At_append] at hh ht
        simp only [length_word] at hh
        simp only [List.length_append] at htl ⊢
        simp only [headLen, hs, Bool.false_eq_true, ite_false] at hhl
        obtain ⟨ht1, ht2⟩ := tail_complete cd hcd k off len head cursor L v hw.1 hnk hb hd.1 hh.1
          (by omega) ht.1 (by omega)
        have hne : (tail cd k off len head cursor L).1 ≠ 0 := by omega
        simp only [fields, hsz, Nat.lt_irrefl, ite_false, hne]
        rw [show tail cd k off len head cursor L =
          (cursor + (enc v).length, (tail cd k off len head cursor L).2) from Prod.ext ht1 rfl]
        obtain ⟨hf1, hf2⟩ := fields_complete cd hcd ks vs off len (head + 32)
          (cursor + (enc v).length) (tail cd k off len head cursor L).2 hw.2 hns hb hd.2
          (by rw [← Nat.add_assoc]; exact hh.2) (by rw [← Nat.add_assoc]; exact ht.2)
          (by omega) (by omega)
        refine ⟨by rw [hf1]; congr 1; omega, ?_⟩
        simp only [GoodFields, hs, Bool.false_eq_true, ite_false]
        exact ⟨good_congr k v _ _ _ (Same.of_out (fields_frame cd ks _ _ _ _ _) hdis) ht2, hf2⟩
      · -- static field: the whole value in the head
        simp only [hs, ite_true] at hsz
        rw [encParts_cons_static hs] at hh ht htl ⊢
        rw [At_append] at hh
        simp only [headLen, hs, ite_true] at hhl
        have hpos : k.inlineSize > 0 := by omega
        obtain ⟨hw1, hw2⟩ := walk_complete cd hcd k v (off + head) k.inlineSize L hw.1 hnk
          (by omega) hd.1 hh.1 (by omega)
        have hne : (walk cd k (off + head) k.inlineSize L).1 ≠ 0 := by omega
        simp only [fields, hpos, ite_true, hne, ite_false]
        obtain ⟨hf1, hf2⟩ := fields_complete cd hcd ks vs off len (head + k.inlineSize) cursor
          (walk cd k (off + head) k.inlineSize L).2 hw.2 hns hb hd.2
          (by rw [hsz, ← Nat.add_assoc]; exact hh.2) ht (by omega) htl
        refine ⟨hf1, ?_⟩
        simp only [GoodFields, hs, ite_true]
        rw [← hsz]
        exact ⟨good_congr k v _ _ _ (Same.of_out (fields_frame cd ks _ _ _ _ _) hdis) hw2, hf2⟩
    | [], _ :: _, _, _, _, _, _, _, _, _, hd, _, _, _, _
    | _ :: _, [], _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [DescL] at hd
  termination_by ks => (sizeOf ks, 3)

  theorem elems_complete (cd : Bytes) (hcd : cd.length < 2 ^ 200) (e : Sh) :
      (off len n i c : Nat) → (L : Loc) → (vs : List Val) → e.WF → e.ids.Nodup →
      e.inlineSize = 0 → off + len ≤ cd.length → vs.length = n → DescAll e vs →
      At cd (off + i * 32) (encParts vs c).1 → At cd (off + c) (encParts vs c).2 →
      i * 32 + n * 32 ≤ len → c + (encParts vs c).2.length ≤ len →
      (elems cd e off len n i c L).1 = some (c + (encParts vs c).2.length)
    | off, len, 0, i, c, L, [], _, _, _, _, _, _, _, _, _, _ => by simp [elems, encParts]
    | off, len, n + 1, i, c, L, v :: vs, hw, hnd, hz, hb, hl, hd, hh, ht, hn, htl => by
      rw [DescAll] at hd
      have hed := inlineSize_zero hw hz
      have hvd := desc_dyn hed hd.1
      have hge := enc_ge32 e v hd.1
      rw [encParts_cons_dyn hvd] at hh ht htl ⊢
      rw [At_append] at hh ht
      simp only [length_word] at hh
      simp only [List.length_append] at htl ⊢
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [Nat.add_mul] at hn
      obtain ⟨ht1, -⟩ := tail_complete cd hcd e off len (i * 32) c L v hw hnd hb hd.1 hh.1
        (by omega) ht.1 (by omega)
      have hne : (tail cd e off len (i * 32) c L).1 ≠ 0 := by omega
      simp only [elems, hne, ite_false]
      rw [ht1]
      rw [elems_complete cd hcd e off len n (i + 1) (c + (enc v).length) _ vs hw hnd hz hb hl hd.2
        (by rw [Nat.succ_mul, ← Nat.add_assoc]; exact hh.2) (by rw [← Nat.add_assoc]; exact ht.2)
        (by rw [Nat.succ_mul]; omega) (by omega)]
      congr 1; omega
    | _, _, 0, _, _, _, _ :: _, _, _, _, _, hl, _, _, _, _, _ => by simp at hl
    | _, _, _ + 1, _, _, _, [], _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  termination_by _ _ n => (sizeOf e, n + 7)

  theorem tail_complete (cd : Bytes) (hcd : cd.length < 2 ^ 200) (s : Sh)
      (off len head cursor : Nat) (L : Loc) (v : Val) (hw : s.WF) (hn : s.ids.Nodup)
      (hb : off + len ≤ cd.length) (hd : Desc s v) (hh : At cd (off + head) (word cursor))
      (hhl : head + 32 ≤ len) (hat : At cd (off + cursor) (enc v))
      (hl : cursor + (enc v).length ≤ len) :
      (tail cd s off len head cursor L).1 = cursor + (enc v).length ∧
      Good (tail cd s off len head cursor L).2 s v (off + cursor) := by
    have hcur : cursor < 2 ^ 256 := by have := hat.2; omega
    have hrd : rd cd (off + head) (len - head) = cursor := rd_of_At hh (by omega) hcur
    obtain ⟨hw1, hw2⟩ := walk_complete cd hcd s v (off + cursor) (len - cursor) L hw hn
      (by omega) hd hat (by omega)
    have hge := enc_ge32 s v hd
    have hne : (walk cd s (off + cursor) (len - cursor) L).1 ≠ 0 := by omega
    simp only [tail, hrd, bne_self_eq_false, Bool.false_eq_true, ite_false, hne]
    exact ⟨by rw [hw1], hw2⟩
  termination_by (sizeOf s, 6)

  theorem buffer_complete (cd : Bytes) (hcd : cd.length < 2 ^ 200) :
      (s : Sh) → (v : Val) → (off len : Nat) → (L : Loc) → s.isBuffer = true → s.WF →
      s.ids.Nodup → off + len ≤ cd.length → Desc s v → At cd off (content v) →
      (content v).length = len →
      (buffer cd s off len L).1 = true ∧ GoodB (buffer cd s off len L).2 s v off
    | .buffer i lead [k], v, off, len, L, _, hw, hn, hb, hd, hat, hl => by
      simp only [Sh.WF] at hw
      obtain ⟨hni, hnd⟩ := nodup_cons_ids hn
      have hnk : k.ids.Nodup := by simpa [idsAll] using hnd
      have hnik : i ∉ k.ids := by simpa [idsAll] using hni
      cases v with
      | call pre args =>
        cases k with
        | word j =>
          rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
          · simp [Desc] at hd
          · cases a with
            | word w =>
              simp [Desc] at hd
              simp only [content, encTuple_word] at hat hl
              rw [At_append] at hat
              simp only [List.length_append] at hl
              have h1 : ¬lead ≥ len := by omega
              obtain ⟨hw1, hw2⟩ := walk_complete cd hcd (.word j) (.word w) (off + lead)
                (len - lead) L (by simp [Sh.WF]) hnk (by omega) (by simp [Desc]; omega)
                (by simpa [enc, hd.1] using hat.2) (by simp [enc]; omega)
              have h2 : ¬((walk cd (.word j) (off + lead) (len - lead) L).1 != len - lead) = true := by
                rw [hw1]; simp [enc]; omega
              simp only [buffer, h1, ite_false, h2, Bool.false_eq_true]
              simp only [GoodB, Loc.set_apply, ite_true, content, encTuple_word, List.length_append]
              refine ⟨trivial, by rw [hl], ?_⟩
              have := good_congr (.word j) (.word w) (off + lead) _
                ((walk cd (.word j) (off + lead) (len - lead) L).2.set i (.plain off len))
                (same_set hnik _ _) hw2
              simpa [paramsVal] using this
            | _ => simp [Desc] at hd
          · simp [Desc] at hd
        | tuple j ks =>
          rw [Desc] at hd
          simp only [content] at hat hl
          rw [At_append] at hat
          simp only [List.length_append] at hl
          have hge := encTuple_ge32 hd.2.1 hd.2.2
          have h1 : ¬lead ≥ len := by omega
          obtain ⟨hw1, hw2⟩ := walk_complete cd hcd (.tuple j ks) (.tuple args) (off + lead)
            (len - lead) L hw.2 hnk (by omega) (by rw [Desc]; exact hd.2)
            (by rw [enc_tuple, ← hd.1]; exact hat.2) (by rw [enc_tuple]; omega)
          have h2 : ¬((walk cd (.tuple j ks) (off + lead) (len - lead) L).1 != len - lead) = true := by
            rw [hw1, enc_tuple]; simp; omega
          simp only [buffer, h1, ite_false, h2, Bool.false_eq_true]
          simp only [GoodB, Loc.set_apply, ite_true, content, List.length_append]
          refine ⟨trivial, by rw [hl], ?_⟩
          have := good_congr (.tuple j ks) (.tuple args) (off + lead) _
            ((walk cd (.tuple j ks) (off + lead) (len - lead) L).2.set i (.plain off len))
            (same_set hnik _ _) hw2
          simpa [paramsVal] using this
        | _ => simp [Sh.isParams] at hw
      | _ => cases k <;> simp [Desc] at hd
    | .buffer i lead [], v, off, len, L, _, _, hn, hb, hd, hat, hl => by
      cases v with
      | bytes b =>
        simp only [content] at hat hl
        simp only [buffer, GoodB, Loc.set_apply, ite_true, content, hl]
        exact ⟨trivial, trivial, by simp [GoodVariants]⟩
      | _ => simp [Desc] at hd
    | .buffer i lead (k1 :: k2 :: ks), v, off, len, L, _, hw, hn, hb, hd, hat, hl => by
      cases v with
      | bytes b =>
        simp only [Sh.WF] at hw
        simp only [content] at hat hl
        have hb' : (cd.drop off).take len = b := by rw [← hl]; exact hat.1
        obtain ⟨hni, hnd⟩ := nodup_cons_ids hn
        have hv := variants_complete cd hcd (k1 :: k2 :: ks) off len L hw.1 hw.2 hnd hb
        rw [hb'] at hv
        simp only [buffer, GoodB, Loc.set_apply, ite_true, content, hl]
        refine ⟨trivial, trivial, ?_⟩
        exact goodVariants_congr _ b off _ _ (same_set hni _ _) hv
      | _ => simp [Desc] at hd
    | .word _, _, _, _, _, hbuf, _, _, _, _, _, _ | .tuple _ _, _, _, _, _, hbuf, _, _, _, _, _, _
    | .array _ _, _, _, _, _, hbuf, _, _, _, _, _, _ => by simp [Sh.isBuffer] at hbuf
  termination_by s => (sizeOf s, 4)

  theorem variants_complete (cd : Bytes) (hcd : cd.length < 2 ^ 200) :
      (ks : List Sh) → (off len : Nat) → (L : Loc) → (∀ k ∈ ks, k.isBuffer) → WFAll ks →
      (idsAll ks).Nodup → off + len ≤ cd.length →
      GoodVariants (variants cd ks off len L) ks ((cd.drop off).take len) off
    | [], _, _, _, _, _, _, _ => by simp [variants, GoodVariants]
    | k :: ks, off, len, L, hbuf, hw, hn, hb => by
      simp only [WFAll] at hw
      simp only [idsAll] at hn
      obtain ⟨hnk, hns, hdis⟩ := nodup_append_ids hn
      simp only [variants, GoodVariants]
      have hrest := variants_complete cd hcd ks off len
        (if (buffer cd k off len L).1 then (buffer cd k off len L).2
         else clear k (buffer cd k off len L).2)
        (fun x hx => hbuf x (List.mem_cons_of_mem _ hx)) hw.2 hns hb
      refine ⟨?_, hrest⟩
      by_cases hok : (buffer cd k off len L).1 = true
      · simp only [hok, ite_true] at hrest ⊢
        have hsame := Same.of_out (variants_frame cd ks off len (buffer cd k off len L).2) hdis
        obtain ⟨v, hd, hat, hl⟩ := buffer_sound cd hcd k off len L hw.1 hb hok
        obtain ⟨-, hg⟩ := buffer_complete cd hcd k v off len L (hbuf k (by simp)) hw.1 hnk hb hd hat hl
        refine Or.inl ⟨v, hd, ?_, goodB_congr k v off _ _ hsame hg⟩
        rw [← hl]; exact hat.1.symm
      · simp only [hok, Bool.false_eq_true, ite_false] at hrest ⊢
        have hsame := Same.of_out
          (variants_frame cd ks off len (clear k (buffer cd k off len L).2)) hdis
        refine Or.inr ⟨?_, cleared_congr hsame (clear_cleared k _)⟩
        intro v hd hc
        have hl : (content v).length = len := by rw [hc]; simp; omega
        have hat : At cd off (content v) := by rw [hc]; exact At_take cd off len hb
        exact hok (buffer_complete cd hcd k v off len L (hbuf k (by simp)) hw.1 hnk hb hd hat hl).1
  termination_by ks => (sizeOf ks, 3)
end

end DecoderFaithfulness.Scan
