import DecoderFaithfulness.Shapes

/-!
# Strictness: what the scanner accepts is a standard encoding

Whenever `walk` accepts `n` bytes at `off`, they are `enc v` for some value
`v` the shape describes. Since `enc` is the encoding of the ABI spec, any
other byte string (tails out of order, gaps between them, dirty padding,
lengths or counts that do not match, trailing bytes inside a nested
calldata buffer) is rejected.
-/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

theorem encTuple_word (w : Bytes) : encTuple [.word w] = w := by
  simp [encTuple, encParts, headLen, Val.isStatic, enc]

/-- All dynamic: each head is one offset word. -/
theorem headLen_dyn (e : Sh) (he : e.dyn = true) :
    (vs : List Val) → DescAll e vs → headLen vs = 32 * vs.length
  | [], _ => by simp [headLen]
  | v :: vs, h => by
    rw [DescAll] at h
    have hs : v.isStatic = false := by have := dyn_of_desc e v h.1; rw [he] at this; simpa using this.symm
    simp [headLen, hs, headLen_dyn e he vs h.2]; omega

theorem desc_dyn {e : Sh} {v : Val} (he : e.dyn = true) (h : Desc e v) : v.isStatic = false := by
  have := dyn_of_desc e v h; rw [he] at this; simpa using this.symm

mutual
  theorem walk_sound (cd : Bytes) (hcd : cd.length < 2 ^ 200) :
      (s : Sh) → (off len : Nat) → (L : Loc) → s.WF → off + len ≤ cd.length →
      (walk cd s off len L).1 ≠ 0 →
      ∃ v, Desc s v ∧ At cd off (enc v) ∧ (walk cd s off len L).1 = (enc v).length ∧
        (enc v).length ≤ len
    | .word i, off, len, L, _, hb, hn => by
      by_cases h1 : len < 32
      · simp [walk, h1] at hn
      refine ⟨.word ((cd.drop off).take 32), ?_, ?_, ?_, ?_⟩
      · simp [Desc]; omega
      · exact At_take cd off 32 (by omega)
      · simp [walk, h1, enc]; omega
      · simp [enc]; omega
    | .buffer i lead ks, off, len, L, hw, hb, hn => by
      simp only [walk] at hn ⊢
      by_cases h1 : len < 32
      · simp [h1] at hn
      simp only [h1, ite_false] at hn ⊢
      have hrd := At_rd cd off len (by omega) (by omega)
      have hlt := rd_lt cd off len
      generalize rd cd off len = length at hn hrd hlt ⊢
      by_cases h2 : length > len - 32
      · simp [h2] at hn
      simp only [h2, ite_false] at hn ⊢
      have hpad : (length + 31) &&& notU31 = ceil32 length := roundUp_eq length (by omega)
      rw [hpad] at hn ⊢
      by_cases h3 : (decide (ceil32 length > len - 32) ||
          rd cd (off + 32 + length) (ceil32 length - length) != 0) = true
      · simp [h3] at hn
      simp only [h3, Bool.false_eq_true, ite_false] at hn ⊢
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or,
        Decidable.not_not] at h3
      have hc := ceil32_ge length
      have hc2 := ceil32_lt length
      by_cases h4 : (buffer cd (.buffer i lead ks) (off + 32) length L).1 = true
      · obtain ⟨v, hd, hat, hl⟩ :=
          buffer_sound cd hcd (.buffer i lead ks) (off + 32) length L hw (by omega) h4
        have henc := enc_buffer hd
        refine ⟨v, hd, ?_, ?_, ?_⟩
        · rw [henc]; unfold encBytes
          rw [At_append, At_append, hl]
          refine ⟨⟨hrd, by simpa using hat⟩, ?_⟩
          have hz := (rd_zero_iff cd (off + 32 + length) (ceil32 length - length)
            (by omega) (by omega)).mp h3.2
          refine ⟨?_, by simp [hl]; omega⟩
          simp only [length_zeros]
          rw [show off + (word length ++ content v).length = off + 32 + length by
            simp only [List.length_append, length_word, hl]; omega]
          exact hz
        · simp [h4, henc, length_encBytes, hl]
        · rw [henc, length_encBytes, hl]; omega
      · simp [h4] at hn
    | .tuple i ks, off, len, L, hw, hb, hn => by
      simp only [Sh.WF] at hw
      simp only [walk] at hn ⊢
      by_cases h1 : headSize ks > len
      · simp [h1] at hn
      simp only [h1, ite_false] at hn ⊢
      have hfs := fields_sound cd hcd ks off len 0 (headSize ks) L hw.2 hb (by omega) (by omega)
      revert hn hfs
      generalize fields cd ks off len 0 (headSize ks) L = r
      rcases r with ⟨_ | c, L1⟩
      · intro hn; simp at hn
      · intro _ hfs
        obtain ⟨vs, hd, hh, ht, hc, hcl⟩ := hfs c rfl
        have hhl : headSize ks = headLen vs := headSize_eq ks vs hd
        have hencT : enc (.tuple vs) =
            (encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2 := by
          rw [enc_tuple]; rfl
        refine ⟨.tuple vs, by rw [Desc]; exact ⟨hw.1, hd⟩, ?_, ?_, ?_⟩
        · rw [hencT, At_append, encParts_fst_length, ← hhl]
          exact ⟨by simpa using hh, ht⟩
        · simp only; rw [hencT, List.length_append, encParts_fst_length, ← hhl, hc]
        · rw [hencT, List.length_append, encParts_fst_length, ← hhl]; omega
    | .array i e, off, len, L, hw, hb, hn => by
      simp only [Sh.WF] at hw
      simp only [walk] at hn ⊢
      by_cases h1 : len < 32
      · simp [h1] at hn
      simp only [h1, ite_false] at hn ⊢
      have hrd := At_rd cd off len (by omega) (by omega)
      have hlt := rd_lt cd off len
      generalize rd cd off len = count at hn hrd hlt ⊢
      by_cases h3 : e.inlineSize = 0
      · -- dynamic elements: one offset word each, tails in order
        have hed := inlineSize_zero hw h3
        simp only [h3, Nat.lt_irrefl, ite_false, ite_true] at hn ⊢
        by_cases h2 : count > (len - 32) / 32
        · simp [h2] at hn
        simp only [h2, ite_false] at hn ⊢
        have hcnt : count * 32 ≤ len - 32 := by
          have := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.le_of_not_lt h2); omega
        have hes := elems_sound cd hcd e (off + 32) (len - 32) count 0 (count * 32) L hw h3
          (by omega) (by omega) (by omega)
        revert hn hes
        generalize elems cd e (off + 32) (len - 32) count 0 (count * 32) L = r
        rcases r with ⟨_ | en, L1⟩
        · intro hn; simp at hn
        · intro _ hes
          obtain ⟨vs, hl, hd, hh, ht, hc, hcl⟩ := hes en rfl
          have hhl := headLen_dyn e hed vs hd
          have hencA : enc (.array vs) = word vs.length ++
              ((encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2) := by
            rw [enc_array]; rfl
          refine ⟨.array vs, by rw [Desc]; exact hd, ?_, ?_, ?_⟩
          · rw [hencA, At_append, At_append, encParts_fst_length, hhl, hl]
            simp only [length_word]
            exact ⟨hrd, by simpa [Nat.mul_comm] using hh, by
              rw [show 32 * count = count * 32 by omega]; exact ht⟩
          · have hlenA : (enc (.array vs)).length =
                32 + (count * 32 + (encParts vs (count * 32)).2.length) := by
              rw [hencA]; simp only [List.length_append, length_word, encParts_fst_length, hhl, hl]
              rw [show 32 * count = count * 32 by omega]
            simp only
            rw [hlenA, hc]
          · have hlenA : (enc (.array vs)).length =
                32 + (count * 32 + (encParts vs (count * 32)).2.length) := by
              rw [hencA]; simp only [List.length_append, length_word, encParts_fst_length, hhl, hl]
              rw [show 32 * count = count * 32 by omega]
            rw [hlenA, ← hc]; omega
      · -- static elements: any bytes are values
        have hed : e.dyn = false := by
          cases h : e.dyn
          · rfl
          · simp [Sh.inlineSize, h] at h3
        have hpos : e.inlineSize > 0 := by omega
        simp only [h3, hpos, ite_false, ite_true] at hn ⊢
        by_cases h2 : count > (len - 32) / e.inlineSize
        · simp [h2] at hn
        simp only [h2, ite_false] at hn ⊢
        have hcnt : count * e.inlineSize ≤ len - 32 :=
          (Nat.le_div_iff_mul_le hpos).mp (Nat.le_of_not_lt h2)
        obtain ⟨vs, hl, hd, hs, he⟩ := static_decode_many e hw hed count
          ((cd.drop (off + 32)).take (count * e.inlineSize)) (by simp; omega)
        have hencA : enc (.array vs) = word vs.length ++ (encParts vs (headLen vs)).1 := by
          rw [enc_array]
          show word vs.length ++ ((encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2) = _
          rw [encParts_snd_nil vs _ hs, List.append_nil]
        refine ⟨.array vs, by rw [Desc]; exact hd, ?_, ?_, ?_⟩
        · rw [hencA, At_append, he, hl]
          exact ⟨hrd, by simpa using At_take cd (off + 32) (count * e.inlineSize) (by omega)⟩
        · rw [hencA, he]; simp; omega
        · rw [hencA, he]; simp; omega
  termination_by s => (sizeOf s, 5)

  theorem fields_sound (cd : Bytes) (hcd : cd.length < 2 ^ 200) :
      (ks : List Sh) → (off len head cursor : Nat) → (L : Loc) → WFAll ks →
      off + len ≤ cd.length → head + headSize ks ≤ len → cursor ≤ len →
      ∀ c, (fields cd ks off len head cursor L).1 = some c →
      ∃ vs, DescL ks vs ∧ At cd (off + head) (encParts vs cursor).1 ∧
        At cd (off + cursor) (encParts vs cursor).2 ∧
        c = cursor + (encParts vs cursor).2.length ∧ c ≤ len
    | [], off, len, head, cursor, L, _, hb, hh, hc, c, hf => by
      simp only [fields, Option.some.injEq] at hf
      subst hf
      exact ⟨[], by simp [DescL], by simp [encParts]; exact At_nil (by omega),
        by simp [encParts]; exact At_nil (by omega), by simp [encParts], hc⟩
    | k :: ks, off, len, head, cursor, L, hw, hb, hh, hc, c, hf => by
      simp only [WFAll] at hw
      simp only [headSize] at hh
      simp only [fields] at hf
      by_cases hs : k.inlineSize > 0
      · simp only [hs, if_true] at hf hh
        by_cases h0 : (walk cd k (off + head) k.inlineSize L).1 = 0
        · simp [h0] at hf
        simp only [h0, if_false] at hf
        obtain ⟨v, hd, hat, hn, _⟩ :=
          walk_sound cd hcd k (off + head) k.inlineSize L hw.1 (by omega) h0
        obtain ⟨vs, hds, hh', ht', hc', hcl'⟩ :=
          fields_sound cd hcd ks off len (head + k.inlineSize) cursor _ hw.2 hb (by omega) hc c hf
        have hst : v.isStatic = true := by
          have := inlineSize_of_desc hd; split at this <;> simp_all
        have hsz : k.inlineSize = (enc v).length := by
          have := inlineSize_of_desc hd; simp [hst] at this; exact this
        refine ⟨v :: vs, by rw [DescL]; exact ⟨hd, hds⟩, ?_, ?_, ?_, hcl'⟩
        · rw [encParts_cons_static hst, At_append]
          exact ⟨hat, by rw [← hsz, Nat.add_assoc]; exact hh'⟩
        · rw [encParts_cons_static hst]; exact ht'
        · rw [encParts_cons_static hst]; exact hc'
      · simp only [hs, if_false] at hf hh
        have hz : k.inlineSize = 0 := by omega
        have hkd := inlineSize_zero hw.1 hz
        by_cases h0 : (tail cd k off len head cursor L).1 = 0
        · simp [h0] at hf
        simp only [h0, if_false] at hf
        obtain ⟨v, hd, hhead, hat, ht, htl⟩ :=
          tail_sound cd hcd k off len head cursor L hw.1 hb (by omega) hc h0
        have hvd := desc_dyn hkd hd
        obtain ⟨vs, hds, hh', ht', hc', hcl'⟩ :=
          fields_sound cd hcd ks off len (head + 32) _ _ hw.2 hb (by omega) (by omega) c hf
        rw [ht] at hh' ht' hc'
        refine ⟨v :: vs, by rw [DescL]; exact ⟨hd, hds⟩, ?_, ?_, ?_, hcl'⟩
        · rw [encParts_cons_dyn hvd, At_append]
          exact ⟨hhead, by simp only [length_word]; rw [Nat.add_assoc]; exact hh'⟩
        · rw [encParts_cons_dyn hvd, At_append]
          exact ⟨hat, by rw [Nat.add_assoc]; exact ht'⟩
        · rw [encParts_cons_dyn hvd, hc']; simp; omega
  termination_by ks => (sizeOf ks, 3)

  theorem elems_sound (cd : Bytes) (hcd : cd.length < 2 ^ 200) (e : Sh) :
      (off len n i c : Nat) → (L : Loc) → e.WF → e.inlineSize = 0 →
      off + len ≤ cd.length → i * 32 + n * 32 ≤ len → c ≤ len →
      ∀ c', (elems cd e off len n i c L).1 = some c' →
      ∃ vs, vs.length = n ∧ DescAll e vs ∧ At cd (off + i * 32) (encParts vs c).1 ∧
        At cd (off + c) (encParts vs c).2 ∧ c' = c + (encParts vs c).2.length ∧ c' ≤ len
    | off, len, 0, i, c, L, _, _, hb, hn, hc, c', hf => by
      simp only [elems, Option.some.injEq] at hf
      subst hf
      exact ⟨[], rfl, by simp [DescAll], by simp [encParts]; exact At_nil (by omega),
        by simp [encParts]; exact At_nil (by omega), by simp [encParts], hc⟩
    | off, len, n + 1, i, c, L, hw, hz, hb, hn, hc, c', hf => by
      simp only [elems] at hf
      have hed := inlineSize_zero hw hz
      by_cases h0 : (tail cd e off len (i * 32) c L).1 = 0
      · simp [h0] at hf
      simp only [h0, if_false] at hf
      obtain ⟨v, hd, hhead, hat, ht, htl⟩ :=
        tail_sound cd hcd e off len (i * 32) c L hw hb (by rw [Nat.add_mul] at hn; omega) hc h0
      have hvd := desc_dyn hed hd
      obtain ⟨vs, hl, hds, hh', ht', hc', hcl'⟩ :=
        elems_sound cd hcd e off len n (i + 1) _ _ hw hz hb (by rw [Nat.add_mul] at hn ⊢; omega)
          (by omega) c' hf
      rw [ht] at hh' ht' hc'
      refine ⟨v :: vs, by simp [hl], by rw [DescAll]; exact ⟨hd, hds⟩, ?_, ?_, ?_, hcl'⟩
      · rw [encParts_cons_dyn hvd, At_append]
        exact ⟨hhead, by simp only [length_word]; rw [Nat.add_assoc, ← Nat.succ_mul]; exact hh'⟩
      · rw [encParts_cons_dyn hvd, At_append]
        exact ⟨hat, by rw [Nat.add_assoc]; exact ht'⟩
      · rw [encParts_cons_dyn hvd, hc']; simp; omega
  termination_by _ _ n => (sizeOf e, n + 7)

  theorem tail_sound (cd : Bytes) (hcd : cd.length < 2 ^ 200) (s : Sh)
      (off len head cursor : Nat) (L : Loc) (hw : s.WF) (hb : off + len ≤ cd.length)
      (hh : head + 32 ≤ len) (hc : cursor ≤ len) (hn : (tail cd s off len head cursor L).1 ≠ 0) :
      ∃ v, Desc s v ∧ At cd (off + head) (word cursor) ∧ At cd (off + cursor) (enc v) ∧
        (tail cd s off len head cursor L).1 = cursor + (enc v).length ∧
        cursor + (enc v).length ≤ len := by
    simp only [tail] at hn ⊢
    by_cases h1 : (rd cd (off + head) (len - head) != cursor) = true
    · simp [h1] at hn
    simp only [h1, Bool.false_eq_true, ite_false] at hn ⊢
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1
    by_cases h0 : (walk cd s (off + cursor) (len - cursor) L).1 = 0
    · simp [h0] at hn
    obtain ⟨v, hd, hat, hn', hl⟩ :=
      walk_sound cd hcd s (off + cursor) (len - cursor) L hw (by omega) h0
    have hw' := At_rd cd (off + head) (len - head) (by omega) (by omega)
    rw [h1] at hw'
    exact ⟨v, hd, hw', hat, by rw [if_neg h0, hn'], by omega⟩
  termination_by (sizeOf s, 6)

  theorem buffer_sound (cd : Bytes) (hcd : cd.length < 2 ^ 200) :
      (s : Sh) → (off len : Nat) → (L : Loc) → s.WF → off + len ≤ cd.length →
      (buffer cd s off len L).1 = true →
      ∃ v, Desc s v ∧ At cd off (content v) ∧ (content v).length = len
    | .buffer i lead [k], off, len, L, hw, hb, hok => by
      simp only [Sh.WF] at hw
      simp only [buffer] at hok
      by_cases h1 : lead ≥ len
      · simp [h1] at hok
      simp only [h1, ite_false] at hok
      by_cases h2 : ((walk cd k (off + lead) (len - lead) L).1 != len - lead) = true
      · simp [h2] at hok
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h2
      have h0 : (walk cd k (off + lead) (len - lead) L).1 ≠ 0 := by
        rw [h2]
        cases k with
        | word _ =>
          intro h; have := (by simp [walk] at h2; split at h2 <;> omega : False); exact this
        | tuple j ks' =>
          intro h
          simp only [walk] at h2
          split at h2
          · omega
          · revert h2; generalize fields cd ks' (off + lead) (len - lead) 0 (headSize ks') L = r
            rcases r with ⟨_ | c, L1⟩ <;> simp <;> omega
        | _ => simp [Sh.isParams] at hw
      obtain ⟨u, hd, hat, hn, _⟩ := walk_sound cd hcd k (off + lead) (len - lead) L hw.2 (by omega) h0
      have hpre := At_take cd off lead (by omega)
      cases k with
      | word j =>
        cases u with
        | word w =>
          refine ⟨.call ((cd.drop off).take lead) [.word w], ?_, ?_, ?_⟩
          · simp [Desc] at hd ⊢; omega
          · simp only [content, encTuple_word]
            have hpl : ((cd.drop off).take lead).length = lead := by simp; omega
            rw [At_append, hpl]; refine ⟨hpre, ?_⟩
            simpa [enc] using hat
          · simp [content, encTuple_word]; simp [enc] at hn; omega
        | _ => simp [Desc] at hd
      | tuple j ks' =>
        cases u with
        | tuple args =>
          rw [Desc] at hd
          refine ⟨.call ((cd.drop off).take lead) args, ?_, ?_, ?_⟩
          · rw [Desc]; exact ⟨by simp; omega, hd⟩
          · simp only [content]
            have hpl : ((cd.drop off).take lead).length = lead := by simp; omega
            rw [At_append, hpl]; refine ⟨hpre, ?_⟩
            rw [enc_tuple] at hat; exact hat
          · simp [content]; rw [enc_tuple] at hn; omega
        | _ => simp [Desc] at hd
      | _ => simp [Sh.isParams] at hw
    | .buffer i lead [], off, len, L, _, hb, _ =>
      ⟨.bytes ((cd.drop off).take len), by simp [Desc], At_take cd off len hb, by simp [content]; omega⟩
    | .buffer i lead (k1 :: k2 :: ks), off, len, L, _, hb, _ =>
      ⟨.bytes ((cd.drop off).take len), by simp [Desc], At_take cd off len hb, by simp [content]; omega⟩
    | .word _, _, _, _, _, _, hok | .tuple _ _, _, _, _, _, _, hok
    | .array _ _, _, _, _, _, _, hok => by simp [buffer] at hok
  termination_by s => (sizeOf s, 4)
end

end DecoderFaithfulness.Scan
