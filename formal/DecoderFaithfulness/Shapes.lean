import DecoderFaithfulness.Frame

/-! # Shapes against values: sizes and static decoding -/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

theorem enc_bytes (b : Bytes) : enc (.bytes b) = encBytes b := by simp [enc]

theorem enc_call' (pre : Bytes) (args : List Val) :
    enc (.call pre args) = encBytes (content (.call pre args)) := by
  rw [enc_call]; rfl

/-- `Buffer` values are encoded as `bytes` of their content. -/
theorem enc_buffer {i lead : Nat} {ks : List Sh} {v : Val} (h : Desc (.buffer i lead ks) v) :
    enc v = encBytes (content v) := by
  cases v with
  | bytes b => rfl
  | call pre args => exact enc_call' pre args
  | word _ | tuple _ | array _ =>
    rcases ks with _ | ⟨k, _ | ⟨_, _⟩⟩
    · simp [Desc] at h
    · cases k <;> simp [Desc] at h
    · simp [Desc] at h

mutual
  theorem enc_ge32 : (s : Sh) → (v : Val) → Desc s v → 32 ≤ (enc v).length
    | .word _, .word w, h => by simp [Desc] at h; simp [enc, h]
    | .tuple _ ks, .tuple vs, h => by
      rw [Desc] at h
      rw [enc_tuple, encTuple_length]
      have := headLen_ge32 ks vs h.1 h.2
      omega
    | .array _ _, .array vs, _ => by simp [enc]
    | .buffer _ _ _, .call pre args, _ => by
      rw [enc_call', length_encBytes]; omega
    | .buffer _ _ _, .bytes b, _ => by rw [enc_bytes, length_encBytes]; omega
    | .word _, .tuple _, h | .word _, .array _, h | .word _, .bytes _, h
    | .word _, .call _ _, h => by simp [Desc] at h
    | .tuple _ _, .word _, h | .tuple _ _, .array _, h | .tuple _ _, .bytes _, h
    | .tuple _ _, .call _ _, h => by simp [Desc] at h
    | .array _ _, .word _, h | .array _ _, .tuple _, h | .array _ _, .bytes _, h
    | .array _ _, .call _ _, h => by simp [Desc] at h
    | .buffer _ _ ks, .word _, h | .buffer _ _ ks, .tuple _, h
    | .buffer _ _ ks, .array _, h => by
      rcases ks with _ | ⟨k, _ | ⟨_, _⟩⟩
      · simp [Desc] at h
      · cases k <;> simp [Desc] at h
      · simp [Desc] at h
  termination_by s v => (sizeOf s, sizeOf v)

  theorem headLen_ge32 : (ks : List Sh) → (vs : List Val) → ks ≠ [] → DescL ks vs →
      32 ≤ headLen vs
    | [], _, h, _ => absurd rfl h
    | k :: _, v :: _, _, h => by
      rw [DescL] at h
      simp only [headLen]
      have := enc_ge32 k v h.1
      split <;> omega
    | _ :: _, [], _, h => by simp [DescL] at h
  termination_by ks vs => (sizeOf ks, sizeOf vs)
end

theorem encTuple_ge32 {ks : List Sh} {vs : List Val} (hne : ks ≠ []) (h : DescL ks vs) :
    32 ≤ (encTuple vs).length := by
  rw [encTuple_length]; have := headLen_ge32 ks vs hne h; omega

/-- `inlineSize` is the encoded size of a static value, 0 for a dynamic one. -/
theorem inlineSize_of_desc {k : Sh} {v : Val} (h : Desc k v) :
    k.inlineSize = if v.isStatic then (enc v).length else 0 := by
  unfold Sh.inlineSize
  rw [dyn_of_desc k v h]
  cases hs : v.isStatic
  · simp
  · simp [size_of_desc k v h hs]

theorem headSize_eq : (ks : List Sh) → (vs : List Val) → DescL ks vs → headSize ks = headLen vs
  | [], [], _ => by simp [headSize, headLen]
  | k :: ks, v :: vs, h => by
    rw [DescL] at h
    simp only [headSize, headLen, inlineSize_of_desc h.1, headSize_eq ks vs h.2]
    have := enc_ge32 k v h.1
    cases v.isStatic
    · simp
    · have h0 : (enc v).length > 0 := by omega
      simp [h0]
  | [], _ :: _, h | _ :: _, [], h => by simp [DescL] at h

/-! ## Static shapes: any bytes of the right size are a value -/

mutual
  theorem headWords_pos : (e : Sh) → e.WF → e.dyn = false → 0 < e.headWords
    | .word _, _, _ => by simp [Sh.headWords]
    | .tuple _ ks, hw, hd => by
      simp only [Sh.WF] at hw
      simp only [Sh.dyn] at hd
      simp only [Sh.headWords]
      exact sumHead_pos ks hw.1 hw.2 hd
    | .array _ _, _, hd | .buffer _ _ _, _, hd => by simp [Sh.dyn] at hd
  theorem sumHead_pos : (ks : List Sh) → ks ≠ [] → WFAll ks → anyDyn ks = false →
      0 < sumHead ks
    | [], h, _, _ => absurd rfl h
    | k :: ks, _, hw, hd => by
      simp only [WFAll] at hw
      simp only [anyDyn, Bool.or_eq_false_iff] at hd
      simp only [sumHead, hd.1]
      have := headWords_pos k hw.1 hd.1
      simp; omega
end

theorem inlineSize_pos {e : Sh} (hw : e.WF) (hd : e.dyn = false) : 0 < e.inlineSize := by
  unfold Sh.inlineSize; rw [hd]; have := headWords_pos e hw hd; simp; omega

theorem inlineSize_zero {e : Sh} (hw : e.WF) (h : e.inlineSize = 0) : e.dyn = true := by
  cases hd : e.dyn
  · have := inlineSize_pos hw hd; omega
  · rfl

mutual
  theorem static_decode : (e : Sh) → e.WF → e.dyn = false → (bs : Bytes) →
      bs.length = e.headWords * 32 → ∃ v, Desc e v ∧ v.isStatic = true ∧ enc v = bs
    | .word _, _, _, bs, h => ⟨.word bs, by simp [Desc]; simp [Sh.headWords] at h; exact h,
        by simp [Val.isStatic], by simp [enc]⟩
    | .tuple _ ks, hw, hd, bs, h => by
      simp only [Sh.WF] at hw
      simp only [Sh.dyn] at hd
      simp only [Sh.headWords] at h
      obtain ⟨vs, hd', hs, he⟩ := static_decodeL ks hw.2 hd bs h
      refine ⟨.tuple vs, ?_, by simp [Val.isStatic, hs], ?_⟩
      · rw [Desc]; exact ⟨hw.1, hd'⟩
      · rw [enc_tuple]
        show (encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2 = bs
        rw [encParts_snd_nil vs _ hs, List.append_nil, he]
    | .array _ _, _, hd, _, _ | .buffer _ _ _, _, hd, _, _ => by simp [Sh.dyn] at hd

  theorem static_decodeL : (ks : List Sh) → WFAll ks → anyDyn ks = false → (bs : Bytes) →
      bs.length = sumHead ks * 32 →
      ∃ vs, DescL ks vs ∧ Val.allStatic vs = true ∧ ∀ c, (encParts vs c).1 = bs
    | [], _, _, bs, h => ⟨[], by simp [DescL], by simp [Val.allStatic], by
        intro c; simp [sumHead] at h; simp [encParts, h]⟩
    | k :: ks, hw, hd, bs, h => by
      simp only [WFAll] at hw
      simp only [anyDyn, Bool.or_eq_false_iff] at hd
      simp only [sumHead, hd.1, Bool.false_eq_true, ite_false, Nat.add_mul] at h
      obtain ⟨v, hv, hvs, hve⟩ := static_decode k hw.1 hd.1 (bs.take (k.headWords * 32))
        (by simp; omega)
      obtain ⟨vs, hvs', hss, hvse⟩ := static_decodeL ks hw.2 hd.2 (bs.drop (k.headWords * 32))
        (by simp; omega)
      refine ⟨v :: vs, by rw [DescL]; exact ⟨hv, hvs'⟩, by simp [Val.allStatic, hvs, hss], ?_⟩
      intro c
      rw [encParts_cons_static hvs, hve, hvse c, List.take_append_drop]
end

/-- `n` static elements of shape `e`, from `n * inlineSize` bytes. -/
theorem static_decode_many (e : Sh) (hw : e.WF) (hd : e.dyn = false) :
    (n : Nat) → (bs : Bytes) → bs.length = n * e.inlineSize →
    ∃ vs, vs.length = n ∧ DescAll e vs ∧ Val.allStatic vs = true ∧
      ∀ c, (encParts vs c).1 = bs
  | 0, bs, h => ⟨[], rfl, by simp [DescAll], by simp [Val.allStatic], by
      intro c; simp at h; simp [encParts, h]⟩
  | n + 1, bs, h => by
    have hsz : e.inlineSize = e.headWords * 32 := by simp [Sh.inlineSize, hd]
    obtain ⟨v, hv, hvs, hve⟩ := static_decode e hw hd (bs.take e.inlineSize)
      (by rw [← hsz]; simp; rw [h, Nat.succ_mul]; omega)
    obtain ⟨vs, hl, hvs', hss, hvse⟩ := static_decode_many e hw hd n (bs.drop e.inlineSize)
      (by simp; rw [h, Nat.succ_mul]; omega)
    refine ⟨v :: vs, by simp [hl], by rw [DescAll]; exact ⟨hv, hvs'⟩,
      by simp [Val.allStatic, hvs, hss], ?_⟩
    intro c
    rw [encParts_cons_static hvs, hve, hvse c, List.take_append_drop]

end DecoderFaithfulness.Scan
