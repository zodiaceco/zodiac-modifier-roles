import Evaluate.Spec

/-!
# ABI decoding is unique

`enc_inj`: two values a shape describes with the same encoding are equal;
`content_inj`: the same for the content of `Buffer` values (nested
calldata). With `DecoderFaithfulness.strict_reading` (some value encodes
the calldata) this makes "the value of the calldata" well defined, and
with it which branch value of a variant `Buffer` the specification reads
(`compV`).

Encodings shorter than `2^256` bytes, so that offset and length words do
not wrap.
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

theorem word_inj' {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : word a = word b) : a = b := by
  have := congrArg wordVal h
  rwa [wordVal_word a ha, wordVal_word b hb] at this

theorem append_inj_len {a b c d : Bytes} (h : a ++ b = c ++ d) (hl : a.length = c.length) :
    a = c ∧ b = d := List.append_inj h hl

theorem encParts_static_cursor : ∀ (vs : List Val) (c c' : Nat), Val.allStatic vs = true →
    encParts vs c = encParts vs c'
  | [], _, _, _ => by simp [encParts]
  | v :: vs, c, c', h => by
    simp only [Val.allStatic, Bool.and_eq_true] at h
    rw [encParts_cons_static h.1, encParts_cons_static h.1, encParts_static_cursor vs c c' h.2]

/-- If some field is dynamic, the heads determine the cursor. -/
theorem heads_cursor : ∀ (ks : List Sh) (vs1 vs2 : List Val) (c1 c2 : Nat),
    DescL ks vs1 → DescL ks vs2 → anyDyn ks = true →
    (encParts vs1 c1).1 = (encParts vs2 c2).1 → c1 < 2 ^ 256 → c2 < 2 ^ 256 → c1 = c2
  | [], _, _, _, _, _, _, ha, _, _, _ => by simp [anyDyn] at ha
  | k :: ks, v1 :: vs1, v2 :: vs2, c1, c2, h1, h2, ha, he, hc1, hc2 => by
    rw [DescL] at h1 h2
    have hd1 := dyn_of_desc k v1 h1.1
    have hd2 := dyn_of_desc k v2 h2.1
    cases hk : k.dyn
    · have hs1 : v1.isStatic = true := by rw [hk] at hd1; simpa using hd1.symm
      have hs2 : v2.isStatic = true := by rw [hk] at hd2; simpa using hd2.symm
      rw [encParts_cons_static hs1, encParts_cons_static hs2] at he
      have hl := (size_of_desc k v1 h1.1 hs1).symm.trans (size_of_desc k v2 h2.1 hs2)
      have := (List.append_inj he hl).2
      simp only [anyDyn, hk, Bool.false_or] at ha
      exact heads_cursor ks vs1 vs2 c1 c2 h1.2 h2.2 ha this hc1 hc2
    · have hs1 : v1.isStatic = false := by rw [hk] at hd1; simpa using hd1.symm
      have hs2 : v2.isStatic = false := by rw [hk] at hd2; simpa using hd2.symm
      rw [encParts_cons_dyn hs1, encParts_cons_dyn hs2] at he
      exact word_inj' hc1 hc2 (List.append_inj he (by simp)).1
  | _ :: _, [], _, _, _, h1, _, _, _, _, _ => by simp [DescL] at h1
  | _ :: _, _ :: _, [], _, _, _, h2, _, _, _, _ => by simp [DescL] at h2

theorem descAll_descL (e : Sh) : ∀ (vs : List Val), DescAll e vs →
    DescL (List.replicate vs.length e) vs
  | [], _ => by simp [DescL]
  | v :: vs, h => by
    rw [DescAll] at h
    simp only [List.length_cons, List.replicate_succ]
    rw [DescL]; exact ⟨h.1, descAll_descL e vs h.2⟩

theorem descL_length : ∀ (ks : List Sh) (vs : List Val), DescL ks vs → ks.length = vs.length
  | [], [], _ => rfl
  | _ :: ks, _ :: vs, h => by rw [DescL] at h; simp [descL_length ks vs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [DescL] at h

theorem headLen_eq_of (ks : List Sh) (vs1 vs2 : List Val) (h1 : DescL ks vs1) (h2 : DescL ks vs2) :
    headLen vs1 = headLen vs2 := by
  rw [← headSize_eq ks vs1 h1, ← headSize_eq ks vs2 h2]

theorem encParts_snd_length_le (vs : List Val) (c : Nat) :
    ∀ v ∈ vs, v.isStatic = false → (enc v).length ≤ (encParts vs c).2.length := by
  induction vs generalizing c with
  | nil => simp
  | cons v vs ih =>
    intro x hx hs
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [encParts_cons_dyn hs]; simp
    · by_cases hv : v.isStatic
      · rw [encParts_cons_static hv]; exact ih c x hx hs
      · rw [encParts_cons_dyn (by simpa using hv)]; simp only [List.length_append]
        have := ih (c + (enc v).length) x hx hs; omega

/-- What a `Buffer` describes: nested calldata with one word, nested
    calldata with a tuple of parameters, or (opaque, variant) any bytes. -/
theorem desc_buffer {i lead : Nat} {ks : List Sh} {v : Val} (h : Desc (.buffer i lead ks) v) :
    (∃ j pre w, ks = [.word j] ∧ v = .call pre [.word w] ∧ pre.length = lead ∧ w.length = 32) ∨
    (∃ j ks' pre args, ks = [.tuple j ks'] ∧ v = .call pre args ∧ pre.length = lead ∧
      ks' ≠ [] ∧ DescL ks' args) ∨
    (∃ b, v = .bytes b ∧ ks.length ≠ 1) := by
  rcases ks with _ | ⟨k, _ | ⟨k2, ks⟩⟩
  · cases v <;> simp [Desc] at h ⊢
  · cases k with
    | word j =>
      cases v with
      | call pre args =>
        rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
        · simp [Desc] at h
        · cases a <;> simp [Desc] at h
          exact .inl ⟨j, pre, _, rfl, rfl, h.1, h.2⟩
        · simp [Desc] at h
      | _ => simp [Desc] at h
    | tuple j ks' =>
      cases v with
      | call pre args => rw [Desc] at h; exact .inr (.inl ⟨j, ks', pre, args, rfl, rfl, h⟩)
      | _ => simp [Desc] at h
    | _ => cases v <;> simp [Desc] at h
  · cases v <;> simp [Desc] at h ⊢

mutual
  /-- **Unique decoding.** Two values a shape describes with the same
      encoding are equal. -/
  theorem enc_inj : (s : Sh) → (v1 v2 : Val) → Desc s v1 → Desc s v2 → enc v1 = enc v2 →
      (enc v1).length < 2 ^ 256 → v1 = v2
    | .word _, .word w1, .word w2, _, _, he, _ => by simp [enc] at he; rw [he]
    | .tuple _ ks, .tuple vs1, .tuple vs2, h1, h2, he, hl => by
      rw [Desc] at h1 h2
      rw [enc_tuple, enc_tuple] at he
      have hh := headLen_eq_of ks vs1 vs2 h1.2 h2.2
      have hsplit := List.append_inj he (by rw [encParts_fst_length, encParts_fst_length, hh])
      rw [enc_tuple, encTuple_length] at hl
      rw [← hh] at hsplit
      rw [fields_inj ks vs1 vs2 (headLen vs1) h1.2 h2.2 hsplit.1 hsplit.2
        (by rw [encParts_fst_length]; omega) hl]
    | .array _ e, .array vs1, .array vs2, h1, h2, he, hl => by
      rw [Desc] at h1 h2
      have hl2 : (enc (.array vs2)).length < 2 ^ 256 := by rw [← he]; exact hl
      rw [enc_array, enc_array] at he
      rw [enc_array] at hl hl2
      rw [List.length_append, length_word, encTuple_length] at hl hl2
      have hl0 : vs1.length < 2 ^ 256 := by have := headLen_ge e vs1 h1; omega
      have hl0' : vs2.length < 2 ^ 256 := by have := headLen_ge e vs2 h2; omega
      have hw := List.append_inj he (by simp)
      have hn : vs1.length = vs2.length := word_inj' hl0 hl0' hw.1
      have d1 := descAll_descL e vs1 h1
      have d2 := descAll_descL e vs2 h2
      rw [hn] at d1
      have hh := headLen_eq_of _ vs1 vs2 d1 d2
      have hw2 := hw.2
      unfold encTuple at hw2
      have hsplit := List.append_inj hw2 (by rw [encParts_fst_length, encParts_fst_length, hh])
      rw [← hh] at hsplit
      have hb1 : (encParts vs1 (headLen vs1)).1.length < 2 ^ 256 := by
        rw [encParts_fst_length]; omega
      have hb2 : headLen vs1 + (encParts vs1 (headLen vs1)).2.length < 2 ^ 256 := by omega
      generalize List.replicate vs2.length e = ks at d1 d2
      have hs1 := hsplit.1
      have hs2 := hsplit.2
      clear hsplit he hl hl2 hw hw2 h1 h2 hn hh hl0 hl0'
      have hf : vs1 = vs2 := fields_inj ks vs1 vs2 (headLen vs1) d1 d2 hs1 hs2 hb1 hb2
      rw [hf]
    | .buffer i lead ks, v1, v2, h1, h2, he, hl => by
      rw [enc_buffer h1, enc_buffer h2] at he
      rw [enc_buffer h1] at hl
      unfold encBytes at he hl
      have hw := List.append_inj (by simpa only [List.append_assoc] using he) (by simp)
      have hc0 := congrArg List.length he
      simp only [List.length_append, length_word] at hc0 hl
      have := ceil32_ge (content v1).length
      have := ceil32_ge (content v2).length
      have hc : (content v1).length = (content v2).length := word_inj' (by omega) (by omega) hw.1
      have := List.append_inj hw.2 hc
      exact content_inj (.buffer i lead ks) v1 v2 rfl h1 h2 this.1 (by omega)
    | .word _, .tuple _, _, h, _, _, _ | .word _, .array _, _, h, _, _, _
    | .word _, .bytes _, _, h, _, _, _ | .word _, .call _ _, _, h, _, _, _
    | .tuple _ _, .word _, _, h, _, _, _ | .tuple _ _, .array _, _, h, _, _, _
    | .tuple _ _, .bytes _, _, h, _, _, _ | .tuple _ _, .call _ _, _, h, _, _, _
    | .array _ _, .word _, _, h, _, _, _ | .array _ _, .tuple _, _, h, _, _, _
    | .array _ _, .bytes _, _, h, _, _, _ | .array _ _, .call _ _, _, h, _, _, _ => by
      simp [Desc] at h
    | .word _, .word _, .tuple _, _, h, _, _ | .word _, .word _, .array _, _, h, _, _
    | .word _, .word _, .bytes _, _, h, _, _ | .word _, .word _, .call _ _, _, h, _, _
    | .tuple _ _, .tuple _, .word _, _, h, _, _ | .tuple _ _, .tuple _, .array _, _, h, _, _
    | .tuple _ _, .tuple _, .bytes _, _, h, _, _ | .tuple _ _, .tuple _, .call _ _, _, h, _, _
    | .array _ _, .array _, .word _, _, h, _, _ | .array _ _, .array _, .tuple _, _, h, _, _
    | .array _ _, .array _, .bytes _, _, h, _, _ | .array _ _, .array _, .call _ _, _, h, _, _ => by
      simp [Desc] at h
  termination_by _ v1 => (sizeOf v1, 2)
  decreasing_by
    all_goals
      simp_wf
      first
        | (apply Prod.Lex.right; omega)
        | (apply Prod.Lex.left; simp; omega)
        | (apply Prod.Lex.left; simp)
        | (apply Prod.Lex.left; omega)

  /-- Fields of a tuple (or elements of an array) with the same heads and
      tails from the same cursor are equal. -/
  theorem fields_inj : (ks : List Sh) → (vs1 vs2 : List Val) → (c : Nat) →
      DescL ks vs1 → DescL ks vs2 → (encParts vs1 c).1 = (encParts vs2 c).1 →
      (encParts vs1 c).2 = (encParts vs2 c).2 → (encParts vs1 c).1.length < 2 ^ 256 →
      c + (encParts vs1 c).2.length < 2 ^ 256 → vs1 = vs2
    | [], [], [], _, _, _, _, _, _, _ => rfl
    | k :: ks, v1 :: vs1, v2 :: vs2, c, h1, h2, hh, ht, hb1, hb2 => by
      rw [DescL] at h1 h2
      have hd1 := dyn_of_desc k v1 h1.1
      have hd2 := dyn_of_desc k v2 h2.1
      cases hk : k.dyn
      · have hs1 : v1.isStatic = true := by rw [hk] at hd1; simpa using hd1.symm
        have hs2 : v2.isStatic = true := by rw [hk] at hd2; simpa using hd2.symm
        rw [encParts_cons_static hs1, encParts_cons_static hs2] at hh ht
        rw [encParts_cons_static hs1] at hb1 hb2
        have hl := (size_of_desc k v1 h1.1 hs1).symm.trans (size_of_desc k v2 h2.1 hs2)
        have hsp := List.append_inj hh hl
        simp only [List.length_append] at hb1
        have hv : v1 = v2 := enc_inj k v1 v2 h1.1 h2.1 hsp.1 (by omega)
        rw [hv, fields_inj ks vs1 vs2 c h1.2 h2.2 hsp.2 ht (by omega) hb2]
      · have hs1 : v1.isStatic = false := by rw [hk] at hd1; simpa using hd1.symm
        have hs2 : v2.isStatic = false := by rw [hk] at hd2; simpa using hd2.symm
        rw [encParts_cons_dyn hs1, encParts_cons_dyn hs2] at hh ht
        rw [encParts_cons_dyn hs1] at hb1 hb2
        simp only [List.length_append] at hb1 hb2
        have hh' := (List.append_inj hh (by simp)).2
        -- the lengths of the two tails agree
        have hlen : (enc v1).length = (enc v2).length := by
          cases ha : anyDyn ks
          · have hst1 : Val.allStatic vs1 = true := by
              have := anyDyn_of_descL ks vs1 h1.2; rw [ha] at this; simpa using this.symm
            have hst2 : Val.allStatic vs2 = true := by
              have := anyDyn_of_descL ks vs2 h2.2; rw [ha] at this; simpa using this.symm
            rw [encParts_snd_nil _ _ hst1, encParts_snd_nil _ _ hst2] at ht
            simp only [List.append_nil] at ht; rw [ht]
          · have hb2' : (enc v2).length ≤ (enc v1).length + (encParts vs1 (c + (enc v1).length)).2.length := by
              have := congrArg List.length ht; simp only [List.length_append] at this; omega
            have := heads_cursor ks vs1 vs2 _ _ h1.2 h2.2 ha hh' (by omega) (by omega)
            omega
        have hsp := List.append_inj ht hlen
        have hv : v1 = v2 := enc_inj k v1 v2 h1.1 h2.1 hsp.1 (by omega)
        subst hv
        rw [fields_inj ks vs1 vs2 (c + (enc v1).length) h1.2 h2.2 hh' hsp.2
          (by rw [encParts_fst_length] at hb1 ⊢; omega) (by omega)]
    | [], _ :: _, _, _, h1, _, _, _, _, _ | _ :: _, [], _, _, h1, _, _, _, _, _ => by
      simp [DescL] at h1
    | [], [], _ :: _, _, _, h2, _, _, _, _ | _ :: _, _ :: _, [], _, _, h2, _, _, _, _ => by
      simp [DescL] at h2
  termination_by _ vs1 => (sizeOf vs1, 3)
  decreasing_by
    all_goals
      simp_wf
      first
        | (apply Prod.Lex.right; omega)
        | (apply Prod.Lex.left; simp; omega)
        | (apply Prod.Lex.left; simp)
        | (apply Prod.Lex.left; omega)

  /-- **Unique decoding of nested calldata.** Two values a `Buffer` shape
      describes with the same content are equal. -/
  theorem content_inj : (s : Sh) → (v1 v2 : Val) → s.isBuffer = true → Desc s v1 → Desc s v2 →
      content v1 = content v2 → (content v1).length < 2 ^ 256 → v1 = v2
    | .buffer i lead ks, .call pre1 args1, v2, _, h1, h2, hc, hl => by
      rcases desc_buffer h1 with ⟨j, _, w1, rfl, h, hp1, -⟩ | ⟨j, ks', _, _, rfl, h, hp1, -, d1⟩ |
        ⟨_, h, -⟩
      · simp only [Val.call.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rcases desc_buffer h2 with ⟨_, pre2, w2, -, rfl, hp2, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, -, hk⟩
        · simp only [content, encTuple_word] at hc
          have := List.append_inj hc (by rw [hp1, hp2])
          rw [this.1, this.2]
        · simp at h
        · simp at hk
      · simp only [Val.call.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rcases desc_buffer h2 with ⟨_, _, _, h, -⟩ | ⟨_, _, pre2, args2, h, rfl, hp2, -, d2⟩ | ⟨_, -, hk⟩
        · simp at h
        · simp only [List.cons.injEq, Sh.tuple.injEq, and_true] at h
          obtain ⟨-, rfl⟩ := h
          simp only [content] at hc hl
          have hp := List.append_inj hc (by rw [hp1, hp2])
          have hh := headLen_eq_of ks' args1 args2 d1 d2
          have hc2 := hp.2
          unfold encTuple at hc2
          have hsplit := List.append_inj hc2 (by rw [encParts_fst_length, encParts_fst_length, hh])
          rw [← hh] at hsplit
          simp only [List.length_append, encTuple_length] at hl
          have hb1 : (encParts args1 (headLen args1)).1.length < 2 ^ 256 := by
            rw [encParts_fst_length]; omega
          have hb2 : headLen args1 + (encParts args1 (headLen args1)).2.length < 2 ^ 256 := by omega
          have hs1 := hsplit.1
          have hs2 := hsplit.2
          have hf : args1 = args2 := fields_inj ks' args1 args2 (headLen args1) d1 d2 hs1 hs2 hb1 hb2
          rw [hp.1, hf]
        · simp at hk
      · simp at h
    | .buffer i lead ks, .bytes b1, v2, _, h1, h2, hc, _ => by
      rcases desc_buffer h1 with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, -, hk1⟩
      · simp at h
      · simp at h
      · rcases desc_buffer h2 with ⟨_, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨b2, rfl, -⟩
        · simp [h] at hk1
        · simp [h] at hk1
        · simp only [content] at hc; rw [hc]
    | .buffer _ _ _, .word _, _, _, h1, _, _, _ | .buffer _ _ _, .tuple _, _, _, h1, _, _, _
    | .buffer _ _ _, .array _, _, _, h1, _, _, _ => by
      rcases desc_buffer h1 with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, h, -⟩ <;> simp at h
    | .word _, _, _, hb, _, _, _, _ | .tuple _ _, _, _, hb, _, _, _, _
    | .array _ _, _, _, hb, _, _, _, _ => by simp [Sh.isBuffer] at hb
  termination_by _ v1 => (sizeOf v1, 1)
  decreasing_by
    all_goals
      simp_wf
      first
        | (apply Prod.Lex.right; omega)
        | (apply Prod.Lex.left; simp; omega)
        | (apply Prod.Lex.left; simp)
        | (apply Prod.Lex.left; omega)
end

end Evaluate
