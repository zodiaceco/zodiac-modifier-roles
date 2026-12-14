import DecoderFaithfulness.Desc

/-! # Lemmas: bytes, words, placement, layout -/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

/-! ## Words -/

theorem snoc_cases (bs : Bytes) (h : bs ≠ []) : ∃ init last, bs = init ++ [last] :=
  ⟨bs.dropLast, bs.getLast h, (List.dropLast_concat_getLast h).symm⟩

theorem natBE_wordVal_aux (k : Nat) (bs : Bytes) (h : bs.length = k) :
    natBE k (wordVal bs) = bs := by
  induction k generalizing bs with
  | zero => cases bs <;> simp_all [natBE]
  | succ k ih =>
    obtain ⟨init, last, rfl⟩ := snoc_cases bs (by intro e; subst e; simp at h)
    simp only [List.length_append, List.length_singleton] at h
    rw [wordVal_append_single, natBE]
    have h1 : (wordVal init * 256 + last.val) / 256 = wordVal init := by
      have := last.isLt; omega
    have h2 : (wordVal init * 256 + last.val) % 256 = last.val := by
      have := last.isLt; omega
    rw [h1, ih init (by omega)]
    congr 1
    simp only [List.cons.injEq, and_true]
    exact Fin.ext h2

theorem natBE_wordVal (bs : Bytes) (h : bs.length = 32) : word (wordVal bs) = bs :=
  natBE_wordVal_aux 32 bs h

theorem wordVal_lt_aux (k : Nat) (bs : Bytes) (h : bs.length = k) : wordVal bs < 256 ^ k := by
  induction k generalizing bs with
  | zero => cases bs <;> simp_all [wordVal]
  | succ k ih =>
    obtain ⟨init, last, rfl⟩ := snoc_cases bs (by intro e; subst e; simp at h)
    simp only [List.length_append, List.length_singleton] at h
    rw [wordVal_append_single, Nat.pow_succ]
    have hi := ih init (by omega)
    have := last.isLt
    calc wordVal init * 256 + last.val < (wordVal init + 1) * 256 := by omega
      _ ≤ 256 ^ k * 256 := Nat.mul_le_mul_right _ hi

theorem wordVal_lt (bs : Bytes) : wordVal bs < 256 ^ bs.length := wordVal_lt_aux _ bs rfl

theorem wordVal_eq_zero_aux (k : Nat) (bs : Bytes) (h : bs.length = k) :
    wordVal bs = 0 ↔ ∀ b ∈ bs, b = 0 := by
  induction k generalizing bs with
  | zero => cases bs <;> simp_all [wordVal]
  | succ k ih =>
    obtain ⟨init, last, rfl⟩ := snoc_cases bs (by intro e; subst e; simp at h)
    simp only [List.length_append, List.length_singleton] at h
    have ih := ih init (by omega)
    rw [wordVal_append_single]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro h b hb
      have h1 : wordVal init = 0 := by omega
      have h2 : last.val = 0 := by omega
      rcases hb with hb | hb
      · exact (ih.mp h1) b hb
      · subst hb; exact Fin.ext h2
    · intro h
      have h1 := ih.mpr (fun b hb => h b (Or.inl hb))
      have h2 := h last (Or.inr rfl)
      rw [h1, h2]; rfl

theorem wordVal_eq_zero (bs : Bytes) : wordVal bs = 0 ↔ ∀ b ∈ bs, b = 0 :=
  wordVal_eq_zero_aux _ bs rfl

theorem zeros_eq_iff (bs : Bytes) : bs = zeros bs.length ↔ ∀ b ∈ bs, b = 0 := by
  simp only [zeros]
  constructor
  · intro h b hb; rw [h] at hb; exact (List.mem_replicate.mp hb).2
  · intro h; exact List.eq_replicate_iff.mpr ⟨rfl, h⟩

/-! ## Placement -/

theorem At_append {cd : Bytes} {l : Nat} {a b : Bytes} :
    At cd l (a ++ b) ↔ At cd l a ∧ At cd (l + a.length) b := by
  unfold At
  simp only [List.length_append]
  constructor
  · rintro ⟨h1, h2⟩
    rw [List.take_add] at h1
    have hlen : ((cd.drop l).take a.length).length = a.length := by simp; omega
    obtain ⟨ha, hb⟩ := List.append_inj h1 hlen
    refine ⟨⟨ha, by omega⟩, ?_, by omega⟩
    rw [List.drop_drop] at hb
    exact hb
  · rintro ⟨⟨ha, _⟩, hb, hb2⟩
    refine ⟨?_, by omega⟩
    rw [List.take_add, ha, List.drop_drop, hb]

theorem At_nil {cd : Bytes} {l : Nat} (h : l ≤ cd.length) : At cd l [] := by simp [At, h]

theorem At.bound {cd : Bytes} {l : Nat} {bs : Bytes} (h : At cd l bs) :
    l + bs.length ≤ cd.length := h.2

/-- The bytes at `l` are `bs`, of any length that fits. -/
theorem At_take (cd : Bytes) (l n : Nat) (h : l + n ≤ cd.length) :
    At cd l ((cd.drop l).take n) := by
  have hl : ((cd.drop l).take n).length = n := by simp; omega
  exact ⟨by rw [hl], by rw [hl]; exact h⟩

theorem At_unique {cd : Bytes} {l : Nat} {a b : Bytes} (ha : At cd l a) (hb : At cd l b)
    (h : a.length = b.length) : a = b := by
  rw [← ha.1, ← hb.1, h]

/-! ## `rd` -/

/-- Reading a word inside a region, where 32 bytes are available. -/
theorem rd_eq (cd : Bytes) (p len : Nat) (hl : 32 ≤ len) (hp : p + 32 ≤ cd.length) :
    rd cd p len = wordVal ((cd.drop p).take 32) := by
  unfold rd
  congr 1
  rw [List.take_append_of_le_length (by simp; omega), List.take_take]
  congr 1; omega

theorem rd_of_At {cd : Bytes} {p len n : Nat} (h : At cd p (word n)) (hl : 32 ≤ len)
    (hn : n < 2 ^ 256) : rd cd p len = n := by
  have hp := h.2; simp only [length_word] at hp
  rw [rd_eq cd p len hl hp]
  have := h.1; simp only [length_word] at this
  rw [this, wordVal_word n hn]

theorem At_rd (cd : Bytes) (p len : Nat) (hl : 32 ≤ len) (hp : p + 32 ≤ cd.length) :
    At cd p (word (rd cd p len)) := by
  rw [rd_eq cd p len hl hp, natBE_wordVal _ (by simp; omega)]
  exact At_take cd p 32 hp

theorem rd_lt (cd : Bytes) (p len : Nat) : rd cd p len < 2 ^ 256 := by
  unfold rd
  have h := wordVal_lt ((((cd.drop p).take len) ++ zeros 32).take 32)
  have hl : ((((cd.drop p).take len) ++ zeros 32).take 32).length = 32 := by simp
  rw [hl] at h
  have : (256 : Nat) ^ 32 = 2 ^ 256 := by decide
  omega

/-- The padding check: `bytes32(data[p : p + k]) == 0` for `k ≤ 32` bytes
    inside the calldata says they are all zero. -/
theorem rd_zero_iff (cd : Bytes) (p k : Nat) (hk : k ≤ 32) (hp : p + k ≤ cd.length) :
    rd cd p k = 0 ↔ (cd.drop p).take k = zeros k := by
  unfold rd
  have hlen : ((cd.drop p).take k).length = k := by simp; omega
  have e : (((cd.drop p).take k ++ zeros 32).take 32) =
      (cd.drop p).take k ++ zeros (32 - k) := by
    rw [List.take_append, hlen, List.take_of_length_le (by rw [hlen]; omega)]
    simp only [zeros, List.take_replicate]
    congr 2; omega
  rw [e, wordVal_eq_zero]
  have hz := zeros_eq_iff ((cd.drop p).take k)
  rw [hlen] at hz
  rw [hz]
  simp only [List.mem_append]
  constructor
  · intro h b hb; exact h b (Or.inl hb)
  · intro h b hb
    rcases hb with hb | hb
    · exact h b hb
    · exact (List.mem_replicate.mp hb).2

/-! ## Rounding: `(x + 31) & ~uint256(31)` -/

theorem and_notU31 (x : Nat) (h : x < 2 ^ 256) : x &&& notU31 = x / 32 * 32 := by
  unfold notU31
  apply Nat.eq_of_testBit_eq
  intro i
  have hm : (2 ^ 256 - 32 : Nat) = (2 ^ 251 - 1) <<< 5 := by decide
  have hq : x / 32 * 32 = (x >>> 5) <<< 5 := by
    simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hm, hq, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h5 : 5 ≤ i
  · have : 5 + (i - 5) = i := by omega
    rw [this]
    by_cases h256 : i < 256
    · simp [h5]; omega
    · have hx : x.testBit i = false := Nat.testBit_lt_two_pow (by
        calc x < 2 ^ 256 := h
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega))
      simp [h5, hx]
  · simp [h5]

theorem roundUp_eq (n : Nat) (h : n + 31 < 2 ^ 256) : (n + 31) &&& notU31 = ceil32 n := by
  rw [and_notU31 _ h]; rfl

theorem ceil32_lt (n : Nat) : ceil32 n < n + 32 := by
  unfold ceil32; have := Nat.div_mul_le_self (n + 31) 32; omega

/-! ## Spec encoding: lengths and parts -/

theorem encParts_fst_length (vs : List Val) (off : Nat) :
    (encParts vs off).1.length = headLen vs := by
  induction vs generalizing off with
  | nil => simp [encParts, headLen]
  | cons v vs ih => by_cases hs : v.isStatic <;> simp [encParts, headLen, hs, ih]

theorem encParts_snd_nil (vs : List Val) (off : Nat) (h : Val.allStatic vs = true) :
    (encParts vs off).2 = [] := by
  induction vs generalizing off with
  | nil => simp [encParts]
  | cons v vs ih =>
    simp [Val.allStatic] at h
    simp [encParts, h.1, ih _ h.2]

theorem encTuple_length (vs : List Val) :
    (encTuple vs).length = headLen vs + (encParts vs (headLen vs)).2.length := by
  simp [encTuple, encParts_fst_length]

theorem length_encBytes (b : Bytes) : (encBytes b).length = 32 + ceil32 b.length := by
  simp [encBytes]; have := ceil32_ge b.length; omega

theorem encParts_cons_static {v : Val} {vs : List Val} {c : Nat} (h : v.isStatic = true) :
    encParts (v :: vs) c = (enc v ++ (encParts vs c).1, (encParts vs c).2) := by
  simp [encParts, h]

theorem encParts_cons_dyn {v : Val} {vs : List Val} {c : Nat} (h : v.isStatic = false) :
    encParts (v :: vs) c =
      (word c ++ (encParts vs (c + (enc v).length)).1,
       enc v ++ (encParts vs (c + (enc v).length)).2) := by
  simp [encParts, h]

/-! ## `Packer` layout against the spec

A shape's `inlineSize` is the encoded size of any value it describes if
that value is static, and 0 if it is dynamic. -/

mutual
  theorem dyn_of_desc : (s : Sh) → (v : Val) → Desc s v → s.dyn = !v.isStatic
    | .word _, .word _, _ => by simp [Sh.dyn, Val.isStatic]
    | .tuple _ ks, .tuple vs, h => by
      rw [Desc] at h
      simp only [Sh.dyn, Val.isStatic]
      exact anyDyn_of_descL ks vs h.2
    | .array _ _, .array _, _ => by simp [Sh.dyn, Val.isStatic]
    | .buffer _ _ _, .call _ _, _ => by simp [Sh.dyn, Val.isStatic]
    | .buffer _ _ _, .bytes _, _ => by simp [Sh.dyn, Val.isStatic]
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

  theorem anyDyn_of_descL : (ks : List Sh) → (vs : List Val) → DescL ks vs →
      anyDyn ks = !Val.allStatic vs
    | [], [], _ => by simp [anyDyn, Val.allStatic]
    | k :: ks, v :: vs, h => by
      rw [DescL] at h
      simp only [anyDyn, Val.allStatic, dyn_of_desc k v h.1, anyDyn_of_descL ks vs h.2]
      cases v.isStatic <;> simp
    | [], _ :: _, h | _ :: _, [], h => by simp [DescL] at h
  termination_by ks vs => (sizeOf ks, sizeOf vs)
end

mutual
  theorem size_of_desc : (s : Sh) → (v : Val) → Desc s v → v.isStatic = true →
      s.headWords * 32 = (enc v).length
    | .word _, .word w, h, _ => by simp [Desc] at h; simp [Sh.headWords, enc, h]
    | .tuple _ ks, .tuple vs, h, hs => by
      rw [Desc] at h
      simp only [Val.isStatic] at hs
      simp only [Sh.headWords, enc_tuple]
      rw [show encTuple vs = (encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2 from rfl,
        List.length_append, encParts_fst_length, encParts_snd_nil vs _ hs]
      simp only [List.length_nil, Nat.add_zero]
      exact sumHead_of_descL ks vs h.2
    | .array _ _, .array _, _, hs | .buffer _ _ _, .call _ _, _, hs
    | .buffer _ _ _, .bytes _, _, hs => by simp [Val.isStatic] at hs
    | .word _, .tuple _, h, _ | .word _, .array _, h, _ | .word _, .bytes _, h, _
    | .word _, .call _ _, h, _ => by simp [Desc] at h
    | .tuple _ _, .word _, h, _ | .tuple _ _, .array _, h, _ | .tuple _ _, .bytes _, h, _
    | .tuple _ _, .call _ _, h, _ => by simp [Desc] at h
    | .array _ _, .word _, h, _ | .array _ _, .tuple _, h, _ | .array _ _, .bytes _, h, _
    | .array _ _, .call _ _, h, _ => by simp [Desc] at h
    | .buffer _ _ ks, .word _, h, _ | .buffer _ _ ks, .tuple _, h, _
    | .buffer _ _ ks, .array _, h, _ => by
      rcases ks with _ | ⟨k, _ | ⟨_, _⟩⟩
      · simp [Desc] at h
      · cases k <;> simp [Desc] at h
      · simp [Desc] at h
  termination_by s v => (sizeOf s, sizeOf v)

  /-- `sumHead` (Packer's `headWords` of a tuple) is the spec's `headLen`. -/
  theorem sumHead_of_descL : (ks : List Sh) → (vs : List Val) → DescL ks vs →
      sumHead ks * 32 = headLen vs
    | [], [], _ => by simp [sumHead, headLen]
    | k :: ks, v :: vs, h => by
      rw [DescL] at h
      have ih := sumHead_of_descL ks vs h.2
      have hd := dyn_of_desc k v h.1
      simp only [sumHead, headLen, Nat.add_mul]
      cases hv : v.isStatic
      · simp [hv] at hd; simp [hd]; omega
      · simp [hv] at hd; simp [hd, size_of_desc k v h.1 hv]; omega
    | [], _ :: _, h | _ :: _, [], h => by simp [DescL] at h
  termination_by ks vs => (sizeOf ks, sizeOf vs)
end

end DecoderFaithfulness.Scan
