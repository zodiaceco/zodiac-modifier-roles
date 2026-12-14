import ConditionPacking.Pack

/-! # Reading fields of packed entries -/

namespace ConditionPacking
open DecoderFaithfulness DecoderFaithfulness.Scan

theorem At_prefix {buf : Bytes} (junk : Bytes) {p : Nat} {e : Bytes} (h : At buf p e) :
    At (buf ++ junk) p e := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by simp only [List.length_append]; omega⟩
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp only [List.length_drop]; omega), h1]

/-- An entry of at most 32 bytes at `p`: `mload(p)` starts with it. -/
theorem mload_entry {mem : Bytes} {p : Nat} {e : Bytes} (h : At mem p e) (hl : e.length ≤ 32) :
    ∃ rest : Bytes, rest.length = 32 - e.length ∧ mload mem p = wordVal (e ++ rest) := by
  refine ⟨(((mem.drop p) ++ zeros 32).take 32).drop e.length, by simp, ?_⟩
  unfold mload
  congr 1
  conv => lhs; rw [← List.take_append_drop e.length (((mem.drop p) ++ zeros 32).take 32)]
  congr 1
  rw [List.take_take, Nat.min_eq_left hl, List.take_append_of_le_length (by have := h.2; simp; omega)]
  exact h.1

/-- A field `b` after `a` in an entry `a ++ b ++ c` at `p`. -/
theorem cut_field {mem : Bytes} {p : Nat} {a b c : Bytes} (h : At mem p (a ++ b ++ c))
    (hl : a.length + b.length + c.length ≤ 32) :
    cut (mload mem p) (32 - a.length - b.length) b.length = wordVal b := by
  obtain ⟨rest, hr, hm⟩ := mload_entry h (by simp; omega)
  rw [hm, show a ++ b ++ c ++ rest = a ++ b ++ (c ++ rest) by simp]
  have : 32 - a.length - b.length = (c ++ rest).length := by simp at hr ⊢; omega
  rw [this]
  exact cut_eq a b (c ++ rest)

/-- The first byte. -/
theorem byte0 {mem : Bytes} {p : Nat} {x : Nat} {c : Bytes} (h : At mem p (b1 x ++ c))
    (hl : c.length ≤ 31) (hx : x < 256) : mload mem p / 2 ^ 248 = x := by
  obtain ⟨rest, hr, hm⟩ := mload_entry h (by simp [b1]; omega)
  rw [hm, show b1 x ++ c ++ rest = b1 x ++ (c ++ rest) by simp, wordVal_append]
  have hc := wordVal_lt (c ++ rest)
  have hlen : (c ++ rest).length = 31 := by simp [b1] at hr ⊢; omega
  rw [hlen] at hc ⊢
  rw [show (2 : Nat) ^ 248 = 256 ^ 31 by decide, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt hc, Nat.zero_add]
  exact wordVal_natBE 1 x (by simpa using hx)

theorem cut_byte0 {mem : Bytes} {p : Nat} {x : Nat} {c : Bytes} (h : At mem p (b1 x ++ c))
    (hl : c.length ≤ 31) (hx : x < 256) : cut (mload mem p) 31 1 = x := by
  have := cut_field (a := []) (b := b1 x) (c := c) (by simpa using h) (by simp [b1]; omega)
  simp [b1] at this
  rw [this]; exact wordVal_natBE 1 x (by simpa using hx)

theorem wordVal_b2 {n : Nat} (h : n < 2 ^ 16) : wordVal (b2 n) = n :=
  wordVal_natBE 2 n (by simpa using h)

/-! ## Fixed-stride sections -/

theorem At_append_left {x y : Bytes} {p : Nat} {e : Bytes} (h : At x p e) : At (x ++ y) p e :=
  At_prefix y h

theorem At_append_right (x : Bytes) {y : Bytes} {p : Nat} {e : Bytes} (h : At y p e) :
    At (x ++ y) (x.length + p) e := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by simp only [List.length_append]; omega⟩
  have : (x ++ y).drop (x.length + p) = y.drop p := by simp [List.drop_append]
  rw [this]; exact h1

theorem length_flatMap_range (f : Nat → Bytes) (s : Nat) (hf : ∀ j, (f j).length = s) (n : Nat) :
    ((List.range n).flatMap f).length = s * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, Nat.mul_succ]

theorem At_flatMap (f : Nat → Bytes) (s : Nat) (hf : ∀ j, (f j).length = s) :
    ∀ n i, i < n → At ((List.range n).flatMap f) (s * i) (f i) := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hi
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i < n
    · exact At_append_left (ih i h)
    · have : i = n := by omega
      subst this
      have h0 : At (f i) 0 (f i) := ⟨by simp, by simp⟩
      have := At_append_right ((List.range i).flatMap f) h0
      rw [length_flatMap_range f s hf i] at this
      simpa using this

end ConditionPacking
