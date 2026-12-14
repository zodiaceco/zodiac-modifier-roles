import DecoderFaithfulness.Bytes

/-!
# Bytes and 32-byte words

The byte strings, words and big-endian helpers of `DecoderFaithfulness`
(`DecoderFaithfulness/Bytes.lean`), shared so that the encoder's reading and
the evaluator's (`DecoderFaithfulness.Scan`) are about the same bytes, plus
helpers only this library uses.
-/

namespace EIP712

export DecoderFaithfulness (Byte Bytes wordVal natBE word zeros ceil32 length_natBE length_word
  length_zeros wordVal_append_single wordVal_natBE wordVal_word ceil32_ge)

/-- `calldataload(p)` on `data`: the 32 bytes at `p` as a number,
    zero-filled past the end. -/
def load (data : Bytes) (p : Nat) : Nat :=
  wordVal ((data.drop p ++ zeros 32).take 32)

/-! ## Big-endian values of byte strings -/

theorem foldl_wordVal (acc : Nat) (bs : Bytes) :
    bs.foldl (fun acc b => acc * 256 + b.val) acc = acc * 256 ^ bs.length + wordVal bs := by
  induction bs generalizing acc with
  | nil => simp [wordVal]
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    have : wordVal (b :: bs) = b.val * 256 ^ bs.length + wordVal bs := by
      unfold wordVal; rw [List.foldl_cons, ih]; simp; rfl
    rw [this, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]

theorem wordVal_append (a c : Bytes) : wordVal (a ++ c) = wordVal a * 256 ^ c.length + wordVal c := by
  unfold wordVal
  rw [List.foldl_append, foldl_wordVal]
  rfl

theorem wordVal_cons (b : Byte) (bs : Bytes) :
    wordVal (b :: bs) = b.val * 256 ^ bs.length + wordVal bs := by
  have := wordVal_append [b] bs
  simpa [wordVal] using this

theorem wordVal_lt (bs : Bytes) : wordVal bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [wordVal]
  | cons b bs ih =>
    rw [wordVal_cons, List.length_cons, Nat.pow_succ]
    have hb := b.isLt
    have : (b.val + 1) * 256 ^ bs.length ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm (256 ^ bs.length)]
    omega

theorem eq_zeros_of_wordVal (bs : Bytes) (h : wordVal bs = 0) : bs = zeros bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [wordVal_cons] at h
    have hp : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    have hb : b.val = 0 := by
      rcases Nat.eq_zero_or_pos b.val with h0 | h0
      · exact h0
      · have := Nat.mul_le_mul_right (256 ^ bs.length) (show 1 ≤ b.val by omega); omega
    have : b = 0 := Fin.ext hb
    subst this
    simp only [zeros, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact ih (by omega)

theorem natBE_wordVal : ∀ (bs : Bytes), natBE bs.length (wordVal bs) = bs := by
  intro bs
  induction h : bs.length generalizing bs with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    have hne : bs ≠ [] := by intro e; subst e; simp at h
    obtain ⟨a, x, rfl⟩ := (List.eq_nil_or_concat bs).resolve_left hne
    have ha : a.length = k := by simp at h; omega
    rw [List.concat_eq_append]
    rw [wordVal_append_single, natBE]
    have hx := x.isLt
    have h1 : (wordVal a * 256 + x.val) / 256 = wordVal a := by omega
    have h2 : (wordVal a * 256 + x.val) % 256 = x.val := by omega
    rw [h1, ih a ha]
    congr 2
    exact Fin.ext h2

/-- `uint256(w) << (rest * 8)` drops the first `rest` bytes of the word `a ++ c`. -/
theorem shl_word (a c : Bytes) (ha : a.length + c.length = 32) :
    (wordVal (a ++ c) * 2 ^ (a.length * 8)) % 2 ^ 256 = wordVal c * 256 ^ a.length := by
  rw [wordVal_append]
  have h2 : (2 : Nat) ^ (a.length * 8) = 256 ^ a.length := by
    rw [Nat.mul_comm, Nat.pow_mul]
  have h256 : (2 : Nat) ^ 256 = 256 ^ c.length * 256 ^ a.length := by
    rw [← Nat.pow_add, show c.length + a.length = 32 by omega]
  rw [h2, Nat.add_mul, Nat.mul_assoc, h256, ← h256]
  have hlt : wordVal c * 256 ^ a.length < 2 ^ 256 := by
    rw [h256]
    exact Nat.mul_lt_mul_of_pos_right (wordVal_lt c) (Nat.pow_pos (by decide))
  rw [show wordVal a * 2 ^ 256 + wordVal c * 256 ^ a.length =
      wordVal c * 256 ^ a.length + 2 ^ 256 * wordVal a by
    rw [Nat.mul_comm (wordVal a)]; omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## Zero-filled reads -/

/-- The `n` bytes at `p` of `cd`, zero-filled past its end (what
    `calldatacopy` and `calldataload` see). -/
def fill (cd : Bytes) (p n : Nat) : Bytes := (cd.drop p ++ zeros n).take n

theorem length_fill (cd : Bytes) (p n : Nat) : (fill cd p n).length = n := by
  simp [fill]

theorem take_append_zeros_eq (A : Bytes) (k n : Nat) (hk : n ≤ A.length + k) :
    (A ++ zeros k).take n = (A ++ zeros n).take n := by
  rw [List.take_append, List.take_append]
  congr 1
  simp only [zeros, List.take_replicate]
  congr 1
  try omega

theorem load_eq_fill (cd : Bytes) (p : Nat) : load cd p = wordVal (fill cd p 32) := rfl

theorem fill_add (cd : Bytes) (p a b : Nat) : fill cd p (a + b) = fill cd p a ++ fill cd (p + a) b := by
  unfold fill
  rw [List.take_add, take_append_zeros_eq _ _ a (by simp only [List.length_drop]; omega),
    List.drop_append, List.drop_drop]
  congr 1
  simp only [zeros, List.drop_replicate]
  apply take_append_zeros_eq
  simp
  omega

theorem fill_of_le (cd : Bytes) (p n : Nat) (h : p + n ≤ cd.length) : fill cd p n = (cd.drop p).take n := by
  unfold fill
  rw [List.take_append_of_le_length (by simp; omega)]

end EIP712
