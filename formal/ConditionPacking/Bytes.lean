import DecoderFaithfulness

/-!
# Big-endian fields in a 32-byte word

The packed readers (`packed/Shape.sol`, `Rule.sol`, `Operand.sol`,
`Literal.sol`, `Unpacker.sol`) `mload` 32 bytes at an entry and cut a field
out with `shr` and `and`. `cut_eq`: cutting `m` bytes at position `k` out of
the word is the big-endian value of those `m` bytes.
-/

namespace ConditionPacking
open DecoderFaithfulness DecoderFaithfulness.Scan

def step (acc : Nat) (b : Byte) : Nat := acc * 256 + b.val

theorem foldl_step (c : Nat) (b : Bytes) :
    b.foldl step c = c * 256 ^ b.length + b.foldl step 0 := by
  induction b generalizing c with
  | nil => simp
  | cons x b ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (step c x), ih (step 0 x)]
    simp only [step, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc]
    simp [Nat.add_mul, Nat.add_assoc, Nat.mul_comm]

theorem wordVal_eq (b : Bytes) : wordVal b = b.foldl step 0 := rfl

theorem wordVal_append (a b : Bytes) :
    wordVal (a ++ b) = wordVal a * 256 ^ b.length + wordVal b := by
  rw [wordVal_eq, wordVal_eq, wordVal_eq, List.foldl_append, foldl_step]

/-- `and(shr(8 * r, w), 256^m - 1)`, as `Nat` arithmetic. -/
def cut (w r m : Nat) : Nat := w / 256 ^ r % 256 ^ m

/-- The `m` bytes `b` before `r` trailing bytes `c`, cut out of `a ++ b ++ c`. -/
theorem cut_eq (a b c : Bytes) :
    cut (wordVal (a ++ b ++ c)) c.length b.length = wordVal b := by
  unfold cut
  rw [wordVal_append, wordVal_append]
  have hc := wordVal_lt c
  have hb := wordVal_lt b
  have hp : 0 < 256 ^ c.length := Nat.pow_pos (by decide)
  rw [Nat.add_comm _ (wordVal c), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hc, Nat.zero_add,
    Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hb

/-- `natBE` reads back. -/
theorem wordVal_be (k n : Nat) (h : n < 256 ^ k) : wordVal (natBE k n) = n := wordVal_natBE k n h

@[simp] theorem length_be (k n : Nat) : (natBE k n).length = k := length_natBE k n

end ConditionPacking
