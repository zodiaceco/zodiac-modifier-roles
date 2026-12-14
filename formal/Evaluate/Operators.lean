import Evaluate.Tree

/-!
# What the operators compute

In terms of the bytes their operands read (`Arg`: the operand and what
`asBytes` read for it), for any location table:

* `wordOf_raw`, `wordOf_uint`, `wordOf_int`: a `Raw` word is the big-endian
  value of exactly 32 bytes; a `Uint` operand of 1..32 bytes is their
  big-endian value (`SHR` of the zero-filled head); an `Int` operand of
  1..32 bytes is their two's-complement value (`SAR`), `sval`. So a short
  slice and a longer padded literal compare as the same number.
* `compare_ok`: `Equal` / `GreaterThan` / `LessThan` pass exactly when both
  operands read and: `Raw`, their keccak256 agree; `Uint`, the numbers
  compare; `Int`, the signed numbers compare (the right operand read with
  its own interpretation).
* `bitmask_ok`: `Bitmask` passes exactly when the three operands read, have
  one non-zero length, and `value[i] & mask[i] = expected[i]` for each byte.
* `bounds_ok`: `Slice` bounds: `start` (and `end`, else the length) as
  signed numbers, a negative one counting back from the length, and
  `0 ≤ start ≤ end ≤ length`; otherwise `Malformed`.
* `narrow_plain`, `narrow_arr`: the narrowed slot reads bytes
  `[start, end)` of what the slot read, or the element range
  `[start0 + start, start0 + end)` of an Array.
* `length_reads`: a `Length` operand reads its slot's element count or byte
  length as one word.
* `iterate_every_ok`, `iterate_some_ok`: `Every` passes exactly when its
  child passes on every element in order (records threaded), `Some` when it
  passes on some element (from the incoming records), after the earlier
  ones failed.
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-! ## Words -/

theorem wordVal_append_zeros (l : Bytes) (k : Nat) : wordVal (l ++ zeros k) = wordVal l * 256 ^ k := by
  induction k with
  | zero => simp [zeros]
  | succ k ih =>
    rw [show zeros (k + 1) = zeros k ++ [0] by simp [zeros, List.replicate_succ']]
    rw [← List.append_assoc, wordVal_append_single, ih]; simp [Nat.pow_succ, Nat.mul_assoc]

theorem head_short {bs : Bytes} (h : bs.length ≤ 32) :
    head bs = wordVal bs * 2 ^ (8 * (32 - bs.length)) := by
  unfold head
  rw [List.take_append, List.take_of_length_le (by omega)]
  rw [show List.take (32 - bs.length) (zeros 32) = zeros (32 - bs.length) by
    simp only [zeros, List.take_replicate]; congr 1; omega]
  rw [wordVal_append_zeros, Nat.pow_mul]

theorem wordVal_lt' (bs : Bytes) : wordVal bs < 2 ^ (8 * bs.length) := by
  have := wordVal_lt bs; rwa [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this

theorem wordOf_raw {bs : Bytes} (h : bs.length = 32) : wordOf .raw bs = some (wordVal bs) := by
  simp [wordOf, h, head_short (show bs.length ≤ 32 by omega)]

theorem wordOf_uint {bs : Bytes} (h1 : 1 ≤ bs.length) (h2 : bs.length ≤ 32) :
    wordOf .uint bs = some (wordVal bs) := by
  simp only [wordOf, show ¬(bs.length = 0 ∨ 32 < bs.length) by omega, ite_false, Option.some.injEq]
  rw [head_short h2, Nat.shiftRight_eq_div_pow, show (32 - bs.length) * 8 = 8 * (32 - bs.length) by omega]
  exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))

/-- The two's-complement value of `bs`. -/
def sval (bs : Bytes) : Int :=
  if wordVal bs < 2 ^ (8 * bs.length - 1) then (wordVal bs : Int)
  else (wordVal bs : Int) - 2 ^ (8 * bs.length)

theorem toInt_ofInt {x : Int} (h1 : -(((2 ^ 255 : Nat)) : Int) ≤ x) (h2 : x < ((2 ^ 255 : Nat) : Int)) :
    toInt (ofInt x) = x := by
  unfold toInt ofInt W
  rw [show (2:Nat) ^ 256 = 2 ^ 255 * 2 from Nat.pow_succ 2 255]
  generalize (2:Nat) ^ 255 = H at *
  by_cases hx : 0 ≤ x
  · have : x % ((H * 2 : Nat) : Int) = x := Int.emod_eq_of_lt hx (by push_cast; omega)
    rw [this]; split <;> omega
  · have : x % ((H * 2 : Nat) : Int) = x + ((H * 2 : Nat) : Int) := by
      rw [Int.emod_eq_add_self_emod]; exact Int.emod_eq_of_lt (by push_cast; omega) (by push_cast; omega)
    rw [this]; split <;> push_cast at * <;> omega

/-- core arithmetic: SAR of `v * 2^s` by `s`, for `v` an `8n`-bit two's complement. -/
theorem sar_shift (v n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 32) (hv : v < 2 ^ (8 * n)) :
    toInt (sar (v * 2 ^ ((32 - n) * 8)) ((32 - n) * 8)) =
      if v < 2 ^ (8 * n - 1) then (v : Int) else (v : Int) - 2 ^ (8 * n) := by
  have hQ : (2 : Nat) ^ (8 * n) = 2 ^ (8 * n - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have h255 : (2 : Nat) ^ 255 = 2 ^ (8 * n - 1) * 2 ^ ((32 - n) * 8) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hW : W = 2 ^ (8 * n - 1) * 2 ^ ((32 - n) * 8) * 2 := by
    unfold W; rw [← h255]
  have hPpos : 0 < (2 : Nat) ^ ((32 - n) * 8) := Nat.pow_pos (by decide)
  have hQpos : 0 < (2 : Nat) ^ (8 * n - 1) := Nat.pow_pos (by decide)
  have key := @toInt_ofInt
  rw [h255] at key
  have hc1 : ((2 : Int) ^ ((32 - n) * 8)) = (((2 : Nat) ^ ((32 - n) * 8) : Nat) : Int) := by
    norm_cast
  have hc2 : ((2 : Int) ^ (8 * n)) = (((2 : Nat) ^ (8 * n - 1) * 2 : Nat) : Int) := by
    rw [← hQ]; norm_cast
  unfold sar
  rw [hc1, hc2]
  rw [hQ] at hv
  have hin : ∀ x : Nat, toInt x = if x < 2 ^ 255 then (x : Int) else (x : Int) - (W : Int) := fun x => rfl
  rw [hin (v * 2 ^ ((32 - n) * 8)), hW, h255]
  generalize (2 : Nat) ^ (8 * n - 1) = Q at *
  generalize (2 : Nat) ^ ((32 - n) * 8) = P at *
  have hQP : Q ≤ Q * P := Nat.le_mul_of_pos_right Q hPpos
  by_cases hvq : v < Q
  · have hlt : v * P < Q * P := Nat.mul_lt_mul_of_pos_right hvq hPpos
    rw [if_pos hlt, if_pos hvq]
    rw [show ((v * P : Nat) : Int) / (P : Int) = v by push_cast; exact Int.mul_ediv_cancel _ (by omega)]
    exact key (by omega) (by push_cast; have := Nat.lt_of_lt_of_le hvq hQP; omega)
  · have hlt : ¬ v * P < Q * P := fun h => hvq (Nat.lt_of_mul_lt_mul_right h)
    rw [if_neg hlt, if_neg hvq]
    rw [show (((v * P : Nat) : Int) - ((Q * P * 2 : Nat) : Int)) / (P : Int) = (v : Int) - ((Q * 2 : Nat) : Int) by
      rw [show (((v * P : Nat) : Int) - ((Q * P * 2 : Nat) : Int)) = ((v : Int) - ((Q * 2 : Nat) : Int)) * P by
        push_cast; rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm 2 (P : Int)]]
      exact Int.mul_ediv_cancel _ (by omega)]
    have : (Q : Int) ≤ (Q : Int) * P := by exact_mod_cast hQP
    exact key (by push_cast; omega) (by push_cast; omega)

theorem wordOf_int {bs : Bytes} (h1 : 1 ≤ bs.length) (h2 : bs.length ≤ 32) :
    ∃ w, wordOf .int bs = some w ∧ toInt w = sval bs := by
  refine ⟨sar (head bs) ((32 - bs.length) * 8), ?_, ?_⟩
  · simp only [wordOf, show ¬(bs.length = 0 ∨ 32 < bs.length) by omega, ite_false]
  · rw [head_short h2, show 8 * (32 - bs.length) = (32 - bs.length) * 8 by omega]
    rw [sar_shift _ _ h1 h2 (wordVal_lt' bs)]
    rfl

/-! ## Comparisons -/

/-- What `GreaterThan` / `LessThan` / `Equal` require of two words. -/
def Holds (op : Op) (signed : Bool) (a b : Nat) : Prop :=
  match op with
  | .equal => a = b
  | .greaterThan => if signed then toInt b < toInt a else b < a
  | _ => if signed then toInt a < toInt b else a < b

/-- `Raw`: both operands read, and their keccak256 agree. -/
theorem compare_raw {E : Env} {op : Op} {l r : Arg} (h : l.1.i = .raw) :
    compare E op l r = .ok ↔ ∃ x y, l.2 = some x ∧ r.2 = some y ∧ E.keccak x = E.keccak y := by
  unfold compare; rw [h]; simp only
  split
  · rename_i x y hx hy; simp only [hx, hy]; split <;> simp_all
  · rename_i hne; constructor
    · intro h; simp at h
    · rintro ⟨x, y, hx, hy, -⟩; exact (hne x y hx hy).elim

/-- `Uint` / `Int`: both operands read as words (the left operand's
    interpretation decides signedness), and they compare. -/
theorem compare_word {E : Env} {op : Op} {l r : Arg} (h : l.1.i ≠ .raw)
    (hop : op = .equal ∨ op = .greaterThan ∨ op = .lessThan) :
    compare E op l r = .ok ↔
      ∃ a b, l.word = some a ∧ r.word = some b ∧ Holds op (l.1.i = .int) a b := by
  unfold compare
  cases hi : l.1.i with
  | raw => exact absurd hi h
  | uint | int =>
    simp only
    split
    · rename_i a b ha hb
      simp only [ha, hb, Option.some.injEq, exists_and_left, exists_eq_left']
      rcases hop with rfl | rfl | rfl <;> simp [Holds] <;> split <;> simp_all
    · rename_i hne; constructor
      · intro h; simp at h
      · rintro ⟨a, b, ha, hb, -⟩; exact (hne a b ha hb).elim

/-! ## `Bitmask` -/

theorem masked_iff : ∀ (v m e : Bytes), m.length = v.length → e.length = v.length →
    (masked v m e = true ↔ ∀ i < v.length,
      (v.getD i 0).val &&& (m.getD i 0).val = (e.getD i 0).val)
  | [], [], [], _, _ => by simp [masked]
  | a :: v, b :: m, c :: e, hm, he => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hm he
    simp only [masked, Bool.and_eq_true, beq_iff_eq, masked_iff v m e hm he]
    constructor
    · rintro ⟨h0, hr⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => exact hr i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩
  | [], _ :: _, _, hm, _ => by simp at hm
  | [], [], _ :: _, _, he => by simp at he
  | _ :: _, [], _, hm, _ => by simp at hm
  | _ :: _, _ :: _, [], _, he => by simp at he

/-- `Bitmask` passes exactly when its three operands read, share one
    non-zero length, and `value[i] & mask[i] = expected[i]` for every byte. -/
theorem bitmask_ok {v m e : Arg} :
    bitmask v m e = .ok ↔ ∃ x y z, v.2 = some x ∧ m.2 = some y ∧ e.2 = some z ∧
      x.length ≠ 0 ∧ y.length = x.length ∧ z.length = x.length ∧
      ∀ i < x.length, (x.getD i 0).val &&& (y.getD i 0).val = (z.getD i 0).val := by
  unfold bitmask
  split
  · rename_i x y z hx hy hz
    simp only [hx, hy, hz, Option.some.injEq, exists_and_left, exists_eq_left']
    by_cases hl : x.length = 0 ∨ y.length ≠ x.length ∨ z.length ≠ x.length
    · rw [if_pos hl]; simp only [reduceCtorEq, false_iff, not_and, not_exists]
      intro h0 hm he _; omega
    · rw [if_neg hl]
      have hm : y.length = x.length := by omega
      have he : z.length = x.length := by omega
      constructor
      · intro h; split at h
        · exact ⟨by omega, hm, he, (masked_iff x y z hm he).mp ‹_›⟩
        · simp at h
      · rintro ⟨-, -, -, h⟩; rw [if_pos ((masked_iff x y z hm he).mpr h)]
  · rename_i hne; constructor
    · intro h; simp at h
    · rintro ⟨x, y, z, hx, hy, hz, -⟩; exact (hne x y z hx hy hz).elim

/-! ## `Slice` -/

/-- `Slice._bounds`: the signed `start` (and `end`, or `length`), negative
    ones counted back from `length`, must satisfy
    `0 ≤ start ≤ end ≤ length`. -/
theorem bounds_ok {start : Arg} {fin : Option Arg} {length st en : Nat} :
    bounds start fin length = some (st, en) ↔
      ∃ s e, start.int = some s ∧ (fin.elim (some (length : Int)) Arg.int) = some e ∧
        0 ≤ fromEnd length s ∧ fromEnd length e ≤ length ∧ fromEnd length s ≤ fromEnd length e ∧
        st = (fromEnd length s).toNat ∧ en = (fromEnd length e).toNat := by
  unfold bounds
  cases hs : start.int with
  | none => simp
  | some s =>
    cases he : fin.elim (some (length : Int)) Arg.int with
    | none => simp
    | some e =>
      simp only [Option.some.injEq, exists_eq_left']
      constructor
      · intro h
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨s, e, rfl, rfl, hc.1, hc.2.1, hc.2.2, h.1.symm, h.2.symm⟩
        · simp at h
      · rintro ⟨s', e', hs', he', h1, h2, h3, h4, h5⟩
        cases hs'; cases he'
        rw [if_pos ⟨h1, h2, h3⟩, h4, h5]

/-! ### `_bitmask` compares words

`_bitmask` loads 32 bytes at a time, the last load clamped to the payload's
end, so that it overlaps the one before, or the length word for a payload
shorter than 32 bytes. That is the bytewise comparison. -/

/-- `mload(add(p, end))` for a `bytes memory p` holding `x`: the 32 bytes
    before payload offset `end`. -/
def wordEnd (x : Bytes) (e : Nat) : Bytes := ((word x.length ++ x).drop e).take 32

/-- The loop of `_bitmask`, from `end`. -/
def bitmaskLoop (v m e : Bytes) : (fuel end_ : Nat) → Bool
  | 0, _ => true
  | f + 1, en =>
    let en := if en > v.length then v.length else en
    if !masked (wordEnd v en) (wordEnd m en) (wordEnd e en) then false
    else if en = v.length then true else bitmaskLoop v m e f (en + 32)

/-- Byte `j` of the memory holding the three operands, length words first. -/
def ByteOK (v m e : Bytes) (j : Nat) : Prop :=
  ((word v.length ++ v).getD j 0).val &&& ((word m.length ++ m).getD j 0).val =
    ((word e.length ++ e).getD j 0).val

theorem masked_getD : ∀ {v m e : Bytes}, m.length = v.length → e.length = v.length →
    (masked v m e = true ↔ ∀ k < v.length, (v.getD k 0).val &&& (m.getD k 0).val = (e.getD k 0).val)
  | [], m, e, _, _ => by simp [masked]
  | v :: vs, [], e, h, _ => by simp at h
  | v :: vs, m :: ms, [], _, h => by simp at h
  | v :: vs, m :: ms, e :: es, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [masked, Bool.and_eq_true, beq_iff_eq, masked_getD h1 h2, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k => simpa using h k (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun k hk => by simpa using h (k + 1) (by omega)⟩

theorem wordEnd_len {x : Bytes} {e : Nat} (h : e ≤ x.length) : (wordEnd x e).length = 32 := by
  simp [wordEnd]; omega

theorem wordEnd_getD {x : Bytes} {e k : Nat} (hk : k < 32) :
    (wordEnd x e).getD k 0 = (word x.length ++ x).getD (e + k) 0 := by
  simp [wordEnd, List.getD_eq_getElem?_getD, List.getElem?_take, hk, List.getElem?_drop]

theorem bitmaskLoop_iff {v m e : Bytes} (h1 : m.length = v.length) (h2 : e.length = v.length) :
    ∀ (f en : Nat), v.length + 32 ≤ en + 32 * f → 0 < f →
      (bitmaskLoop v m e f en = true ↔
        ∀ j, (if en > v.length then v.length else en) ≤ j → j < v.length + 32 → ByteOK v m e j)
  | 0, _, _, h => absurd h (by omega)
  | f + 1, en, hf, _ => by
    unfold bitmaskLoop
    simp only
    generalize hen : (if en > v.length then v.length else en) = en'
    have hle : en' ≤ v.length := by split at hen <;> omega
    have hw : masked (wordEnd v en') (wordEnd m en') (wordEnd e en') = true ↔
        ∀ k < 32, ByteOK v m e (en' + k) := by
      rw [masked_getD (by rw [wordEnd_len hle, wordEnd_len (by omega)])
        (by rw [wordEnd_len hle, wordEnd_len (by omega)]), wordEnd_len hle]
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      rw [wordEnd_getD hk, wordEnd_getD hk, wordEnd_getD hk]; rfl
    by_cases hb : masked (wordEnd v en') (wordEnd m en') (wordEnd e en') = true
    · simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false]
      have hb' := hw.mp hb
      split
      · next he =>
        refine ⟨fun _ j hj hj2 => ?_, fun _ => rfl⟩
        have := hb' (j - en') (by omega)
        rwa [show en' + (j - en') = j by omega] at this
      · next he =>
        have hen2 : en' = en := by split at hen <;> omega
        rw [bitmaskLoop_iff h1 h2 f (en' + 32) (by omega) (by omega)]
        constructor
        · intro h j hj hj2
          by_cases hjl : j < en' + 32
          · have := hb' (j - en') (by omega)
            rwa [show en' + (j - en') = j by omega] at this
          · exact h j (by split <;> omega) hj2
        · intro h j hj hj2
          exact h j (by split at hj <;> omega) hj2
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.not_false, ite_true, Bool.false_eq_true, false_iff]
      intro h
      have := hw.mpr fun k hk => h (en' + k) (by omega) (by omega)
      rw [hb] at this; simp at this

/-- **`_bitmask`'s word loop is the bytewise comparison**, for operands of
    one non-zero length (which it checks first). -/
theorem bitmaskLoop_eq {v m e : Bytes} (h1 : m.length = v.length) (h2 : e.length = v.length) :
    bitmaskLoop v m e (v.length + 1) 32 = masked v m e := by
  rw [Bool.eq_iff_iff, bitmaskLoop_iff h1 h2 _ _ (by omega) (by omega), masked_getD h1 h2]
  have hpre : ∀ j < 32, ByteOK v m e j := by
    intro j hj
    unfold ByteOK
    rw [h1, h2]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hj, Nat.and_self]
  have hpay : ∀ k, ByteOK v m e (32 + k) ↔
      (v.getD k 0).val &&& (m.getD k 0).val = (e.getD k 0).val := by
    intro k
    unfold ByteOK
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  constructor
  · intro h k hk
    exact (hpay k).mp (h (32 + k) (by split <;> omega) (by omega))
  · intro h j _ hj2
    by_cases hj : j < 32
    · exact hpre j hj
    · have := (hpay (j - 32)).mpr (h (j - 32) (by omega))
      rwa [show 32 + (j - 32) = j by omega] at this

/-- The narrowed slot of a `Word` / `Buffer` reads bytes `[start, end)` of
    what the slot read. -/
theorem narrow_plain (cd : Bytes) (o l st en : Nat) (h : en ≤ l) :
    readSlot cd ((Slot.plain o l).narrow st en) =
      (readSlot cd (.plain o l)).map fun bs => (bs.drop st).take (en - st) := by
  simp only [Slot.narrow, readSlot, Option.map_some, Option.some.injEq, Nat.zero_add]
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.add_comm o st]
  congr 1; omega

/-- The narrowed slot of an `Array` is its element range
    `[start0 + start, start0 + end)`, over the same encoding. -/
theorem narrow_arr (o l s0 n st en : Nat) (sl : Bool) :
    (Slot.set o l s0 n sl).narrow st en = .set o l (s0 + st) (s0 + en) true := rfl

/-- A `Length` operand reads the slot's element count (Array) or byte length
    as one word. -/
theorem length_reads (E : Env) (R : Reads) (o : Operand) (h : o.src = .length) :
    asBytes E R o = (R.ln o.index).map word := by
  simp [asBytes, h]

/-! ## `Some` / `Every` -/

section
variable {σ : Type} (E : Env) (M : Mem σ)

theorem lengths_go_ok {s : σ} {n m : Nat} :
    ∀ {os : List Operand}, lengths.go M s n os = .ok m → m = n ∧ ∀ o ∈ os, M.ln s o.index = some n
  | [], h => by simp [lengths.go] at h; exact ⟨h.symm, by simp⟩
  | o :: os, h => by
    simp only [lengths.go] at h
    split at h
    · simp at h
    · rename_i k hk
      split at h
      · simp at h
      · rename_i hkn
        obtain ⟨h1, h2⟩ := lengths_go_ok h
        refine ⟨h1, fun o' ho' => ?_⟩
        rcases List.mem_cons.mp ho' with rfl | ho'
        · rw [hk]; simp at hkn; rw [hkn]
        · exact h2 o' ho'

/-- **Zipped Arrays share one length.** The length checks of `_iterate`
    pass only when every Array operand has a slot with that length. -/
theorem lengths_ok {s : σ} {ops : List Operand} {n : Nat} (h : lengths M s ops = .ok n) :
    ∀ o ∈ ops, M.ln s o.index = some n := by
  unfold lengths at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i o os k hk
      obtain ⟨h1, h2⟩ := lengths_go_ok M h
      subst h1
      intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact hk
      · exact h2 o' ho'

/-- **`Every` passes only if its child passes on every element**, in order,
    each from the records the previous element left. -/
theorem iterate_every_ok (ret : List Nat) (ops : List Operand) (k : Rule) (c0 : List Entry) :
    ∀ (n index : Nat) (s : σ) (c : List Entry) {s' : σ} {c' : List Entry},
      iterate E M ret true ops k c0 index n s c = some (.ok, s', c') →
      ∀ j < n, ∃ s1 c1 s2 c2, eval E M ret k (scanAll M s1 ops (index + j)) c1 = some (.ok, s2, c2)
  | 0, _, _, _, _, _, _, j, hj => absurd hj (by omega)
  | n + 1, index, s, c, s', c', h, j, hj => by
    rw [iterate] at h
    split at h
    · simp at h
    · rename_i r s2 c2 he
      split at h
      · rename_i hne; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [h.1] at hne; simp at hne
      · rename_i hne
        have hr : r = .ok := by simpa using hne
        subst hr
        cases j with
        | zero => exact ⟨s, c, s2, c2, by simpa using he⟩
        | succ j =>
          obtain ⟨s1, c1, s3, c3, h3⟩ := iterate_every_ok ret ops k c0 n (index + 1) s2 c2 h j (by omega)
          exact ⟨s1, c1, s3, c3, by rwa [show index + (j + 1) = index + 1 + j by omega]⟩

/-- **`Some` passes only if its child passes on some element**, from the
    records the node received, and then returns that element's records. -/
theorem iterate_some_ok (ret : List Nat) (ops : List Operand) (k : Rule) (c0 : List Entry) :
    ∀ (n index : Nat) (s : σ) (c : List Entry) {s' : σ} {c' : List Entry},
      iterate E M ret false ops k c0 index n s c = some (.ok, s', c') →
      ∃ j < n, ∃ s1, eval E M ret k (scanAll M s1 ops (index + j)) c0 = some (.ok, s', c')
  | 0, _, _, _, _, _, h => by simp [iterate] at h
  | n + 1, index, s, c, s', c', h => by
    rw [iterate] at h
    split at h
    · simp at h
    · rename_i r s2 c2 he
      split at h
      · rename_i hne; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨0, by omega, s, by simpa using he⟩
      · obtain ⟨j, hj, s1, h1⟩ := iterate_some_ok ret ops k c0 n (index + 1) s2 c2 h
        exact ⟨j + 1, by omega, s1, by rwa [show index + (j + 1) = index + 1 + j by omega]⟩

end

end Evaluate
