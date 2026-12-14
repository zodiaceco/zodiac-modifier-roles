import EIP712.Bytes
import DecoderFaithfulness.Spec

/-!
# Solidity ABI encoding: placement lemmas

The ABI spec encoding is `DecoderFaithfulness`'s (`Spec.lean`: `Val`,
`enc`, `encTuple`, `encBytes`), the same the evaluator's theorems
(`strict_reading`, `faithful_reading`) are stated with. EIP-712 values
never use its `call` value (nested calldata). This file adds the placement
lemmas the encoder proofs use.
-/

namespace EIP712
open DecoderFaithfulness

export DecoderFaithfulness (Val encBytes enc headLen encParts encTuple enc_tuple enc_array)

/-! ## Placement -/

/-- `bs` sits in `data` at byte position `l`. -/
def At (data : Bytes) (l : Nat) (bs : Bytes) : Prop :=
  (data.drop l).take bs.length = bs ∧ l + bs.length ≤ data.length

theorem At.bound {data : Bytes} {l : Nat} {bs : Bytes} (h : At data l bs) :
    l + bs.length ≤ data.length := h.2

theorem At_append {data : Bytes} {l : Nat} {a b : Bytes} :
    At data l (a ++ b) ↔ At data l a ∧ At data (l + a.length) b := by
  unfold At
  simp only [List.length_append]
  constructor
  · rintro ⟨h1, h2⟩
    rw [List.take_add] at h1
    have hlen : ((data.drop l).take a.length).length = a.length := by
      simp; omega
    obtain ⟨ha, hb⟩ := List.append_inj h1 hlen
    refine ⟨⟨ha, by omega⟩, ?_, by omega⟩
    rw [List.drop_drop] at hb
    exact hb
  · rintro ⟨⟨ha, _⟩, hb, hb2⟩
    refine ⟨?_, by omega⟩
    rw [List.take_add, ha, List.drop_drop, hb]

/-- Reading a word that the encoding placed. -/
theorem load_of_At {data : Bytes} {l n : Nat} (h : At data l (word n)) (hn : n < 2 ^ 256) :
    load data l = n := by
  unfold load
  obtain ⟨h1, h2⟩ := h
  simp only [length_word] at h1 h2
  rw [List.take_append_of_le_length (by simp; omega), h1, wordVal_word n hn]

theorem load_of_At_append {data : Bytes} {l n : Nat} {rest : Bytes}
    (h : At data l (word n ++ rest)) (hn : n < 2 ^ 256) : load data l = n :=
  load_of_At (At_append.mp h).1 hn

theorem take_of_At {data : Bytes} {l : Nat} {bs : Bytes} (h : At data l bs) :
    (data.drop l).take bs.length = bs := h.1

/-! ## Shapes and lengths -/

theorem encParts_fst_length (vs : List Val) (off : Nat) :
    (encParts vs off).1.length = headLen vs := by
  induction vs generalizing off with
  | nil => simp [encParts, headLen]
  | cons v vs ih =>
    by_cases hs : v.isStatic
    · simp [encParts, headLen, hs, ih]
    · simp [encParts, headLen, hs, ih]

theorem encParts_snd_nil (vs : List Val) (off : Nat) (h : Val.allStatic vs = true) :
    (encParts vs off).2 = [] := by
  induction vs generalizing off with
  | nil => simp [encParts]
  | cons v vs ih =>
    simp [Val.allStatic] at h
    simp [encParts, h.1, ih _ h.2]

theorem encTuple_length_static (vs : List Val) (h : Val.allStatic vs = true) :
    (encTuple vs).length = headLen vs := by
  simp [encTuple, encParts_snd_nil vs _ h, encParts_fst_length]

theorem length_encBytes (b : Bytes) : (encBytes b).length = 32 + ceil32 b.length := by
  simp [encBytes]
  have := ceil32_ge b.length
  omega

theorem encTuple_length_ge (vs : List Val) : headLen vs ≤ (encTuple vs).length := by
  simp [encTuple, encParts_fst_length]

/-- The content of an encoded bytes value starts after its length word. -/
theorem At_content {data : Bytes} {l : Nat} {b : Bytes} (h : At data l (encBytes b)) :
    At data (l + 32) b := by
  unfold encBytes at h
  have := (At_append.mp (At_append.mp h).1).2
  simpa using this

/-- A tuple's encoding, split into HEAD and TAIL as the loop expects. -/
theorem At_encTuple {data : Bytes} {loc : Nat} {vs : List Val} (h : At data loc (encTuple vs)) :
    At data (loc + 0) (encParts vs (headLen vs)).1 ∧
    At data (loc + headLen vs) (encParts vs (headLen vs)).2 ∧
    0 + (encParts vs (headLen vs)).1.length ≤ headLen vs := by
  unfold encTuple at h
  obtain ⟨h1, h2⟩ := At_append.mp h
  rw [encParts_fst_length] at h2
  exact ⟨by simpa using h1, h2, by simp [encParts_fst_length]⟩

theorem headLen_ge_count (vs : List Val) (h : ∀ v, v ∈ vs → 32 ≤ (enc v).length) :
    32 * vs.length ≤ headLen vs := by
  induction vs with
  | nil => simp [headLen]
  | cons v vs ih =>
    simp only [headLen, List.length_cons]
    have := h v (by simp)
    have := ih (fun w hw => h w (by simp [hw]))
    split <;> omega

end EIP712
