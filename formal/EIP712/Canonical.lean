import EIP712.Shape
import EIP712.Lib

/-!
# The library on canonical calldata

`evaluator-next` only lets canonical calldata through (`strict_reading`):
for `signTypedMessage` under any selector that is
`sel ++ encTuple [bytes domain, bytes message, types]` with the arguments in
the standard ABI encoding. This file computes what `SignTypedMessageLib`'s
hand-written fallback decodes from such calldata (`fallback_canonical`):
exactly the contents of the two `bytes` arguments, and the type nodes of the
`types` array (`typesOf`).
-/

namespace EIP712
open DecoderFaithfulness

/-- A `TypeNodeFlat` element as an ABI value: `(uint256 parent, uint8
    encoding, bytes32 typeHash)`, three words. -/
def tnfOf : Val → TNF
  | .tuple [.word a, .word b, .word c] => ⟨wordVal a, wordVal b, c⟩
  | _ => default

/-- The type nodes of a `types` array value. -/
def typesOf (ts : List Val) : List TNF := ts.map tnfOf

/-- A `TypeNodeFlat` value: three 32-byte words. -/
def IsTNF : Val → Prop
  | .tuple [.word a, .word b, .word c] => a.length = 32 ∧ b.length = 32 ∧ c.length = 32
  | _ => False

/-- The calldata of `signTypedMessage(domain, message, types)` (under the
    selector `sel`), in the standard ABI encoding. -/
def signCall (sel : Bytes) (ds ms ts : List Val) : Bytes :=
  sel ++ encTuple [.call [] ds, .call [] ms, .array ts]

theorem At_self' (bs : Bytes) : At bs 0 bs := by simp [At]

theorem At_shift {data : Bytes} {l : Nat} {a b : Bytes} (h : At data l (a ++ b)) :
    At data (l + a.length) b := (At_append.mp h).2

theorem At_left {data : Bytes} {l : Nat} {a b : Bytes} (h : At data l (a ++ b)) : At data l a :=
  (At_append.mp h).1

theorem enc_isStatic_false_call (pre : Bytes) (args : List Val) :
    (Val.call pre args).isStatic = false := rfl

/-- Three dynamic arguments: three offset words, then the three encodings. -/
theorem encTuple3 (A B C : Val) (hA : A.isStatic = false) (hB : B.isStatic = false)
    (hC : C.isStatic = false) :
    encTuple [A, B, C] = word 96 ++ (word (96 + (enc A).length) ++
      (word (96 + (enc A).length + (enc B).length) ++ (enc A ++ (enc B ++ enc C)))) := by
  simp [encTuple, headLen, encParts, hA, hB, hC, List.append_assoc]

theorem tnf_isStatic {v : Val} (h : IsTNF v) : v.isStatic = true := by
  match v, h with
  | .tuple [.word _, .word _, .word _], _ => rfl

theorem tnf_enc {v : Val} (h : IsTNF v) : ∃ a b c, v = .tuple [.word a, .word b, .word c] ∧
    a.length = 32 ∧ b.length = 32 ∧ c.length = 32 ∧ enc v = a ++ b ++ c := by
  match v, h with
  | .tuple [.word a, .word b, .word c], h =>
    exact ⟨a, b, c, rfl, h.1, h.2.1, h.2.2, by
      simp [enc, headLen, encParts, Val.isStatic, Val.allStatic, List.append_assoc]⟩

theorem allStatic_tnf : ∀ (ts : List Val), (∀ t ∈ ts, IsTNF t) → Val.allStatic ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Val.allStatic, Bool.and_eq_true]
    exact ⟨tnf_isStatic (h t (by simp)), allStatic_tnf ts (fun x hx => h x (by simp [hx]))⟩

/-- The heads of static values: their encodings, one after the other. -/
theorem encParts_static : ∀ (ts : List Val) (c : Nat), Val.allStatic ts = true →
    (encParts ts c).1 = (ts.map enc).flatten
  | [], _, _ => by simp [encParts]
  | t :: ts, c, h => by
    simp only [Val.allStatic, Bool.and_eq_true] at h
    simp [encParts, h.1, encParts_static ts c h.2]

theorem encTuple_tnf (ts : List Val) (h : ∀ t ∈ ts, IsTNF t) :
    encTuple ts = (ts.map enc).flatten := by
  have hs := allStatic_tnf ts h
  simp [encTuple, encParts_snd_nil ts _ hs, encParts_static ts _ hs]

theorem flatten_96 : ∀ (ts : List Val), (∀ t ∈ ts, IsTNF t) →
    ((ts.map enc).flatten).length = 96 * ts.length
  | [], _ => by simp
  | t :: ts, h => by
    obtain ⟨a, b, c, _, ha, hb, hc, he⟩ := tnf_enc (h t (by simp))
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, he, ha, hb,
      hc]
    rw [flatten_96 ts (fun x hx => h x (by simp [hx]))]; omega

theorem load_At {data : Bytes} {p : Nat} {a rest : Bytes} (ha : a.length = 32)
    (h : At data p (a ++ rest)) : load data p = wordVal a := by
  have h1 := At_left h
  unfold load
  rw [List.take_append_of_le_length (by have := h1.bound; simp; omega)]
  have := take_of_At h1
  rw [ha] at this
  rw [this]

theorem take_At {data : Bytes} {p : Nat} {a rest : Bytes} (h : At data p (a ++ rest)) :
    (data.drop p).take a.length = a := take_of_At (At_left h)

/-- Element `i` of a static `types` array whose elements start at `off`. -/
theorem element_At {data : Bytes} : ∀ (ts : List Val) (off i : Nat) (hi : i < ts.length),
    (∀ t ∈ ts, IsTNF t) → At data off ((ts.map enc).flatten) → At data (off + 96 * i) (enc ts[i])
  | [], _, _, hi, _, _ => by simp at hi
  | t :: ts, off, 0, _, _, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    simpa using At_left h
  | t :: ts, off, i + 1, hi, ht, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    have h2 := At_shift h
    obtain ⟨a, b, c, _, ha, hb, hc, he⟩ := tnf_enc (ht t (by simp))
    have hlen : (enc t).length = 96 := by rw [he]; simp [ha, hb, hc]
    rw [hlen] at h2
    have := element_At ts (off + 96) i (by simpa using hi) (fun x hx => ht x (by simp [hx])) h2
    simpa [show off + 96 + 96 * i = off + 96 * (i + 1) by rw [Nat.mul_succ]; omega] using this

theorem typesAt_canonical {data : Bytes} {off : Nat} (ts : List Val) (hts : ∀ t ∈ ts, IsTNF t)
    (h : At data off ((ts.map enc).flatten)) : typesAt data off ts.length = typesOf ts := by
  unfold typesAt typesOf
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < ts.length := by simpa using h1
  have hat := element_At ts off i hi hts h
  obtain ⟨a, b, c, he, ha, hb, hc, hen⟩ := tnf_enc (hts ts[i] (List.getElem_mem hi))
  rw [hen] at hat
  rw [he]
  simp only [tnfOf]
  have h0 : load data (off + 96 * i) = wordVal a := load_At ha (by simpa [List.append_assoc] using hat)
  have hat1 := At_shift (show At data (off + 96 * i) (a ++ (b ++ c)) by simpa [List.append_assoc] using hat)
  have h1 : load data (off + 96 * i + 0x20) = wordVal b := by
    rw [ha] at hat1; exact load_At hb hat1
  have hat2 := At_shift hat1
  rw [hb, ha] at hat2
  have h2 : (data.drop (off + 96 * i + 0x40)).take 32 = c := by
    have := take_of_At hat2; rw [hc] at this; rw [show off + 96 * i + 0x40 = off + 96 * i + 32 + 32 by omega]; exact this
  rw [show 0x60 * i = 96 * i from rfl, h0, h1, h2]

/-- **What the fallback decodes from canonical calldata**: exactly the
    contents of the `domain` and `message` arguments (`encTuple` of their
    members) and the type nodes of `types`. -/
theorem fallback_canonical (sel : Bytes) (ds ms ts : List Val) (hsel : sel.length = 4)
    (hts : ∀ t ∈ ts, IsTNF t) (hlen : (signCall sel ds ms ts).length < 2 ^ 200) :
    fallbackArgs (signCall sel ds ms ts) =
      some ((132, (encTuple ds).length),
        (132 + (enc (.call [] ds)).length, (encTuple ms).length), typesOf ts) ∧
    argBytes (signCall sel ds ms ts) 132 (encTuple ds).length = encTuple ds ∧
    argBytes (signCall sel ds ms ts) (132 + (enc (.call [] ds)).length) (encTuple ms).length =
      encTuple ms := by
  have hsplit := encTuple3 (.call [] ds) (.call [] ms) (.array ts) rfl rfl rfl
  generalize hcd : signCall sel ds ms ts = cd at hlen ⊢
  have hcd' : cd = sel ++ encTuple [.call [] ds, .call [] ms, .array ts] := by
    rw [← hcd]; unfold signCall; rfl
  rw [hsplit] at hcd'
  generalize hA : enc (Val.call [] ds) = eA at hcd' ⊢
  generalize hB : enc (Val.call [] ms) = eB at hcd'
  generalize hC : enc (Val.array ts) = eC at hcd'
  have hA' : eA = word (encTuple ds).length ++ (encTuple ds ++
      zeros (ceil32 (encTuple ds).length - (encTuple ds).length)) := by
    rw [← hA, enc_call]; simp [encBytes, List.append_assoc]
  have hB' : eB = word (encTuple ms).length ++ (encTuple ms ++
      zeros (ceil32 (encTuple ms).length - (encTuple ms).length)) := by
    rw [← hB, enc_call]; simp [encBytes, List.append_assoc]
  have hC' : eC = word ts.length ++ (ts.map enc).flatten := by
    rw [← hC, enc_array, encTuple_tnf ts hts]
  have hflat := flatten_96 ts hts
  have hc32 := ceil32_ge (encTuple ds).length
  have hc32' := ceil32_ge (encTuple ms).length
  have hlA : eA.length = 32 + ceil32 (encTuple ds).length := by rw [hA']; simp; omega
  have hlB : eB.length = 32 + ceil32 (encTuple ms).length := by rw [hB']; simp; omega
  have hlC : eC.length = 32 + 96 * ts.length := by rw [hC']; simp [hflat]
  have hcdl : cd.length = 4 + 96 + eA.length + eB.length + eC.length := by
    rw [hcd']; simp [hsel]; omega
  have hat := At_self' cd
  rw [hcd'] at hat
  -- the three head words
  have at0 := At_shift hat
  rw [hsel] at at0
  have at1 := At_shift at0
  have at2 := At_shift at1
  have atA := At_shift at2
  have atB := At_shift atA
  have atC := At_shift atB
  simp only [length_word] at at1 at2 atA atB atC
  have hpow : ∀ n, n ≤ cd.length → n < 2 ^ 256 := fun n hn => by
    have : (2 : Nat) ^ 200 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  rw [← hcd'] at at0 at1 at2 atA atB atC
  have l0 : load cd 4 = 96 := by
    rw [load_At (length_word 96) at0, wordVal_word 96 (hpow _ (by omega))]
  have l1 : load cd 36 = 96 + eA.length := by
    rw [show (36 : Nat) = 4 + 32 by rfl, load_At (length_word _) at1,
      wordVal_word (96 + eA.length) (hpow _ (by omega))]
  have l2 : load cd 68 = 96 + eA.length + eB.length := by
    rw [show (68 : Nat) = 4 + 32 + 32 by rfl, load_At (length_word _) at2,
      wordVal_word (96 + eA.length + eB.length) (hpow _ (by omega))]
  simp only [Nat.zero_add] at at0 at1 at2 atA atB atC
  have atA' := atA
  rw [hA'] at atA'
  try simp only [List.append_assoc] at atA'
  have atX := At_left (At_shift atA')
  try simp only [length_word] at atX
  have hXb : (encTuple ds).length ≤ cd.length := by have := atX.bound; omega
  have lA : load cd (96 + 4) = (encTuple ds).length := by
    rw [show 96 + 4 = 4 + 32 + 32 + 32 by rfl, load_At (length_word _) atA',
      wordVal_word (encTuple ds).length (hpow _ hXb)]
  have atB' := atB
  rw [hB'] at atB'
  try simp only [List.append_assoc] at atB'
  have atY := At_left (At_shift atB')
  try simp only [length_word] at atY
  have hYb : (encTuple ms).length ≤ cd.length := by have := atY.bound; omega
  have lB : load cd (96 + eA.length + 4) = (encTuple ms).length := by
    rw [show 96 + eA.length + 4 = 4 + 32 + 32 + 32 + eA.length by omega,
      load_At (length_word _) atB', wordVal_word (encTuple ms).length (hpow _ hYb)]
  have atC' := atC
  rw [hC'] at atC'
  try simp only [List.append_assoc] at atC'
  have hTb : ts.length ≤ cd.length := by omega
  have lC : load cd (96 + eA.length + eB.length + 4) = ts.length := by
    rw [show 96 + eA.length + eB.length + 4 = 4 + 32 + 32 + 32 + eA.length + eB.length by omega,
      load_At (length_word _) atC', wordVal_word ts.length (hpow _ hTb)]
  have atE := At_shift atC'
  try simp only [length_word] at atE
  refine ⟨?_, ?_, ?_⟩
  · unfold fallbackArgs locateArgument
    have hdiv : (cd.length - (96 + eA.length + eB.length + 0x24)) / 0x60 = ts.length := by
      rw [show cd.length - (96 + eA.length + eB.length + 0x24) = 0x60 * ts.length by omega]
      exact Nat.mul_div_cancel_left _ (by decide)
    simp only [show ¬ (cd.length < 0x64) by omega, ite_false, l0, l1, l2, lA, lB, lC,
      show ¬ (96 > cd.length - 0x24) by omega,
      show ¬ (96 + eA.length > cd.length - 0x24) by omega,
      show ¬ (96 + eA.length + eB.length > cd.length - 0x24) by omega,
      show (0x24 : Nat) = 36 by rfl,
      Nat.div_one, hdiv, gt_iff_lt, Nat.lt_irrefl]
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨⟨by omega, trivial⟩, ?_⟩
    rw [show 96 + eA.length + eB.length + 36 = 4 + 32 + 32 + 32 + eA.length + eB.length + 32
      by omega]
    exact typesAt_canonical ts hts atE
  · unfold argBytes
    have := take_of_At atX
    rwa [show 4 + 32 + 32 + 32 + 32 = 132 by rfl] at this
  · unfold argBytes
    have := take_of_At atY
    rwa [show 4 + 32 + 32 + 32 + eA.length + 32 = 132 + eA.length by omega] at this

end EIP712
