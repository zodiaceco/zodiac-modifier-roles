import ConditionPacking.Read

/-!
# The packed buffer reads back as the condition

For every condition `Packable` describes (the shape check `Integrity`
enforces, breadth-first rules, and field widths), reading `Packer.pack`'s
buffer the way `Unpacker` and the `packed/*` libraries do gives back the
condition:

* `read_header`: the counts, the section pointers, and `HAS_FROM` (set
  exactly when some operand reads `From`, so `Unpacker` fetches the avatar
  exactly when it is needed);
* `read_shape`: each shape entry's encoding, leading bytes, `inlineSize`
  (the tree's), child count and child offset; with `packed_children`, the
  block it points to holds exactly its children;
* `read_rule`: each rule entry's operator, child count and offset (its
  children, likewise), operand count and start (exactly its operands);
* `read_operand`: each operand's source, interpretation, index, and for a
  `Literal` the bytes `LiteralLib` reads at its offset.
-/

namespace ConditionPacking
open DecoderFaithfulness DecoderFaithfulness.Scan

/-! ## Section lengths -/

theorem length_b1 (n : Nat) : (b1 n).length = 1 := by simp [b1]
theorem length_b2 (n : Nat) : (b2 n).length = 2 := by simp [b2]

theorem length_shapeEntry (ns : Array FNode) (cap : Nat → Bool) (i : Nat) :
    (shapeEntry ns cap i).length = 9 := by simp [shapeEntry, shapeEntryOf, b1, b2]

theorem length_ruleEntry (rs : Array RuleIn) (i : Nat) :
    (ruleEntry rs i).length = 8 := by simp [ruleEntry, b1, b2]

theorem length_opBytes : (os : List OpIn) → (off : Nat) → (opBytes os off).length = 3 * os.length
  | [], _ => by simp [opBytes]
  | o :: os, off => by simp [opBytes, length_opBytes os, b1, b2]; omega

theorem At_self (e : Bytes) : At e 0 e :=
  ⟨by simp only [List.drop_zero]; exact List.take_of_length_le (Nat.le_refl _), by simp⟩

/-- Literal pool size after the operands `os`. -/
def poolLen (os : List OpIn) : Nat := (litPool os).length

/-- Operand `k` of `os` sits at `3 k`, with the literal offset of everything before it. -/
theorem At_opBytes : (os : List OpIn) → (off k : Nat) → (hk : k < os.length) →
    At (opBytes os off) (3 * k)
      (b1 (os[k].src * 16 + os[k].interp) ++ b2 (iof os[k] (off + poolLen (os.take k))))
  | o :: os, off, 0, _ => by
    simp only [opBytes, List.getElem_cons_zero, List.take_zero, poolLen, litPool, List.length_nil,
      Nat.add_zero, Nat.mul_zero]
    exact At_append_left (At_self _)
  | o :: os, off, k + 1, hk => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    have ih := At_opBytes os (off + if o.src = 3 then 2 + o.lit.length else 0) k hk
    have hlen : (b1 (o.src * 16 + o.interp) ++ b2 (iof o off)).length = 3 := by simp [b1, b2]
    have := At_append_right (b1 (o.src * 16 + o.interp) ++ b2 (iof o off)) ih
    rw [hlen] at this
    simp only [opBytes, List.getElem_cons_succ, List.take_succ_cons]
    rw [show 3 * (k + 1) = 3 + 3 * k by omega, List.append_assoc]
    have hp : off + (if o.src = 3 then 2 + o.lit.length else 0) + poolLen (os.take k) =
        off + poolLen (o :: os.take k) := by
      simp only [poolLen, litPool, List.length_append]
      split <;> simp [b2] <;> omega
    rw [hp] at this
    simpa [List.append_assoc] using this

/-- A `Literal` operand's entry in the pool, at the pool size before it. -/
theorem At_litPool : (os : List OpIn) → (k : Nat) → (hk : k < os.length) → os[k].src = 3 →
    At (litPool os) (poolLen (os.take k)) (b2 os[k].lit.length ++ os[k].lit)
  | o :: os, 0, _, h => by
    simp only [List.getElem_cons_zero] at h
    simp only [litPool, h, ite_true, List.getElem_cons_zero, List.take_zero, poolLen, List.length_nil]
    exact At_append_left (At_self _)
  | o :: os, k + 1, hk, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    simp only [List.getElem_cons_succ] at h ⊢
    have := At_append_right (if o.src = 3 then b2 o.lit.length ++ o.lit else []) (At_litPool os k hk h)
    simp only [litPool, poolLen, List.take_succ_cons, List.length_append] at this ⊢
    exact this

/-! ## Hypotheses -/

/-- The field widths `Packer` relies on. `Integrity` checks the counts
    (`<= type(uint16).max` shapes, rules and operands; `<= type(uint8).max`
    operands per rule), literal lengths and offsets (`_rule`), and the enum
    ranges (ABI decoding of `pack`'s argument); `headWords` is at most the
    number of shapes. -/
structure Packable (ns : Array FNode) (rs : Array RuleIn) :
    Prop where
  shapes : shapesOK ns
  rulesBfs : bfsOK (ruleNodes rs)
  nShapes : ns.size < 2 ^ 16
  nRules : rs.size < 2 ^ 16
  nOps : (allOps rs.toList).length < 2 ^ 16
  lead : ∀ i < ns.size, ns[i]!.lead < 2 ^ 16
  headWords : ∀ i < ns.size, (build ns i).headWords < 2 ^ 16
  op : ∀ r < rs.size, rs[r]!.op < 256
  opsPerRule : ∀ r < rs.size, rs[r]!.ops.length < 256
  src : ∀ o ∈ allOps rs.toList, o.src < 16
  interp : ∀ o ∈ allOps rs.toList, o.interp < 16
  index : ∀ o ∈ allOps rs.toList, o.index < 2 ^ 16
  litLen : ∀ o ∈ allOps rs.toList, o.src = 3 → o.lit.length < 2 ^ 16
  /-- Each literal's offset in the pool fits a `uint16` (what `_rule`'s
      `literalOffset` check enforces). -/
  pool : ∀ k (hk : k < (allOps rs.toList).length), (allOps rs.toList)[k].src = 3 →
    poolLen ((allOps rs.toList).take k) < 2 ^ 16

/-! ## The buffer, section by section -/

section
variable (ns : Array FNode) (rs : Array RuleIn)


def hdr : Bytes :=
  b1 1 ++ b2 ns.size ++ b2 rs.size ++ b2 (allOps rs.toList).length ++ b1 (hdrFlags rs.toList)

def secShapes : Bytes := (List.range ns.size).flatMap (shapeEntry ns (captured (allOps rs.toList)))
def secRules : Bytes := (List.range rs.size).flatMap (ruleEntry rs)

theorem packBuf_eq : packBuf ns rs =
    hdr ns rs ++ (secShapes ns rs ++ (secRules rs ++
      (opBytes (allOps rs.toList) 0 ++ litPool (allOps rs.toList)))) := by
  simp [packBuf, hdr, secShapes, secRules, List.append_assoc]

theorem length_hdr : (hdr ns rs).length = 8 := by simp [hdr, b1, b2]
theorem length_secShapes : (secShapes ns rs).length = 9 * ns.size :=
  length_flatMap_range _ 9 (length_shapeEntry ns _) _
theorem length_secRules : (secRules rs).length = 8 * rs.size :=
  length_flatMap_range _ 8 (length_ruleEntry rs) _
end

/-- The first `m` bytes of the word. -/
theorem head_of_word {mem : Bytes} {p : Nat} {x c : Bytes} (h : At mem p (x ++ c))
    (hl : x.length + c.length ≤ 32) : mload mem p / 256 ^ (32 - x.length) = wordVal x := by
  obtain ⟨rest, hr, hm⟩ := mload_entry h (by simp; omega)
  rw [hm, show x ++ c ++ rest = x ++ (c ++ rest) by simp, wordVal_append]
  have hc := wordVal_lt (c ++ rest)
  have hlen : (c ++ rest).length = 32 - x.length := by simp at hr ⊢; omega
  rw [hlen] at hc ⊢
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hc,
    Nat.zero_add]

theorem hdrFlags_lt (rs : List RuleIn) : hdrFlags rs < 256 := by
  unfold hdrFlags; simp only
  split <;> split <;> split <;> split <;> split <;> omega

theorem wordVal_b1 {n : Nat} (h : n < 256) : wordVal (b1 n) = n := wordVal_natBE 1 n (by simpa using h)

section
variable {ns : Array FNode} {rs : Array RuleIn} (junk : Bytes)

local notation "MEM" => packBuf ns rs ++ junk

/-- **Header.** -/
theorem read_header (hp : Packable ns rs) :
    hdrVersion MEM = 1 ∧ hdrShapes MEM = ns.size ∧ hdrRules MEM = rs.size ∧
    hdrOperands MEM = (allOps rs.toList).length ∧
    (hdrHasFrom MEM = true ↔ ∃ o ∈ allOps rs.toList, o.src = 4) ∧
    rulesPtr MEM = 8 + 9 * ns.size ∧ operandsPtr MEM = 8 + 9 * ns.size + 8 * rs.size ∧
    literalsPtr MEM = 8 + 9 * ns.size + 8 * rs.size + 3 * (allOps rs.toList).length := by
  have hat : At MEM 0 (hdr ns rs) := by
    rw [packBuf_eq]; exact At_prefix junk (At_append_left (At_self _))
  have hfl : hdrFlags rs.toList < 256 := hdrFlags_lt rs.toList
  have hv : hdrVersion MEM = 1 := by
    unfold hdrVersion
    exact byte0 (c := b2 ns.size ++ b2 rs.size ++ b2 (allOps rs.toList).length ++
      b1 (hdrFlags rs.toList)) (by simpa [hdr, List.append_assoc] using hat) (by simp [b1, b2])
      (by decide)
  have hs : hdrShapes MEM = ns.size := by
    have := cut_field (a := b1 1) (b := b2 ns.size)
      (c := b2 rs.size ++ b2 (allOps rs.toList).length ++ b1 (hdrFlags rs.toList))
      (by simpa [hdr, List.append_assoc] using hat) (by simp [b1, b2])
    simp only [length_b1, length_b2] at this
    unfold hdrShapes; rw [this, wordVal_b2 hp.nShapes]
  have hr : hdrRules MEM = rs.size := by
    have := cut_field (a := b1 1 ++ b2 ns.size) (b := b2 rs.size)
      (c := b2 (allOps rs.toList).length ++ b1 (hdrFlags rs.toList))
      (by simpa [hdr, List.append_assoc] using hat) (by simp [b1, b2])
    simp only [List.length_append, length_b1, length_b2] at this
    unfold hdrRules; rw [this, wordVal_b2 hp.nRules]
  have ho : hdrOperands MEM = (allOps rs.toList).length := by
    have := cut_field (a := b1 1 ++ b2 ns.size ++ b2 rs.size) (b := b2 (allOps rs.toList).length)
      (c := b1 (hdrFlags rs.toList))
      (by simpa [hdr, List.append_assoc] using hat) (by simp [b1, b2])
    simp only [List.length_append, length_b1, length_b2] at this
    unfold hdrOperands; rw [this, wordVal_b2 hp.nOps]
  have hf : cut (mload MEM 0) 24 1 = hdrFlags rs.toList := by
    have := cut_field (a := b1 1 ++ b2 ns.size ++ b2 rs.size ++ b2 (allOps rs.toList).length)
      (b := b1 (hdrFlags rs.toList)) (c := [])
      (by simpa [hdr, List.append_assoc] using hat) (by simp [b1, b2])
    simp only [List.length_append, length_b1, length_b2] at this
    rw [this, wordVal_b1 hfl]
  refine ⟨hv, hs, hr, ho, ?_, ?_, ?_, ?_⟩
  · have e : hdrFlags rs.toList % 2 = if (allOps rs.toList).any (·.src = 4) then 1 else 0 := by
      unfold hdrFlags; simp only; split <;> omega
    simp only [hdrHasFrom, hf, e, decide_eq_true_eq]
    split
    · next h => simp only [List.any_eq_true, decide_eq_true_eq] at h; simpa using h
    · next h =>
      simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at h
      constructor
      · intro e; omega
      · rintro ⟨o, ho, e⟩; exact absurd e (h o ho)
  · simp [rulesPtr, shapesPtr, hs]
  · simp [operandsPtr, rulesPtr, shapesPtr, hs, hr]
  · simp [literalsPtr, operandsPtr, rulesPtr, shapesPtr, hs, hr, ho]

/-- **Shapes.** Entry `i` reads back the shape: its encoding, leading bytes,
    the `inlineSize` of its subtree, whether it is captured and whether a
    node below it is (`Sh.innerCap`), and a child block that is exactly its
    children (`packed_children`). -/
theorem read_shape (hp : Packable ns rs) (i : Nat) (hi : i < ns.size) :
    let p := shapesPtr + 9 * i
    shEncoding MEM p = encNum (enc' ns i) ∧ shLeadingBytes MEM p = ns[i]!.lead ∧
    shInlineSize MEM p = (build ns i).inlineSize ∧ shChildCount MEM p = childCount ns i ∧
    (childCount ns i > 0 → i + shChildOffset MEM p = nextChild ns i) ∧
    List.range' (i + shChildOffset MEM p) (shChildCount MEM p) =
      (if childCount ns i > 0 then kids ns i else []) ∧
    shSelfCap MEM p = captured (allOps rs.toList) i ∧
    shInnerCap MEM p = (build ns i).innerCap (captured (allOps rs.toList)) := by
  intro p
  have hl := packed_layout ns (captured (allOps rs.toList)) hp.shapes i hi
  have hat : At MEM p (shapeEntry ns (captured (allOps rs.toList)) i) := by
    rw [packBuf_eq]
    have := At_append_right (hdr ns rs)
      (At_append_left (y := secRules rs ++ (opBytes (allOps rs.toList) 0 ++ litPool (allOps rs.toList)))
        (show At (secShapes ns rs) (9 * i) (shapeEntry ns (captured (allOps rs.toList)) i) from
          At_flatMap _ 9 (length_shapeEntry ns _) ns.size i hi))
    rw [length_hdr] at this
    exact At_prefix junk this
  simp only [shapeEntry, shapeEntryOf, hl] at hat
  have hsz := hp.nShapes
  have hcc : childCount ns i < 2 ^ 16 := by
    have := kids_length ns hp.shapes.2.1 i
    have : (kids ns i).length ≤ ns.size := by
      unfold kids; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    omega
  have hnc : nextChild ns i ≤ ns.size := by
    rw [nextChild_eq]
    have h1 := cnt_le (fun j => decide (par ns j < i)) ns.size
    have h2 : (below ns i).length = cnt (fun j => decide (par ns j < i)) ns.size := by
      simp only [below, cnt, Bool.decide_and]
    omega
  generalize hfl : shapeFlags (captured (allOps rs.toList)) i
    ⟨childCount ns i, (build ns i).headWords, (build ns i).dyn,
      (build ns i).innerCap (captured (allOps rs.toList))⟩ = fl at hat
  simp only [shapeFlags] at hfl
  have hfl16 : fl < 16 := by rw [← hfl]; split <;> split <;> split <;> omega
  have henc : encNum (enc' ns i) < 4 := by cases enc' ns i <;> simp [encNum]
  have hX : fl * 16 + encNum (enc' ns i) < 256 := by omega
  have hco : (if childCount ns i > 0 then nextChild ns i - i else 0) < 2 ^ 16 := by
    split <;> omega
  -- fields
  have f0 : cut (mload MEM p) 31 1 = fl * 16 + encNum (enc' ns i) :=
    cut_byte0 (c := b2 ns[i]!.lead ++ b2 (build ns i).headWords ++ b2 (childCount ns i) ++
      b2 (if childCount ns i > 0 then nextChild ns i - i else 0))
      (by simpa [List.append_assoc] using hat) (by simp [b2]) hX
  have fb : mload MEM p / 2 ^ 248 = fl * 16 + encNum (enc' ns i) :=
    byte0 (c := b2 ns[i]!.lead ++ b2 (build ns i).headWords ++ b2 (childCount ns i) ++
      b2 (if childCount ns i > 0 then nextChild ns i - i else 0))
      (by simpa [List.append_assoc] using hat) (by simp [b2]) hX
  have f1 := cut_field (a := b1 (fl * 16 + encNum (enc' ns i))) (b := b2 ns[i]!.lead)
    (c := b2 (build ns i).headWords ++ b2 (childCount ns i) ++
      b2 (if childCount ns i > 0 then nextChild ns i - i else 0))
    (by simpa [List.append_assoc] using hat) (by simp [b1, b2])
  have f2 := cut_field (a := b1 (fl * 16 + encNum (enc' ns i)) ++ b2 ns[i]!.lead)
    (b := b2 (build ns i).headWords)
    (c := b2 (childCount ns i) ++ b2 (if childCount ns i > 0 then nextChild ns i - i else 0))
    (by simpa [List.append_assoc] using hat) (by simp [b1, b2])
  have f3 := cut_field (a := b1 (fl * 16 + encNum (enc' ns i)) ++ b2 ns[i]!.lead ++
      b2 (build ns i).headWords) (b := b2 (childCount ns i))
    (c := b2 (if childCount ns i > 0 then nextChild ns i - i else 0))
    (by simpa [List.append_assoc] using hat) (by simp [b1, b2])
  have f4 := cut_field (a := b1 (fl * 16 + encNum (enc' ns i)) ++ b2 ns[i]!.lead ++
      b2 (build ns i).headWords ++ b2 (childCount ns i))
    (b := b2 (if childCount ns i > 0 then nextChild ns i - i else 0)) (c := [])
    (by simpa [List.append_assoc] using hat) (by simp [b1, b2])
  simp only [List.length_append, length_b1, length_b2] at f1 f2 f3 f4
  rw [wordVal_b2 (hp.lead i hi)] at f1
  rw [wordVal_b2 (hp.headWords i hi)] at f2
  rw [wordVal_b2 hcc] at f3
  rw [wordVal_b2 hco] at f4
  have hcount : shChildCount MEM p = childCount ns i := f3
  have hoff : shChildOffset MEM p = if childCount ns i > 0 then nextChild ns i - i else 0 := f4
  have hnext : childCount ns i > 0 → i < nextChild ns i := by
    intro _
    rw [nextChild_eq]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · omega
    have hb := hp.shapes.2.1
    have hdc : ∀ j j', 1 ≤ j' → j' ≤ j → j < ns.size →
        decide (par ns j < i) = true → decide (par ns j' < i) = true := by
      intro j j' h1 h2 h3 h4
      simp only [decide_eq_true_eq] at h4 ⊢
      exact Nat.lt_of_le_of_lt (par_mono ns hb h1 h2 h3) h4
    have hmem := (prefix_iff (fun j => decide (par ns j < i)) ns.size hdc i hpos hi).mp
      (by simp only [decide_eq_true_eq]; exact (hb i hpos hi).1)
    have h2 : (below ns i).length = cnt (fun j => decide (par ns j < i)) ns.size := by
      simp only [below, cnt, Bool.decide_and]
    omega
  have hbit : ∀ k, mload MEM p / 2 ^ (252 + k) = fl / 2 ^ k := by
    intro k
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, show (2 : Nat) ^ 252 = 2 ^ 248 * 16 by decide,
      ← Nat.div_div_eq_div_mul, fb, show (fl * 16 + encNum (enc' ns i)) / 16 = fl by omega]
  refine ⟨?_, f1, ?_, hcount, ?_, ?_, ?_, ?_⟩
  · unfold shEncoding; rw [f0]; omega
  · unfold shInlineSize
    rw [f2, show (2 : Nat) ^ 252 = 2 ^ 248 * 16 by decide, ← Nat.div_div_eq_div_mul, fb]
    unfold Sh.inlineSize
    rw [show (fl * 16 + encNum (enc' ns i)) / 16 = fl by omega]
    cases hd : (build ns i).dyn
    · simp only [hd, Bool.false_eq_true, ite_false] at hfl ⊢
      rw [show fl % 2 = 1 by omega, Nat.one_mul]
    · simp only [hd, ite_true] at hfl ⊢
      rw [show fl % 2 = 0 by omega, Nat.zero_mul]
  · intro h; rw [hoff, if_pos h]; have := hnext h; omega
  · rw [hcount, hoff]
    split
    · next h => rw [show i + (nextChild ns i - i) = nextChild ns i by have := hnext h; omega]
                exact packed_children ns hp.shapes.2.1 i
    · next h => simp; omega
  · unfold shSelfCap
    rw [show (253 : Nat) = 252 + 1 by rfl, hbit 1, ← hfl]
    cases captured (allOps rs.toList) i <;> simp <;> split <;> split <;> omega
  · unfold shInnerCap
    rw [show (254 : Nat) = 252 + 2 by rfl, hbit 2, ← hfl]
    cases (build ns i).innerCap (captured (allOps rs.toList)) <;> simp <;> split <;> split <;> omega
end

/-! ## Breadth-first facts, for any parent array -/

theorem nextChild_le (ns : Array FNode) (i : Nat) : nextChild ns i ≤ ns.size ∨ ns.size = 0 := by
  rw [nextChild_eq]
  have h1 := cnt_le (fun j => decide (par ns j < i)) ns.size
  have h2 : (below ns i).length = cnt (fun j => decide (par ns j < i)) ns.size := by
    simp only [below, cnt, Bool.decide_and]
  omega

theorem lt_nextChild (ns : Array FNode) (hb : bfsOK ns) (i : Nat) (hi : i < ns.size) :
    i < nextChild ns i := by
  rw [nextChild_eq]
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · omega
  have hdc : ∀ j j', 1 ≤ j' → j' ≤ j → j < ns.size →
      decide (par ns j < i) = true → decide (par ns j' < i) = true := by
    intro j j' h1 h2 h3 h4
    simp only [decide_eq_true_eq] at h4 ⊢
    exact Nat.lt_of_le_of_lt (par_mono ns hb h1 h2 h3) h4
  have hmem := (prefix_iff (fun j => decide (par ns j < i)) ns.size hdc i hpos hi).mp
    (by simp only [decide_eq_true_eq]; exact (hb i hpos hi).1)
  have h2 : (below ns i).length = cnt (fun j => decide (par ns j < i)) ns.size := by
    simp only [below, cnt, Bool.decide_and]
  omega

theorem childCount_le (ns : Array FNode) (hb : bfsOK ns) (i : Nat) : childCount ns i ≤ ns.size := by
  rw [← kids_length ns hb i]
  unfold kids; exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- The operands of rule `r` are the block `operandStart` / `operandCount` describe. -/
theorem allOps_block : (l : List RuleIn) → (r : Nat) → (hr : r < l.length) →
    ((allOps l).drop (opStart l r)).take l[r].ops.length = l[r].ops
  | x :: l, 0, _ => by simp [allOps, opStart]
  | x :: l, r + 1, hr => by
    have ih := allOps_block l r (by simpa using hr)
    simp only [allOps, opStart] at ih
    simp only [allOps, opStart, List.take_succ_cons, List.flatMap_cons, List.length_append,
      List.getElem_cons_succ, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
      List.nil_append, Nat.add_sub_cancel_left]
    exact ih

theorem poolLen_take_le (os : List OpIn) (k : Nat) : poolLen (os.take k) ≤ poolLen os := by
  unfold poolLen
  conv => rhs; rw [← List.take_append_drop k os]
  have : ∀ a b : List OpIn, litPool (a ++ b) = litPool a ++ litPool b := by
    intro a b; induction a with
    | nil => simp [litPool]
    | cons x a ih => simp [litPool, ih]
  rw [this]; simp

section
variable {ns : Array FNode} {rs : Array RuleIn} (junk : Bytes)

local notation "MEM" => packBuf ns rs ++ junk

/-- **Rules.** Entry `r` reads back the rule: its operator, a child block
    that is exactly its children (rules whose parent is `r`), and an operand
    block that is exactly its operands. -/
theorem read_rule (hp : Packable ns rs) (r : Nat) (hr : r < rs.size) :
    let p := rulesPtr MEM + 8 * r
    ruOperator MEM p = rs[r].op ∧
    ruChildCount MEM p = childCount (ruleNodes rs) r ∧
    List.range' (r + ruChildOffset MEM p) (ruChildCount MEM p) =
      (if childCount (ruleNodes rs) r > 0 then kids (ruleNodes rs) r else []) ∧
    ruOperandCount MEM p = rs[r].ops.length ∧
    ((allOps rs.toList).drop (if rs[r].ops.length > 0 then ruOperandStart MEM p else 0)).take
      (ruOperandCount MEM p) = rs[r].ops := by
  intro p
  have hrp : rulesPtr MEM = 8 + 9 * ns.size := (read_header junk hp).2.2.2.2.2.1
  have hsz : (ruleNodes rs).size = rs.size := by simp [ruleNodes]
  have hb := hp.rulesBfs
  have hat : At MEM p (ruleEntry rs r) := by
    rw [packBuf_eq]
    have := At_append_right (hdr ns rs) (At_append_right (secShapes ns rs)
      (At_append_left (y := opBytes (allOps rs.toList) 0 ++ litPool (allOps rs.toList))
        (show At (secRules rs) (8 * r) (ruleEntry rs r) from
          At_flatMap _ 8 (length_ruleEntry rs) rs.size r hr)))
    rw [length_hdr, length_secShapes] at this
    have e : p = 8 + (9 * ns.size + 8 * r) := by simp only [p, hrp]; omega
    rw [e]; exact At_prefix junk this
  have hget : rs[r]! = rs[r] := by simp [hr]
  simp only [ruleEntry, hget] at hat
  have hcc := childCount_le (ruleNodes rs) hb r
  have hnc := nextChild_le (ruleNodes rs) r
  have hlt := lt_nextChild (ruleNodes rs) hb r (by rw [hsz]; exact hr)
  rw [hsz] at hcc hnc
  have hR := hp.nRules
  have hop := hp.op r hr
  rw [hget] at hop
  have hn := hp.opsPerRule r hr
  rw [hget] at hn
  have hst : opStart rs.toList r < 2 ^ 16 := by
    have : opStart rs.toList r ≤ (allOps rs.toList).length := by
      unfold opStart allOps
      have e : rs.toList.flatMap (·.ops) =
          (rs.toList.take r).flatMap (·.ops) ++ (rs.toList.drop r).flatMap (·.ops) := by
        rw [← List.flatMap_append, List.take_append_drop]
      rw [e, List.length_append]; omega
    have := hp.nOps; omega
  have hY : rs[r].op < 256 := hop
  have hco : (if childCount (ruleNodes rs) r > 0 then nextChild (ruleNodes rs) r - r else 0) < 2 ^ 16 := by
    split <;> omega
  have hstv : (if rs[r].ops.length > 0 then opStart rs.toList r else 0) < 2 ^ 16 := by split <;> omega
  generalize hY' : rs[r].op = Y at hat hY
  generalize hC : childCount (ruleNodes rs) r = C at hat hcc hco
  generalize hO : (if C > 0 then nextChild (ruleNodes rs) r - r else 0) = O at hat hco
  generalize hS : (if rs[r].ops.length > 0 then opStart rs.toList r else 0) = S at hat hstv
  have f0 : mload MEM p / 2 ^ 248 = Y :=
    byte0 (c := b2 C ++ b2 O ++ b1 rs[r].ops.length ++ b2 S)
      (by simpa [List.append_assoc] using hat) (by simp [b1, b2]) hY
  have f1 := cut_field (a := b1 Y) (b := b2 C) (c := b2 O ++ b1 rs[r].ops.length ++ b2 S)
    (by simpa [List.append_assoc] using hat) (by simp [b1, b2])
  have f2 := cut_field (a := b1 Y ++ b2 C) (b := b2 O) (c := b1 rs[r].ops.length ++ b2 S)
    (by simpa [List.append_assoc] using hat) (by simp [b1, b2])
  have f3 := cut_field (a := b1 Y ++ b2 C ++ b2 O) (b := b1 rs[r].ops.length) (c := b2 S)
    (by simpa [List.append_assoc] using hat) (by simp [b1, b2])
  have f4 := cut_field (a := b1 Y ++ b2 C ++ b2 O ++ b1 rs[r].ops.length) (b := b2 S) (c := [])
    (by simpa [List.append_assoc] using hat) (by simp [b1, b2])
  simp only [List.length_append, length_b1, length_b2] at f1 f2 f3 f4
  rw [wordVal_b2 (by omega)] at f1
  rw [wordVal_b2 hco] at f2
  rw [wordVal_b1 (by omega)] at f3
  rw [wordVal_b2 hstv] at f4
  refine ⟨?_, by unfold ruChildCount; rw [f1, ← hC], ?_, f3, ?_⟩
  · unfold ruOperator; rw [f0]
  · unfold ruChildCount ruChildOffset
    rw [f1, f2, ← hO, ← hC]
    split
    · next h =>
      rw [show r + (nextChild (ruleNodes rs) r - r) = nextChild (ruleNodes rs) r by omega]
      exact packed_children (ruleNodes rs) hb r
    · next h => simp; omega
  · unfold ruOperandCount ruOperandStart
    rw [f3, f4, ← hS]
    have hb' := allOps_block rs.toList r (by simpa using hr)
    simp only [Array.getElem_toList] at hb'
    split
    · first | exact hb' | (rw [if_pos ‹_›]; exact hb') | simp_all
    · next h =>
      have : rs[r].ops = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this]; simp

/-- **Operands and literals.** Operand `k` (in rule-then-operand order)
    reads back its source, interpretation and index; a `Literal` operand's
    offset leads `LiteralLib` to exactly its bytes. -/
theorem read_operand (hp : Packable ns rs) (k : Nat)
    (hk : k < (allOps rs.toList).length) :
    let o := (allOps rs.toList)[k]
    let p := operandsPtr MEM + 3 * k
    opSource MEM p = o.src ∧ opInterp MEM p = o.interp ∧
    (o.src ≤ 2 → opIndex MEM p = o.index) ∧
    (o.src = 3 → litLength MEM (literalsPtr MEM + opIndex MEM p) = o.lit.length ∧
      litData MEM (literalsPtr MEM + opIndex MEM p) = o.lit) := by
  intro o p
  have hh := read_header junk hp
  have hop : operandsPtr MEM = 8 + 9 * ns.size + 8 * rs.size := hh.2.2.2.2.2.2.1
  have hlp : literalsPtr MEM = 8 + 9 * ns.size + 8 * rs.size + 3 * (allOps rs.toList).length :=
    hh.2.2.2.2.2.2.2
  have hmem : o ∈ allOps rs.toList := List.getElem_mem hk
  have hsrc := hp.src o hmem
  have hint := hp.interp o hmem
  have hidx := hp.index o hmem
  have hiof : iof o (poolLen ((allOps rs.toList).take k)) < 2 ^ 16 := by
    unfold iof; split
    · exact hidx
    · split
      · next h3 => exact hp.pool k hk h3
      · omega
  have hat : At MEM p (b1 (o.src * 16 + o.interp) ++ b2 (iof o (poolLen ((allOps rs.toList).take k)))) := by
    rw [packBuf_eq]
    have := At_append_right (hdr ns rs) (At_append_right (secShapes ns rs)
      (At_append_right (secRules rs)
        (At_append_left (y := litPool (allOps rs.toList))
          (At_opBytes (allOps rs.toList) 0 k hk))))
    rw [length_hdr, length_secShapes, length_secRules, Nat.zero_add] at this
    have e : p = 8 + (9 * ns.size + (8 * rs.size + 3 * k)) := by simp only [p, hop]; omega
    rw [e]; exact At_prefix junk this
  have hZ : o.src * 16 + o.interp < 256 := by omega
  have f0 : cut (mload MEM p) 31 1 = o.src * 16 + o.interp :=
    cut_byte0 (c := b2 _) hat (by simp [b2]) hZ
  have fb : mload MEM p / 2 ^ 248 = o.src * 16 + o.interp := byte0 (c := b2 _) hat (by simp [b2]) hZ
  have f1 := cut_field (a := b1 (o.src * 16 + o.interp))
    (b := b2 (iof o (poolLen ((allOps rs.toList).take k)))) (c := []) (by simpa using hat)
    (by simp [b1, b2])
  simp only [length_b1, length_b2] at f1
  rw [wordVal_b2 hiof] at f1
  have hidx' : opIndex MEM p = iof o (poolLen ((allOps rs.toList).take k)) := f1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold opSource
    rw [show (2 : Nat) ^ 252 = 2 ^ 248 * 16 by decide, ← Nat.div_div_eq_div_mul, fb]; omega
  · unfold opInterp; rw [f0]; omega
  · intro h; rw [hidx']; unfold iof; rw [if_pos (by omega)]
  · intro h3
    rw [hidx']
    have hiofv : iof o (poolLen ((allOps rs.toList).take k)) = poolLen ((allOps rs.toList).take k) := by
      unfold iof; rw [if_neg (by omega), if_pos h3]
    rw [hiofv]
    have hl := At_litPool (allOps rs.toList) k hk h3
    have hatl : At MEM (8 + 9 * ns.size + 8 * rs.size + 3 * (allOps rs.toList).length +
        poolLen ((allOps rs.toList).take k)) (b2 o.lit.length ++ o.lit) := by
      rw [packBuf_eq]
      have := At_append_right (hdr ns rs) (At_append_right (secShapes ns rs)
        (At_append_right (secRules rs) (At_append_right (opBytes (allOps rs.toList) 0) hl)))
      rw [length_hdr, length_secShapes, length_secRules, length_opBytes] at this
      have e : 8 + 9 * ns.size + 8 * rs.size + 3 * (allOps rs.toList).length +
          poolLen ((allOps rs.toList).take k) =
          8 + (9 * ns.size + (8 * rs.size + (3 * (allOps rs.toList).length +
            poolLen ((allOps rs.toList).take k)))) := by omega
      rw [e]; exact At_prefix junk this
    rw [← hlp] at hatl
    have hsplit := (At_append (cd := MEM)).mp hatl
    have hlen : litLength MEM (literalsPtr MEM + poolLen ((allOps rs.toList).take k)) = o.lit.length := by
      unfold litLength
      have := head_of_word (c := []) (by simpa using hsplit.1) (by simp [b2])
      simp only [length_b2] at this
      rw [show (2 : Nat) ^ 240 = 256 ^ (32 - 2) by decide, this, wordVal_b2 (hp.litLen o hmem h3)]
    refine ⟨hlen, ?_⟩
    unfold litData
    rw [hlen]
    have h2 := hsplit.2
    simp only [length_b2] at h2
    exact h2.1
end

end ConditionPacking
