import CheckAndPack.Root

/-!
# What `checkAndPack` and `isValidPacked` guarantee

* `checkAndPack_eq`: on input ABI encoding can carry, `checkAndPack` is
  `Evaluator.pack`: it accepts the same conditions and returns the same
  bytes. `checkAndPack_out_of_range`: it rejects all other input.
* `checkAndPack_certain`: the evaluator reads the returned bytes as the
  condition that was checked (`ConditionPacking.pack_certain`).
* `unpack_checkAndPack`: `unpack` gives that condition back (without fields
  the format does not have), so two conditions with the same bytes are the
  same condition (`checkAndPack_inj`).
* `checkAndPack_unpack`: what `unpack` returns packs to the bytes it was
  given, so it is the condition the evaluator enforces.
* `isValidPacked_iff`: `isValidPacked` accepts exactly the bytes
  `checkAndPack` can return, which include those of `Evaluator.pack`
  (`pack_isValidPacked`).
-/

namespace CheckAndPack
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate ConditionPacking

/-! ## `checkAndPack` is `Evaluator.pack` -/

theorem encNum_lt (e : Enc) : encNum e < 4 := by cases e <;> decide

theorem encNum_decEnc {n : Nat} (h : n < 4) : encNum (decEnc n) = n := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem opCode_decOp {n : Nat} (h : n < 12) : opCode (decOp n) = n := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl

theorem srcCode_decSrc {n : Nat} (h : n < 7) : srcCode (decSrc n) = n := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

theorem interpCode_decInterp {n : Nat} (h : n < 3) : interpCode (decInterp n) = n := by
  match n, h with
  | 0, _ | 1, _ | 2, _ => rfl

theorem map_id_of {α : Type} {f : α → α} : ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, h a (by simp), map_id_of fun x hx => h x (by simp [hx])]

section
variable {ss : Array ShapeIn} {rs : Array RuleIn} {b : Bytes}

theorem toRules_ofRules (h : InRange ss rs) : toRules (ofRules rs) = rs := by
  apply Array.toList_inj.mp
  simp only [toRules, ofRules, Array.toList_map, List.map_map]
  apply map_id_of
  intro r hr
  obtain ⟨-, h2, h3⟩ := h.2 r hr
  simp only [Function.comp_def, toRuleIn, ofRuleIn, opCode_decOp h2, List.map_map]
  rw [map_id_of]
  intro o ho
  obtain ⟨h4, h5, -⟩ := h3 o ho
  simp only [toOpIn, ofOpIn, srcCode_decSrc h4, interpCode_decInterp h5]

theorem inputOK (h : InRange ss rs) : InputOK (nodes ss) (ofRules rs) := by
  constructor
  · intro i hi
    have hi' : i < ss.size := by simpa [nodes] using hi
    have := (h.1 ss[i] (by simp)).2.2
    simpa [nodes, hi', toNode] using this
  · intro r hr o ho
    simp only [ofRules, Array.toList_map, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    simp only [ofRuleIn, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    exact ((h.2 r' hr').2.2 o' ho').2.2

/-- **`checkAndPack` is `Evaluator.pack`.** -/
theorem checkAndPack_eq (h : InRange ss rs) :
    checkAndPack ss rs = pack (nodes ss) (ofRules rs) := by
  unfold checkAndPack pack
  by_cases hI : integrityOK (nodes ss) (ofRules rs)
  · rw [ite_eq_left ⟨h, hI⟩, ite_eq_left hI, toRules_ofRules h, packBufFast_eq _ _ hI.1]
  · rw [ite_eq_right (fun x => hI x.2), ite_eq_right hI]

theorem checkAndPack_out_of_range (h : ¬ InRange ss rs) : checkAndPack ss rs = none := by
  unfold checkAndPack; rw [ite_eq_right (fun x => h x.1)]

theorem accepted (h : checkAndPack ss rs = some b) :
    InRange ss rs ∧ integrityOK (nodes ss) (ofRules rs) ∧ b = packBuf (nodes ss) rs := by
  unfold checkAndPack at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h
    exact ⟨hc.1, hc.2, by rw [← h, packBufFast_eq _ _ hc.2.1]⟩
  · simp at h

theorem pack_of_checkAndPack (h : checkAndPack ss rs = some b) :
    pack (nodes ss) (ofRules rs) = some b := by
  rw [← checkAndPack_eq (accepted h).1]; exact h

/-- **What `checkAndPack` returns is what the proofs are about**:
    `ConditionPacking.pack_certain` for its result. -/
theorem checkAndPack_certain (h : checkAndPack ss rs = some b) (junk : Bytes) :
    integrityOK (nodes ss) (normRules (ofRules rs)) ∧
    decShapeAt (b ++ junk) ss.size 0 = build (nodes ss) 0 ∧
    decRuleAt (b ++ junk) rs.size 0 = buildR (normRules (ofRules rs)) 0 ∧
    ∀ i < ss.size,
      shSelfCap (b ++ junk) (shapesPtr + 9 * i) =
        capOf (buildR (normRules (ofRules rs)) 0) i ∧
      shInnerCap (b ++ junk) (shapesPtr + 9 * i) =
        (build (nodes ss) i).innerCap (capOf (buildR (normRules (ofRules rs)) 0)) := by
  have := pack_certain (inputOK (accepted h).1) (pack_of_checkAndPack h) junk
  simpa [nodes, ofRules] using this

theorem packable (h : checkAndPack ss rs = some b) : Packable (nodes ss) rs := by
  obtain ⟨hr, hI, -⟩ := accepted h
  have := packable_of_integrity (inputOK hr) hI
  rwa [toRules_ofRules hr] at this
end

/-! ## `unpack` inverts `checkAndPack` -/

theorem nextChild_pos (ns : Array FNode) : ∀ i, 1 ≤ nextChild ns i
  | 0 => by simp [nextChild]
  | i + 1 => by have := nextChild_pos ns i; simp only [nextChild]; omega

theorem nextChild_last (ns : Array FNode) (hb : bfsOK ns) (h0 : ns.size ≠ 0) :
    nextChild ns ns.size = ns.size := by
  have h1 := lt_nextChild ns hb (ns.size - 1) (by omega)
  have h2 : nextChild ns ns.size = nextChild ns (ns.size - 1) + childCount ns (ns.size - 1) := by
    conv => lhs; rw [show ns.size = ns.size - 1 + 1 by omega]
    rfl
  have h3 := nextChild_le ns ns.size
  omega

/-- The parents, read back from the child counts. -/
theorem parents_flat (ns : Array FNode) (hb : bfsOK ns) : ∀ k,
    (List.range k).flatMap (fun i => List.replicate (childCount ns i) i) =
      (List.range' 1 (nextChild ns k - 1)).map (par ns)
  | 0 => by simp [nextChild]
  | k + 1 => by
    have hp := nextChild_pos ns k
    have hk : (List.range' (nextChild ns k) (childCount ns k)).map (par ns) =
        List.replicate (childCount ns k) k := by
      have := packed_children ns hb k
      unfold packedKids at this
      rw [this, List.eq_replicate_iff]
      refine ⟨by rw [List.length_map, kids_length ns hb], ?_⟩
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact ((mem_kids ns).mp hj).2.2
    have e : nextChild ns (k + 1) - 1 = (nextChild ns k - 1) + childCount ns k := by
      simp only [nextChild]; omega
    rw [List.range_succ, List.flatMap_append, parents_flat ns hb k, e,
      ← List.range'_append_1, List.map_append,
      show 1 + (nextChild ns k - 1) = nextChild ns k by omega, hk]
    simp

theorem parentsOf_eq (ns : Array FNode) (hb : bfsOK ns) (h0 : ns.size ≠ 0) {cc : Nat → Nat}
    (hc : ∀ i < ns.size, cc i = childCount ns i) :
    parentsOf cc ns.size = 0 :: (List.range' 1 (ns.size - 1)).map (par ns) := by
  unfold parentsOf
  have : (List.range ns.size).flatMap (fun i => List.replicate (cc i) i) =
      (List.range ns.size).flatMap (fun i => List.replicate (childCount ns i) i) := by
    simp only [List.flatMap_def]; congr 1
    apply List.map_congr_left
    intro i hi; rw [hc i (List.mem_range.mp hi)]
  rw [this, parents_flat ns hb, nextChild_last ns hb h0]

theorem parents_getD (p : Nat → Nat) (n i : Nat) (hi : i < n) :
    (0 :: (List.range' 1 (n - 1)).map p).getD i 0 = if i = 0 then 0 else p i := by
  cases i with
  | zero => rfl
  | succ i =>
    have : i < n - 1 := by omega
    simp [this, Nat.add_comm]

section
variable {ss : Array ShapeIn} {rs : Array RuleIn} {b : Bytes}

theorem unpackOperand_eq (hp : Packable (nodes ss) rs) (k : Nat)
    (hk : k < (allOps rs.toList).length) :
    unpackOperand (packBuf (nodes ss) rs) k = normIn (allOps rs.toList)[k] := by
  have hr := read_operand [] hp k hk
  simp only [List.append_nil] at hr
  obtain ⟨hs, hi, hidx, hlit⟩ := hr
  unfold unpackOperand normIn
  simp only [hs, hi]
  congr 1
  · split
    · next h => exact hidx h
    · rfl
  · split
    · next h => exact (hlit h).2
    · rfl

/-- Decoding gives back the condition `checkAndPack` packed. -/
theorem decode_checkAndPack (h : checkAndPack ss rs = some b) :
    decode b = some (normShapes ss, normRulesIn rs) := by
  have hp := packable h
  obtain ⟨hr, hI, rfl⟩ := accepted h
  have hsz : (nodes ss).size = ss.size := by simp [nodes]
  have hrsz : (ruleNodes rs).size = rs.size := by simp [ruleNodes]
  have h0 : (nodes ss).size ≠ 0 := hI.1.1
  have hr0 : (ruleNodes rs).size ≠ 0 := by
    have := hI.2.2.2.1; simpa [ofRules, ruleNodes] using this
  have hh := read_header [] hp
  simp only [List.append_nil] at hh
  obtain ⟨hv, hn, hm, -⟩ := hh
  have hshape := read_shape [] hp
  have hrule := read_rule [] hp
  simp only [List.append_nil] at hshape hrule
  have e1 := parentsOf_eq (nodes ss) hp.shapes.2.1 h0
    (cc := fun i => shChildCount (packBuf (nodes ss) rs) (shapesPtr + 9 * i))
    (fun i hi => (hshape i hi).2.2.2.1)
  have e2 := parentsOf_eq (ruleNodes rs) hp.rulesBfs hr0
    (cc := fun r => ruChildCount (packBuf (nodes ss) rs) (rulesPtr (packBuf (nodes ss) rs) + 8 * r))
    (fun i hi => (hrule i (by rw [← hrsz]; exact hi)).2.1)
  rw [hrsz] at e2
  unfold decode
  simp only [hv, hn, hm, e1, e2]
  rw [ite_eq_left ⟨trivial, by simp; omega, by simp; omega⟩]
  congr 2
  · apply Array.toList_inj.mp
    apply List.ext_getElem
    · simp [normShapes, hsz]
    · intro i h1 h2
      have hi : i < (nodes ss).size := by simpa using h1
      have hi' : i < ss.size := by rw [← hsz]; exact hi
      obtain ⟨he, hl, -⟩ := hshape i hi
      have henc := (hr.1 ss[i] (by simp)).2.1
      simp only [List.getElem_map, List.getElem_range, unpackShape, parents_getD _ _ _ hi, he, hl,
        normShapes, Array.getElem_toList, Array.getElem_mapIdx]
      simp [enc', par, nodes, hi', toNode, encNum_decEnc henc]
  · apply Array.toList_inj.mp
    apply List.ext_getElem
    · simp [normRulesIn]
    · intro r h1 h2
      have hr' : r < rs.size := by simpa using h1
      obtain ⟨ho, -, -, hoc, hblk⟩ := hrule r hr'
      simp only [List.getElem_map, List.getElem_range, unpackRule, parents_getD _ _ _ hr', ho,
        normRulesIn, Array.getElem_toList, Array.getElem_mapIdx]
      congr 1
      · simp [par, ruleNodes, hr']
      · rw [hoc] at hblk ⊢
        generalize (if rs[r].ops.length > 0 then
          ruOperandStart (packBuf (nodes ss) rs) (rulesPtr (packBuf (nodes ss) rs) + 8 * r) else 0)
          = st at hblk ⊢
        apply List.ext_getElem
        · simp
        · intro j h3 h4
          simp only [List.length_map, List.length_range'] at h3
          obtain ⟨hk, hel⟩ := take_drop_get hblk h3
          simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
          rw [unpackOperand_eq hp (st + j) hk]
          congr 1
          simpa [hk, h3] using hel

/-- Conditions with the same bytes are the same condition. -/
theorem checkAndPack_inj {ss' : Array ShapeIn} {rs' : Array RuleIn}
    (h : checkAndPack ss rs = some b) (h' : checkAndPack ss' rs' = some b) :
    normShapes ss = normShapes ss' ∧ normRulesIn rs = normRulesIn rs' := by
  have := (decode_checkAndPack h).symm.trans (decode_checkAndPack h')
  simpa using this
end

/-! ## Packing the unpacked condition gives the same bytes -/

section
variable (ss : Array ShapeIn) (rs : Array RuleIn)

theorem normShapes_get (i : Nat) (hi : i < ss.size) :
    (normShapes ss)[i]! = { ss[i]! with parent := if i = 0 then 0 else ss[i]!.parent } := by
  simp [normShapes, hi]

theorem normRulesIn_get (i : Nat) (hi : i < rs.size) :
    (normRulesIn rs)[i]! =
      ⟨if i = 0 then 0 else rs[i]!.parent, rs[i]!.op, rs[i]!.ops.map normIn⟩ := by
  simp [normRulesIn, hi]

theorem shapesEq : ShapesEq (nodes ss) (nodes (normShapes ss)) := by
  have hg : ∀ j : Nat, (nodes (normShapes ss))[j]! =
      { (nodes ss)[j]! with parent := if j = 0 then 0 else ((nodes ss)[j]! : FNode).parent } ∨
      (ss.size ≤ j ∧ (nodes (normShapes ss))[j]! = (nodes ss)[j]!) := by
    intro j
    by_cases hj : j < ss.size
    · left; simp [nodes, normShapes, hj, toNode]
    · right; refine ⟨by omega, ?_⟩; simp [nodes, normShapes, hj]
  refine ⟨by simp [nodes, normShapes], ?_, ?_, ?_⟩
  · intro j; unfold enc'; rcases hg j with h | ⟨-, h⟩ <;> rw [h]
  · intro j; rcases hg j with h | ⟨-, h⟩ <;> rw [h]
  · intro j hj; unfold par; rcases hg j with h | ⟨-, h⟩ <;> rw [h]
    simp [show j ≠ 0 by omega]

theorem ruleNodesEq : ShapesEq (ruleNodes rs) (ruleNodes (normRulesIn rs)) := by
  refine ⟨by simp [ruleNodes, normRulesIn], ?_, ?_, ?_⟩ <;> intro j <;>
    by_cases hj : j < rs.size
  · simp [enc', ruleNodes, normRulesIn, hj]
  · simp [enc', ruleNodes, normRulesIn, hj]
  · simp [ruleNodes, normRulesIn, hj]
  · simp [ruleNodes, normRulesIn, hj]
  · intro h; simp [par, ruleNodes, normRulesIn, hj, show j ≠ 0 by omega]
  · intro h; simp [par, ruleNodes, normRulesIn, hj]

theorem ofOpIn_norm {o : OpIn} (h : o.src < 7) : ofOpIn (normIn o) = normOp (ofOpIn o) := by
  obtain ⟨s, i, x, l⟩ := o
  simp only at h
  match s, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

theorem rulesEq (h : InRange ss rs) : RulesEq (normRules (ofRules rs)) (ofRules (normRulesIn rs)) := by
  refine ⟨by simp [normRules, ofRules, normRulesIn], ?_, ?_, ?_⟩ <;> intro j <;>
    by_cases hj : j < rs.size
  · simp [normRules, ofRules, normRulesIn, hj, ofRuleIn]
  · simp [normRules, ofRules, normRulesIn, hj]
  · simp only [normRules, ofRules, normRulesIn, ofRuleIn, hj, Array.size_map, Array.size_mapIdx,
      getElem!_pos, Array.getElem_map, Array.getElem_mapIdx, List.map_map]
    apply List.map_congr_left
    intro o ho
    exact (ofOpIn_norm ((h.2 rs[j] (by simp)).2.2 o ho).1).symm
  · simp [normRules, ofRules, normRulesIn, hj]
  · intro h1
    simp [rpar, normRules, ofRules, normRulesIn, hj, ofRuleIn, show j ≠ 0 by omega]
  · intro h1; simp [rpar, normRules, ofRules, normRulesIn, hj]

theorem allOps_norm : allOps (normRulesIn rs).toList = (allOps rs.toList).map normIn := by
  have : (normRulesIn rs).toList.map (·.ops) = rs.toList.map (fun r => r.ops.map normIn) := by
    apply List.ext_getElem <;> simp [normRulesIn]
  unfold allOps
  rw [List.flatMap_def, this, List.map_flatMap, List.flatMap_def]

theorem litPool_norm : ∀ os : List OpIn, litPool (os.map normIn) = litPool os
  | [] => rfl
  | o :: os => by
    simp only [List.map_cons, litPool, litPool_norm os, normIn]
    by_cases h : o.src = 3 <;> simp [h]

theorem opBytes_norm : ∀ (os : List OpIn) (off : Nat), opBytes (os.map normIn) off = opBytes os off
  | [], _ => rfl
  | o :: os, off => by
    simp only [List.map_cons, opBytes, opBytes_norm os, normIn, iof]
    by_cases h : o.src = 3
    · simp [h]
    · by_cases h2 : o.src ≤ 2
      · have : o.src = 0 ∨ o.src = 1 ∨ o.src = 2 := by omega
        simp [h, h2, this]
      · have : ¬ (o.src = 0 ∨ o.src = 1 ∨ o.src = 2) := by omega
        simp [h, this]

theorem captured_norm (os : List OpIn) : captured (os.map normIn) = captured os := by
  funext j
  unfold captured
  rw [List.any_map]
  congr 1; funext o
  by_cases h : o.src = 0 ∨ o.src = 1
  · have : o.src ≤ 2 := by omega
    simp [normIn, this]
  · exact decide_eq_decide.mpr ⟨fun x => absurd x.1 h, fun x => absurd x.1 h⟩

theorem hdrFlags_norm : hdrFlags (normRulesIn rs).toList = hdrFlags rs.toList := by
  have h1 : ∀ p : Nat → Bool, (normRulesIn rs).toList.any (fun r => p r.op) =
      rs.toList.any (fun r => p r.op) := by
    intro p
    have : (normRulesIn rs).toList.map (·.op) = rs.toList.map (·.op) := by
      apply List.ext_getElem <;> simp [normRulesIn]
    have e := congrArg (fun l => l.any p) this
    simpa only [List.any_map, Function.comp_def] using e
  unfold hdrFlags
  simp only [allOps_norm, List.any_map, Function.comp_def, normIn]
  rw [h1 (fun x => decide (x = 11)), h1 (fun x => decide (x = 9))]
  rfl

theorem opStart_norm (i : Nat) : opStart (normRulesIn rs).toList i = opStart rs.toList i := by
  unfold opStart allOps
  rw [List.length_flatMap, List.length_flatMap]
  congr 1
  apply List.ext_getElem <;> simp [normRulesIn]

theorem packBufFast_norm :
    packBufFast (nodes (normShapes ss)) (normRulesIn rs) = packBufFast (nodes ss) rs := by
  have hs := shapesEq ss
  have hr := ruleNodesEq rs
  have hsz : (normRulesIn rs).size = rs.size := by simp [normRulesIn]
  unfold packBufFast
  simp only [allOps_norm, captured_norm, opBytes_norm, litPool_norm, hdrFlags_norm,
    List.length_map, hsz, ← hs.size]
  congr 3
  · congr 1
    simp only [List.flatMap_def]; congr 1
    apply List.map_congr_left
    intro i _
    simp only [shapeEntryOf, fastLay, ← hs.enc, ← hs.lead, ← hs.childCount, ← hs.nextChild,
      ← hs.build]
    rfl
  · simp only [List.flatMap_def]; congr 1
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    simp only [ruleEntry, ← hr.childCount, ← hr.nextChild, opStart_norm, normRulesIn_get rs i hi,
      List.length_map]

theorem inRange_norm (h : InRange ss rs) : InRange (normShapes ss) (normRulesIn rs) := by
  constructor
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hi' : i < ss.size := by simpa [normShapes] using hi
    obtain ⟨h1, h2, h3⟩ := h.1 ss[i] (by simp)
    simp only [normShapes, Array.getElem_toList, Array.getElem_mapIdx]
    exact ⟨by split <;> omega, h2, h3⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < rs.size := by simpa [normRulesIn] using hi
    obtain ⟨h1, h2, h3⟩ := h.2 rs[i] (by simp)
    simp only [normRulesIn, Array.getElem_toList, Array.getElem_mapIdx]
    refine ⟨by split <;> omega, h2, ?_⟩
    intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    obtain ⟨h4, h5, h6⟩ := h3 o' ho'
    exact ⟨h4, h5, by simp only [normIn]; split <;> omega⟩
end

section
variable {ss : Array ShapeIn} {rs : Array RuleIn} {b : Bytes}

/-- The fields `unpack` does not give back do not matter. -/
theorem checkAndPack_norm (h : checkAndPack ss rs = some b) :
    checkAndPack (normShapes ss) (normRulesIn rs) = some b := by
  obtain ⟨hr, hI, rfl⟩ := accepted h
  unfold checkAndPack
  rw [ite_eq_left ⟨inRange_norm ss rs hr,
    integrity_congr (shapesEq ss) (rulesEq ss rs hr) (integrity_norm hI)⟩,
    packBufFast_norm, packBufFast_eq _ _ hI.1]

/-- **`unpack` gives back the condition `checkAndPack` packed**, without the
    fields the format does not have. -/
theorem unpack_checkAndPack (h : checkAndPack ss rs = some b) :
    unpack b = some (normShapes ss, normRulesIn rs) := by
  unfold unpack
  rw [decode_checkAndPack h]
  simp only [checkAndPack_norm h, ite_true]

/-- **What `unpack` shows is what the evaluator enforces**: the bytes are the
    packing of the condition it returns, so `checkAndPack_certain` applies. -/
theorem checkAndPack_unpack (h : unpack b = some (ss, rs)) : checkAndPack ss rs = some b := by
  unfold unpack at h
  split at h
  · split at h
    · next hc => cases h; exact hc
    · simp at h
  · simp at h

/-- **`isValidPacked` accepts exactly what `checkAndPack` can return.** -/
theorem isValidPacked_iff :
    isValidPacked b = true ↔ ∃ ss rs, checkAndPack ss rs = some b := by
  unfold isValidPacked
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨ss, rs⟩, h⟩; exact ⟨ss, rs, checkAndPack_unpack h⟩
  · rintro ⟨ss, rs, h⟩; exact ⟨_, unpack_checkAndPack h⟩

/-- What `Evaluator.pack` returns is valid too. -/
theorem pack_isValidPacked {ns : Array FNode} {rs : Array FRule}
    (hin : InputOK ns rs) (hp : ∀ i < ns.size, ns[i]!.parent < 2 ^ 16)
    (hq : ∀ i < rs.size, rs[i]!.parent < 2 ^ 16) (h : pack ns rs = some b) :
    isValidPacked b = true := by
  let ss : Array ShapeIn := ns.map fun n => ⟨n.parent, encNum n.enc, n.lead⟩
  have hn : nodes ss = ns := by
    apply Array.toList_inj.mp
    simp only [nodes, ss, Array.toList_map, List.map_map]
    apply map_id_of; intro n _; simp [toNode, decEnc_encNum]
  have hr : ofRules (toRules rs) = rs := by
    apply Array.toList_inj.mp
    simp only [ofRules, toRules, Array.toList_map, List.map_map]
    apply map_id_of; intro r _
    simp only [Function.comp_def, ofRuleIn, toRuleIn, decOp_opCode, List.map_map]
    rw [map_id_of]
    intro o _
    simp [ofOpIn, toOpIn, decSrc_srcCode, decInterp_interpCode]
  refine isValidPacked_iff.mpr ⟨ss, toRules rs, ?_⟩
  rw [checkAndPack_eq, hn, hr]; · exact h
  constructor
  · intro s hs
    simp only [ss, Array.toList_map, List.mem_map] at hs
    obtain ⟨n, hn, rfl⟩ := hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
    have hi' : i < ns.size := by simpa using hi
    have h1 := hp i hi'
    have h2 := hin.1 i hi'
    simp only [hi', getElem!_pos] at h1 h2
    exact ⟨h1, encNum_lt _, h2⟩
  · intro r hr
    simp only [toRules, Array.toList_map, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    refine ⟨?_, opCode_lt _, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
      have hi' : i < rs.size := by simpa using hi
      have h1 := hq i hi'
      simpa [hi', toRuleIn] using h1
    · intro o ho
      simp only [toRuleIn, List.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      exact ⟨srcCode_lt _, interpCode_lt _, hin.2 _ hr' _ ho'⟩
end

end CheckAndPack
