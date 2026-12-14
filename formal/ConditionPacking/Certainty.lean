import ConditionPacking.Fast
import Evaluate.Engine
import Evaluate.Integrity

/-!
# `Evaluator.pack`: what it returns is what the proofs are about

Permissions are packed by `Evaluator.pack` (`Integrity.enforce`, then
`Packer.pack`) and stored as they are. This file proves that whenever `pack`
returns bytes, the evaluator reading those bytes sees exactly the condition
`Integrity` accepted, so every theorem about evaluation applies to what is
stored.

* `pack`: `Evaluator.pack` on the input `Integrity` and `Packer` take
  (shapes, and rules with their operands).
* `packable_of_integrity`: a condition `Integrity` accepts meets every width
  and order `Packer` and the readers rely on (`Packable`).
* `pack_decodes`: reading the buffer the way `Unpacker` and the `packed/*`
  libraries do gives back the shape tree `build ns 0` and the rule tree
  `buildR (normRules rs) 0` (the rules with the fields the format has; the
  operand fields it does not store are zero), for any memory after it.
* `integrity_norm`: `Integrity` accepts the normalized rules too, so the
  evaluation theorems (`Evaluate.evaluate_faithful`,
  `EndToEnd.roles_authorizes_only_permitted`, ...) apply to the decoded
  condition.
-/

namespace ConditionPacking
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

/-! ## The input, as `Packer` encodes it -/

def opCode : Op → Nat
  | .equal => 0 | .greaterThan => 1 | .lessThan => 2 | .bitmask => 3
  | .and => 4 | .or => 5 | .some => 6 | .every => 7 | .slice => 8 | .call => 9
  | .withinRatio => 10 | .withinAllowance => 11

def srcCode : Src → Nat
  | .calldata => 0 | .length => 1 | .returnData => 2 | .literal => 3
  | .avatar => 4 | .to => 5 | .value => 6

def interpCode : Interp → Nat
  | .raw => 0 | .uint => 1 | .int => 2

def toOpIn (o : Operand) : OpIn := ⟨srcCode o.src, interpCode o.i, o.index, o.lit⟩
def toRuleIn (r : FRule) : RuleIn := ⟨r.parent, opCode r.op, r.ops.map toOpIn⟩
def toRules (rs : Array FRule) : Array RuleIn := rs.map toRuleIn

theorem opCode_lt (o : Op) : opCode o < 12 := by cases o <;> decide
theorem srcCode_lt (s : Src) : srcCode s < 7 := by cases s <;> decide
theorem interpCode_lt (i : Interp) : interpCode i < 3 := by cases i <;> decide

/-- What ABI decoding of `pack`'s argument guarantees beyond the enums: the
    `uint16` fields fit. -/
def InputOK (ns : Array FNode) (rs : Array FRule) : Prop :=
  (∀ i < ns.size, ns[i]!.lead < 2 ^ 16) ∧ ∀ r ∈ rs.toList, ∀ o ∈ r.ops, o.index < 2 ^ 16

/-- `Evaluator.pack`: `Integrity.enforce`, then `Packer.pack`. -/
def pack (ns : Array FNode) (rs : Array FRule) : Option Bytes :=
  if integrityOK ns rs then some (packBuf ns (toRules rs)) else none

/-! ## `Integrity` ⇒ `Packable` -/

mutual
  theorem headWords_le_ids : (s : Sh) → s.headWords ≤ s.ids.length
    | .word _ => by simp [Sh.headWords, Sh.ids]
    | .buffer _ _ _ => by simp [Sh.headWords, Sh.ids]
    | .array _ _ => by simp [Sh.headWords, Sh.ids]
    | .tuple _ ks => by
      simp only [Sh.headWords, Sh.ids, List.length_cons]
      have := sumHead_le_ids ks; omega
  theorem sumHead_le_ids : (ks : List Sh) → sumHead ks ≤ (idsAll ks).length
    | [] => by simp [sumHead, idsAll]
    | k :: ks => by
      simp only [sumHead, idsAll, List.length_append]
      have h1 := headWords_le_ids k
      have h2 := sumHead_le_ids ks
      have h3 : 1 ≤ k.ids.length := by cases k <;> simp [Sh.ids]
      split <;> omega
end

/-- Every slot index in a subtree is a shape index. -/
theorem ids_lt (ns : Array FNode) (i : Nat) (hi : i < ns.size) :
    ∀ x ∈ (build ns i).ids, x < ns.size := by
  have hsub : ∀ x ∈ idsAll ((kids ns i).map (build ns)), x < ns.size := by
    intro x hx
    have : ∀ l : List Nat, (∀ j ∈ l, j ∈ kids ns i) →
        x ∈ idsAll (l.map (build ns)) → x < ns.size := by
      intro l
      induction l with
      | nil => simp [idsAll]
      | cons j l ih =>
        intro hl hx
        simp only [List.map_cons, idsAll, List.mem_append] at hx
        rcases hx with hx | hx
        · have hj := (mem_kids ns).mp (hl j (by simp))
          exact ids_lt ns j hj.1 x hx
        · exact ih (fun j hj => hl j (by simp [hj])) hx
    exact this (kids ns i) (fun j hj => hj) hx
  rw [build_eq]
  cases enc' ns i
  · intro x hx; simp [Sh.ids] at hx; omega
  · intro x hx
    simp only [Sh.ids, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hi
    · exact hsub x hx
  · simp only
    split
    · next j _ h =>
      intro x hx
      simp only [Sh.ids, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hi
      · have hj := (mem_kids ns).mp (show j ∈ kids ns i by rw [h]; simp)
        exact ids_lt ns j hj.1 x hx
    · intro x hx; simp [Sh.ids] at hx; omega
  · intro x hx
    simp only [Sh.ids, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hi
    · exact hsub x hx
termination_by ns.size - i
decreasing_by all_goals (simp_wf; omega)

theorem headWords_lt (ns : Array FNode) (hok : shapesOK ns) (hsz : ns.size ≤ 65535) (i : Nat)
    (hi : i < ns.size) : (build ns i).headWords < 2 ^ 16 := by
  have h1 := headWords_le_ids (build ns i)
  have h2 : (build ns i).ids.length ≤ (List.range ns.size).length :=
    (build_nodup ns hok i hi).length_le_of_subset
      (fun x hx => List.mem_range.mpr (ids_lt ns i hi x hx))
  simp at h2; omega

theorem toRules_getElem! (rs : Array FRule) (j : Nat) (hj : j < rs.size) :
    (toRules rs)[j]! = toRuleIn rs[j]! := by
  simp [toRules, hj]

theorem allOps_toRules (rs : Array FRule) :
    allOps (toRules rs).toList = (rs.toList.flatMap (·.ops)).map toOpIn := by
  simp [allOps, toRules, toRuleIn, List.flatMap_map, List.map_flatMap]

theorem ruleNodes_bfs (rs : Array FRule) (h : rbfsOK rs) : bfsOK (ruleNodes (toRules rs)) := by
  intro i h1 hi
  have hsz : (ruleNodes (toRules rs)).size = rs.size := by simp [ruleNodes, toRules]
  rw [hsz] at hi
  have hp : ∀ j < rs.size, par (ruleNodes (toRules rs)) j = rpar rs j := by
    intro j hj
    simp [par, ruleNodes, toRules, rpar, hj, toRuleIn]
  rw [hp i hi, hp (i - 1) (by omega)]
  exact h i h1 hi

theorem srcCode_eq_literal {s : Src} (h : srcCode s = 3) : s = .literal := by
  cases s <;> simp_all [srcCode]

theorem litPool_cons (o : OpIn) (os : List OpIn) :
    poolLen (o :: os) = (if o.src = 3 then 2 + o.lit.length else 0) + poolLen os := by
  simp only [poolLen, litPool, List.length_append]
  split <;> simp [b2]

/-- A literal's offset in the pool is the sum over the literals before it,
    as `_rule` counts it. -/
theorem pool_offset : ∀ (l : List Operand) (k : Nat) (hk : k < l.length), l[k].src = .literal →
    ∃ k' < (l.filter (·.src = .literal)).length,
      poolLen ((l.map toOpIn).take k) =
        (((l.filter (·.src = .literal)).take k').map (fun o => 2 + o.lit.length)).sum
  | o :: l, 0, _, h => by
    simp only [List.getElem_cons_zero] at h
    exact ⟨0, by simp [h], by simp [poolLen, litPool]⟩
  | o :: l, k + 1, hk, h => by
    simp only [List.getElem_cons_succ] at h
    obtain ⟨k', hk', he⟩ := pool_offset l k (by simpa using hk) h
    simp only [List.map_cons, List.take_succ_cons, litPool_cons]
    by_cases ho : o.src = .literal
    · refine ⟨k' + 1, by simp [ho]; omega, ?_⟩
      simp [ho, toOpIn, srcCode, he]
    · have : (toOpIn o).src ≠ 3 := by
        intro e; exact ho (srcCode_eq_literal e)
      refine ⟨k', by simp [ho]; exact hk', ?_⟩
      simp [this, he, ho]

/-- **`Integrity` ⇒ `Packable`.** A condition `pack` accepts meets every
    width and order `Packer` and the readers rely on. -/
theorem packable_of_integrity {ns : Array FNode} {rs : Array FRule} (hin : InputOK ns rs)
    (hI : integrityOK ns rs) : Packable ns (toRules rs) := by
  obtain ⟨hs, hsz, -, hR⟩ := hI
  obtain ⟨-, hrs, hbfs, hnode, hlit, hsum⟩ := hR
  have hops : ∀ o ∈ allOps (toRules rs).toList, ∃ r < rs.size, ∃ o' ∈ rs[r]!.ops, o = toOpIn o' := by
    intro o ho
    rw [allOps_toRules] at ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    obtain ⟨r, hr, ho''⟩ := List.mem_flatMap.mp ho'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < rs.size := by simpa using hi
    have e : rs[i]! = rs[i] := by simp [hi']
    exact ⟨i, hi', o', by rw [e]; simpa using ho'', rfl⟩
  refine ⟨hs, ruleNodes_bfs rs hbfs, by omega, by simp [toRules]; omega, ?_, hin.1,
    fun i hi => headWords_lt ns hs hsz i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [allOps_toRules, List.length_map]
    have : (rs.toList.flatMap (·.ops)).length = (rs.toList.map (·.ops.length)).sum := by
      simp [List.length_flatMap]
    omega
  · intro r hr
    simp only [toRules, Array.size_map] at hr
    rw [toRules_getElem! rs r hr]
    have := opCode_lt rs[r]!.op; simp [toRuleIn]; omega
  · intro r hr
    simp only [toRules, Array.size_map] at hr
    rw [toRules_getElem! rs r hr]
    have := (hnode r hr).1
    simp [toRuleIn]; omega
  · intro o ho
    obtain ⟨_, _, o', _, rfl⟩ := hops o ho
    have := srcCode_lt o'.src; simp [toOpIn]; omega
  · intro o ho
    obtain ⟨_, _, o', _, rfl⟩ := hops o ho
    have := interpCode_lt o'.i; simp [toOpIn]; omega
  · intro o ho
    obtain ⟨r, hr, o', ho', rfl⟩ := hops o ho
    have e : rs[r]! = rs[r] := by simp [hr]
    exact hin.2 _ (by rw [e]; exact Array.getElem_mem_toList hr) o' ho'
  · intro o ho h3
    obtain ⟨r, hr, o', ho', rfl⟩ := hops o ho
    have hl := srcCode_eq_literal (s := o'.src) h3
    have hin' := (hnode r hr).2.1
    simp only [List.all_eq_true] at hin'
    have := hin' o' ho'
    simp [inScope, hl] at this
    simp [toOpIn]; omega
  · intro k hk h3
    simp only [allOps_toRules, List.getElem_map] at h3
    rw [allOps_toRules]
    have hk' : k < (rs.toList.flatMap (·.ops)).length := by
      rw [allOps_toRules, List.length_map] at hk; exact hk
    obtain ⟨k', hk', he⟩ := pool_offset _ k hk' (srcCode_eq_literal h3)
    rw [he]
    have := hlit k' hk'
    omega

/-! ## Decoding the buffer the way the readers do -/

def decEnc : Nat → Enc
  | 0 => .word | 1 => .buffer | 2 => .tuple | _ => .array

def decOp : Nat → Op
  | 0 => .equal | 1 => .greaterThan | 2 => .lessThan | 3 => .bitmask
  | 4 => .and | 5 => .or | 6 => .some | 7 => .every | 8 => .slice | 9 => .call
  | 10 => .withinRatio | _ => .withinAllowance

def decSrc : Nat → Src
  | 0 => .calldata | 1 => .length | 2 => .returnData | 3 => .literal
  | 4 => .avatar | 5 => .to | _ => .value

def decInterp : Nat → Interp
  | 0 => .raw | 1 => .uint | _ => .int

theorem decEnc_encNum (e : Enc) : decEnc (encNum e) = e := by cases e <;> rfl
theorem decOp_opCode (o : Op) : decOp (opCode o) = o := by cases o <;> rfl
theorem decSrc_srcCode (s : Src) : decSrc (srcCode s) = s := by cases s <;> rfl
theorem decInterp_interpCode (i : Interp) : decInterp (interpCode i) = i := by cases i <;> rfl

section
variable (mem : Bytes)

/-- The shape tree as `AbiScanner` walks it: entry `i` of the shape
    section, its children the block `childOffset` / `childCount` give. -/
def decShapeAt : Nat → Nat → Sh
  | 0, i => .word i
  | f + 1, i =>
    let p := shapesPtr + 9 * i
    let ks := List.range' (i + shChildOffset mem p) (shChildCount mem p)
    match decEnc (shEncoding mem p) with
    | .word => .word i
    | .buffer => .buffer i (shLeadingBytes mem p) (ks.map (decShapeAt f))
    | .tuple => .tuple i (ks.map (decShapeAt f))
    | .array =>
      match ks with
      | j :: _ => .array i (decShapeAt f j)
      | [] => .array i (.word i)

/-- Operand `k` as `OperandLib` and `LiteralLib` read it. -/
def decOperand (k : Nat) : Operand :=
  let p := operandsPtr mem + 3 * k
  let s := opSource mem p
  ⟨decSrc s, decInterp (opInterp mem p), if s ≤ 2 then opIndex mem p else 0,
    if s = 3 then litData mem (literalsPtr mem + opIndex mem p) else []⟩

/-- The rule tree as `Engine` walks it: rule `r`, its operands the block
    `operandStart` / `operandCount` give, its children the block
    `childOffset` / `childCount` give. -/
def decRuleAt : Nat → Nat → Rule
  | 0, _ => .mk .equal [] []
  | f + 1, r =>
    let p := rulesPtr mem + 8 * r
    let n := ruOperandCount mem p
    let st := if n > 0 then ruOperandStart mem p else 0
    .mk (decOp (ruOperator mem p)) ((List.range' st n).map (decOperand mem))
      ((List.range' (r + ruChildOffset mem p) (ruChildCount mem p)).map (decRuleAt f))
end

/-- An operand with only the fields the packed format has: an index only for
    `Calldata`, `Length` and `ReturnData`, bytes only for a `Literal`. -/
def normOp (o : Operand) : Operand :=
  ⟨o.src, o.i, if srcCode o.src ≤ 2 then o.index else 0, if o.src = .literal then o.lit else []⟩

def normRules (rs : Array FRule) : Array FRule := rs.map fun r => { r with ops := r.ops.map normOp }

theorem normRules_get! (rs : Array FRule) (r : Nat) (hr : r < rs.size) :
    (normRules rs)[r]! = { rs[r]! with ops := rs[r]!.ops.map normOp } := by
  simp [normRules, hr]

theorem rkids_normRules (rs : Array FRule) (r : Nat) : rkids (normRules rs) r = rkids rs r := by
  unfold rkids
  have hs : (normRules rs).size = rs.size := by simp [normRules]
  rw [hs]
  apply List.filter_congr
  intro j hj
  simp only [List.mem_range] at hj
  simp [rpar, normRules, hj]

theorem kids_toRules (rs : Array FRule) (r : Nat) :
    kids (ruleNodes (toRules rs)) r = rkids rs r := by
  unfold kids rkids
  have hs : (ruleNodes (toRules rs)).size = rs.size := by simp [ruleNodes, toRules]
  rw [hs]
  apply List.filter_congr
  intro j hj
  simp only [List.mem_range] at hj
  simp [par, rpar, ruleNodes, toRules, hj, toRuleIn]

section
variable {ns : Array FNode} {rs : Array FRule} {b : Bytes} (junk : Bytes)

theorem pack_eq (h : pack ns rs = some b) :
    integrityOK ns rs ∧ b = packBuf ns (toRules rs) := by
  unfold pack at h
  split at h
  · next hI => simp only [Option.some.injEq] at h; exact ⟨hI, h.symm⟩
  · simp at h

/-- **The shapes decode to the tree the proofs are about.** -/
theorem pack_shapes (hin : InputOK ns rs) (h : pack ns rs = some b) :
    ∀ f i, i < ns.size → ns.size - i ≤ f → decShapeAt (b ++ junk) f i = build ns i := by
  obtain ⟨hI, rfl⟩ := pack_eq h
  have hp := packable_of_integrity hin hI
  have hb := hp.shapes.2.1
  intro f
  induction f with
  | zero => intro i hi hf; omega
  | succ f ih =>
    intro i hi hf
    obtain ⟨he, hl, -, -, -, hks, -, -⟩ := read_shape junk hp i hi
    have hks' : List.range' (i + shChildOffset (packBuf ns (toRules rs) ++ junk) (shapesPtr + 9 * i))
        (shChildCount (packBuf ns (toRules rs) ++ junk) (shapesPtr + 9 * i)) = kids ns i := by
      rw [hks]
      split
      · rfl
      · next h0 =>
        have := kids_length ns hb i
        exact (List.eq_nil_of_length_eq_zero (by omega)).symm
    have hmap : (kids ns i).map (decShapeAt (packBuf ns (toRules rs) ++ junk) f) = (kids ns i).map (build ns) := by
      apply List.map_congr_left
      intro j hj
      have := (mem_kids ns).mp hj
      exact ih j this.1 (by omega)
    simp only [decShapeAt]
    rw [hks', he, decEnc_encNum, hl, build_eq]
    cases enc' ns i
    · rfl
    · simp only [hmap]
    · simp only
      have hmem : ∀ j, j ∈ kids ns i → j < ns.size ∧ i < j := fun j hj =>
        let h := (mem_kids ns).mp hj; ⟨h.1, h.2.1⟩
      revert hmem
      cases kids ns i with
      | nil => intro _; rfl
      | cons j t =>
        intro hmem
        have := hmem j (by simp)
        simp only
        rw [ih j this.1 (by omega)]
    · simp only [hmap]

end

theorem take_drop_get {α : Type} [Inhabited α] {l m : List α} {st n : Nat}
    (h : (l.drop st).take n = m) {j : Nat} (hj : j < m.length) :
    st + j < l.length ∧ l[st + j]! = m[j]! := by
  have hlen : m.length ≤ n ∧ m.length ≤ l.length - st := by
    rw [← h]; simp; omega
  have hj' : st + j < l.length := by omega
  refine ⟨hj', ?_⟩
  have := congrArg (fun x : List α => x[j]!) h
  rw [← this]
  simp [hj', show j < n by omega]

theorem normOp_toOpIn (o : Operand) :
    (⟨decSrc (srcCode o.src), decInterp (interpCode o.i),
      if srcCode o.src ≤ 2 then o.index else 0,
      if srcCode o.src = 3 then o.lit else []⟩ : Operand) = normOp o := by
  cases o with
  | mk src i index lit =>
    cases src <;> cases i <;> simp [normOp, srcCode, decSrc, decInterp, interpCode]

section
variable {ns : Array FNode} {rs : Array FRule} {b : Bytes} (junk : Bytes)

/-- **The rules decode to the tree the proofs are about** (with the fields
    the format has, `normRules`). -/
local notation "MEM'" => packBuf ns (toRules rs) ++ junk

theorem pack_rules (hin : InputOK ns rs) (h : pack ns rs = some b) :
    ∀ f r, r < rs.size → rs.size - r ≤ f → decRuleAt (b ++ junk) f r = buildR (normRules rs) r := by
  obtain ⟨hI, rfl⟩ := pack_eq h
  have hp := packable_of_integrity hin hI
  have hb := hp.rulesBfs
  have hsz : (toRules rs).size = rs.size := by simp [toRules]
  intro f
  induction f with
  | zero => intro r hr hf; omega
  | succ f ih =>
    intro r hr hf
    have hr' : r < (toRules rs).size := by rw [hsz]; exact hr
    obtain ⟨hop, hcc, hks, hn, hblk⟩ := read_rule junk hp r hr'
    have hget : (toRules rs)[r] = toRuleIn rs[r] := by simp [toRules]
    have hget! : rs[r]! = rs[r] := by simp [hr]
    rw [hget] at hop hn hblk
    simp only [toRuleIn, List.length_map] at hop hn hblk
    -- the children
    have hks' : List.range' (r + ruChildOffset MEM' (rulesPtr MEM' + 8 * r)) (ruChildCount MEM' (rulesPtr MEM' + 8 * r)) =
        rkids rs r := by
      rw [hks, kids_toRules]
      split
      · rfl
      · next h0 =>
        have := kids_length (ruleNodes (toRules rs)) hb r
        rw [kids_toRules] at this
        exact (List.eq_nil_of_length_eq_zero (by omega)).symm
    -- the operands
    have hops : (List.range' (if (ruOperandCount MEM' (rulesPtr MEM' + 8 * r)) > 0 then
          ruOperandStart MEM' (rulesPtr MEM' + 8 * r) else 0) (ruOperandCount MEM' (rulesPtr MEM' + 8 * r))).map
          (decOperand MEM') = rs[r].ops.map normOp := by
      rw [hn]
      rw [hn] at hblk
      generalize (if rs[r].ops.length > 0 then ruOperandStart MEM' (rulesPtr MEM' + 8 * r) else 0)
        = st at hblk ⊢
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.length_map, List.length_range'] at h1
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
        have hj : j < (rs[r].ops.map toOpIn).length := by simp; omega
        obtain ⟨hk, hel⟩ := take_drop_get hblk hj
        have hel' : (allOps (toRules rs).toList)[st + j]'hk = toOpIn rs[r].ops[j] := by
          have hj' : j < rs[r].ops.length := by simpa using hj
          simpa [hk, hj'] using hel
        obtain ⟨hs, hi, hidx, hlit⟩ := read_operand junk hp (st + j) hk
        simp only [hel', toOpIn] at hs hi hidx hlit
        unfold decOperand
        simp only [hs, hi]
        rw [← normOp_toOpIn]
        congr 1
        · split
          · next h2 => exact hidx h2
          · rfl
        · split
          · next h3 => exact (hlit h3).2
          · rfl
    simp only [decRuleAt]
    rw [hops, hks', hop, decOp_opCode, buildR_eq, normRules_get! rs r hr, rkids_normRules, hget!]
    congr 1
    apply List.map_congr_left
    intro j hj
    have := (mem_rkids rs).mp hj
    exact ih j this.1 (by omega)

end

/-! ## `Integrity` accepts the decoded rules -/

section
variable (ns : Array FNode)

theorem normOp_src (o : Operand) : (normOp o).src = o.src := rfl
theorem normOp_i (o : Operand) : (normOp o).i = o.i := rfl

theorem normOp_index {o : Operand} (h : o.src = .calldata ∨ o.src = .length ∨ o.src = .returnData) :
    (normOp o).index = o.index := by
  rcases h with h | h | h <;> simp [normOp, h, srcCode]

theorem normOp_lit {o : Operand} (h : o.src = .literal) : (normOp o).lit = o.lit := by
  simp [normOp, h]

theorem normOp_default : normOp default = default := rfl

theorem shapeEnc_norm (o : Operand) : shapeEnc ns (normOp o) = shapeEnc ns o := by
  unfold shapeEnc; by_cases h : o.src = .calldata
  · simp [normOp_src, h, normOp_index (Or.inl h)]
  · simp [normOp_src, h]

theorem isArr_norm (o : Operand) : isArr ns (normOp o) = isArr ns o := by
  unfold isArr; by_cases h : o.src = .calldata
  · simp [normOp_src, h, normOp_index (Or.inl h)]
  · simp [normOp_src, h]

theorem isArr_index {o : Operand} (h : isArr ns o = true) : (normOp o).index = o.index := by
  unfold isArr at h; simp at h; exact normOp_index (Or.inl h.1)

theorem isKind_norm (sc : Scope) (o : Operand) (k : Char) :
    isKind ns sc (normOp o) k = isKind ns sc o k := by
  have hs : (isArr ns (normOp o) = true ∧ (normOp o).index ∈ sc.sliced) ↔
      (isArr ns o = true ∧ o.index ∈ sc.sliced) := by
    rw [isArr_norm]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, isArr_index ns h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (isArr_index ns h1).symm ▸ h2⟩
  have hi : (isArr ns (normOp o) = true ∧ (normOp o).index ∈ sc.iterated) ↔
      (isArr ns o = true ∧ o.index ∈ sc.iterated) := by
    rw [isArr_norm]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, isArr_index ns h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (isArr_index ns h1).symm ▸ h2⟩
  unfold isKind
  simp only [normOp_src, normOp_i, shapeEnc_norm, propext hs, propext hi]

theorem inScope_norm (sc : Scope) (o : Operand) : inScope ns sc (normOp o) = inScope ns sc o := by
  unfold inScope
  rw [normOp_src]
  cases h : o.src
  · simp only; rw [normOp_index (Or.inl h)]
  · simp only; rw [normOp_index (Or.inr (Or.inl h))]
  · rfl
  · simp only; rw [normOp_lit h]
  all_goals rfl

theorem isZeroLit_norm (o : Operand) : isZeroLit (normOp o) = isZeroLit o := by
  unfold isZeroLit; by_cases h : o.src = .literal
  · simp [normOp_src, h, normOp_lit h]
  · simp [normOp_src, h]

theorem matchK_norm (sc : Scope) : ∀ (ops : List Operand) (ks : List Char),
    matchK ns sc (ops.map normOp) ks = matchK ns sc ops ks
  | [], [] => rfl
  | [], '|' :: _ => rfl
  | [], c :: _ => by simp [matchK]
  | _ :: _, [] => rfl
  | o :: os, k :: ks => by
    by_cases hk : k = '|'
    · subst hk; simp only [List.map_cons, matchK]; rw [← List.map_cons, matchK_norm sc (o :: os) ks]
    · simp only [List.map_cons]
      rw [matchK.eq_5 _ _ _ _ _ _ hk, matchK.eq_5 _ _ _ _ _ _ hk, isKind_norm, matchK_norm sc os ks]

theorem getD_norm (ops : List Operand) (n : Nat) :
    (ops.map normOp).getD n default = normOp (ops.getD n default) := by
  rw [← normOp_default]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ops[n]? <;> rfl

theorem nodeOK_norm (sc : Scope) (op : Op) (ops : List Operand) (c : Nat) :
    Evaluate.nodeOK ns sc op (ops.map normOp) c ↔ Evaluate.nodeOK ns sc op ops c := by
  unfold Evaluate.nodeOK
  simp only [List.length_map, List.all_map, Function.comp_def, inScope_norm, isKind_norm,
    shapeEnc_norm, matchK_norm, getD_norm, normOp_i, isZeroLit_norm, ← List.map_drop]

theorem nextScope_norm (sc : Scope) (op : Op) (ops : List Operand)
    (hc : op = .some ∨ op = .every → ∀ o ∈ ops, o.src = .calldata) :
    nextScope ns sc op (ops.map normOp) = nextScope ns sc op ops := by
  unfold nextScope
  cases op
  case some | every =>
    simp only [List.map_map]
    congr 2
    apply List.map_congr_left
    intro o ho
    exact normOp_index (Or.inl (hc (by simp) o ho))
  case slice =>
    simp only [getD_norm, isArr_norm]
    split
    · next h => rw [isArr_index ns h]
    · rfl
  all_goals rfl

end

theorem normRules_get!' (rs : Array FRule) (r : Nat) :
    (normRules rs)[r]! = { rs[r]! with ops := rs[r]!.ops.map normOp } := by
  by_cases hr : r < rs.size
  · exact normRules_get! rs r hr
  · have h1 : (normRules rs)[r]! = default := by
      simp [normRules, hr]
    have h2 : rs[r]! = default := by simp [hr]
    rw [h1, h2]; rfl

theorem rpar_norm (rs : Array FRule) (j : Nat) : rpar (normRules rs) j = rpar rs j := by
  simp [rpar, normRules_get!']

theorem scopeF_norm (ns : Array FNode) (rs : Array FRule)
    (hc : ∀ j : Nat, (rs[j]! : FRule).op = Op.some ∨ (rs[j]! : FRule).op = Op.every →
      ∀ o ∈ (rs[j]! : FRule).ops, o.src = Src.calldata) :
    ∀ f i, scopeF ns (normRules rs) f i = scopeF ns rs f i
  | 0, _ => rfl
  | f + 1, i => by
    simp only [scopeF, rpar_norm, normRules_get!']
    rw [scopeF_norm ns rs hc f, nextScope_norm ns _ _ _ (hc _)]

/-- **`Integrity` accepts the decoded rules.** -/
theorem integrity_norm {ns : Array FNode} {rs : Array FRule} (h : integrityOK ns rs) :
    integrityOK ns (normRules rs) := by
  obtain ⟨hs, hsz, ha, hne, hrs, hbfs, hnode, hlit, hsum⟩ := h
  have hsize : (normRules rs).size = rs.size := by simp [normRules]
  have hc : ∀ j : Nat, (rs[j]! : FRule).op = Op.some ∨ (rs[j]! : FRule).op = Op.every →
      ∀ o ∈ (rs[j]! : FRule).ops, o.src = Src.calldata := by
    intro j hj o ho
    by_cases hjs : j < rs.size
    · have hn := hnode j hjs
      unfold Evaluate.nodeOK at hn
      rcases hj with hj | hj <;> rw [hj] at hn <;>
      · have := List.all_eq_true.mp hn.2.2.2.2 o ho
        simp only [isKind, decide_eq_true_eq] at this
        exact this.1.1
    · have : (rs[j]! : FRule) = default := by simp [hjs]
      rw [this] at ho; exact absurd ho List.not_mem_nil
  have hscope : ∀ i, scopeOf ns (normRules rs) i = scopeOf ns rs i := fun i =>
    scopeF_norm ns rs hc i i
  have hcc : ∀ i, rchildCount (normRules rs) i = rchildCount rs i := by
    intro i; unfold rchildCount; rw [hsize]; simp only [rpar_norm]
  refine ⟨hs, hsz, ha, by rw [hsize]; exact hne, by rw [hsize]; exact hrs, ?_, ?_, ?_, ?_⟩
  · intro i h1 hi; rw [hsize] at hi; rw [rpar_norm, rpar_norm]; exact hbfs i h1 hi
  · intro i hi
    rw [hsize] at hi
    rw [hscope, hcc, normRules_get!']
    exact (nodeOK_norm ns _ _ _ _).mpr (hnode i hi)
  · have he : ((normRules rs).toList.flatMap (·.ops)).filter (·.src = .literal) =
        ((rs.toList.flatMap (·.ops)).filter (·.src = .literal)).map normOp := by
      simp [normRules, List.flatMap_map, List.filter_map, Function.comp_def, normOp_src,
        List.map_flatMap, List.filter_flatMap]
      rfl
    unfold litOffsetsOK
    simp only [he, List.length_map, ← List.map_take, List.map_map]
    intro k hk
    have := hlit k hk
    have hl : ∀ o ∈ (((rs.toList.flatMap (·.ops)).filter (·.src = .literal)).take k),
        (fun o => 2 + o.lit.length) (normOp o) = (fun o => 2 + o.lit.length) o := by
      intro o ho
      have := (List.mem_filter.mp (List.mem_of_mem_take ho)).2
      simp only [decide_eq_true_eq] at this
      simp [normOp_lit this]
    rw [Function.comp_def, List.map_congr_left hl]; exact this
  · simpa [normRules, Function.comp_def] using hsum

/-! ## The capture flags -/

/-- Operands of the rules below `i` in the tree. -/
theorem captures_sub (rs : Array FRule) (j : Nat) : ∀ i, j ∈ captures (buildR rs i) →
    ∃ r : Nat, ∃ o ∈ (rs[r]! : FRule).ops, (o.src = .calldata ∨ o.src = .length) ∧ o.index = j := by
  intro i
  induction hm : rs.size - i using Nat.strongRecOn generalizing i with
  | _ m ih =>
    intro hj
    rw [buildR_eq] at hj
    unfold captures at hj
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
      have ho := List.mem_filter.mp ho
      exact ⟨i, o, ho.1, by simpa using ho.2, rfl⟩
    · obtain ⟨k, hk, hjk⟩ := mem_capturesAll.mp h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
      have := (mem_rkids rs).mp hc
      exact ih (rs.size - c) (by omega) c rfl hjk

/-- Every rule hangs below the root. -/
theorem captures_root (rs : Array FRule) (hb : rbfsOK rs) (j : Nat) : ∀ r, r < rs.size →
    j ∈ captures (buildR rs r) → j ∈ captures (buildR rs 0) := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr hj
    by_cases h0 : r = 0
    · rw [← h0]; exact hj
    · have hp := (hb r (by omega) hr).1
      refine ih (rpar rs r) hp (by omega) ?_
      rw [buildR_eq]
      exact captures_kid (List.mem_map.mpr ⟨r, (mem_rkids rs).mpr ⟨hr, hp, rfl⟩, rfl⟩) hj

/-- `IS_CAPTURED`, as `Packer` computes it from the flat operands, is the
    evaluator model's `capOf` the rule tree. -/
theorem captured_eq (rs : Array FRule) (hb : rbfsOK rs) (j : Nat) :
    captured (allOps (toRules rs).toList) j = capOf (buildR (normRules rs) 0) j := by
  have hbn : rbfsOK (normRules rs) := by
    intro i h1 hi
    rw [rpar_norm, rpar_norm]; exact hb i h1 (by simpa [normRules] using hi)
  rw [Bool.eq_iff_iff, capOf_iff, allOps_toRules]
  constructor
  · intro h
    simp only [captured, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨o, ho, hs, rfl⟩ := h
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    obtain ⟨r, hr, ho''⟩ := List.mem_flatMap.mp ho'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < rs.size := by simpa using hi
    have hsrc : o'.src = .calldata ∨ o'.src = .length := by
      simp only [toOpIn] at hs; cases h : o'.src <;> simp [h, srcCode] at hs ⊢
    refine captures_root _ hbn _ i (by simpa [normRules] using hi') ?_
    rw [buildR_eq, normRules_get! rs i hi']
    have e : rs[i]! = rs[i] := by simp [hi']
    have hm : normOp o' ∈ (rs[i]!.ops.map normOp) := by
      rw [e]; exact List.mem_map_of_mem (by simpa using ho'')
    have := captures_op (op := rs[i]!.op) (kids := (rkids (normRules rs) i).map (buildR (normRules rs)))
      hm hsrc
    rwa [normOp_index (by rcases hsrc with h | h <;> simp [h])] at this
  · intro h
    obtain ⟨r, o, ho, hs, rfl⟩ := captures_sub _ _ _ h
    rw [normRules_get!'] at ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    have hr : r < rs.size := Nat.lt_of_not_le fun hge => by
      have : rs[r]! = default := by simp [Nat.not_lt.mpr hge]
      rw [this] at ho'; exact absurd ho' List.not_mem_nil
    simp only [normOp_src] at hs
    simp only [captured, List.any_eq_true, decide_eq_true_eq]
    refine ⟨toOpIn o', List.mem_map_of_mem (List.mem_flatMap.mpr ⟨rs[r], by simp, ?_⟩), ?_, ?_⟩
    · simpa [hr] using ho'
    · simp only [toOpIn]; rcases hs with h | h <;> simp [h, srcCode]
    · rw [normOp_index (by rcases hs with h | h <;> simp [h])]; rfl

/-! ## The statement -/

/-- **What `Evaluator.pack` returns is what the proofs are about.** If
    `pack` returns bytes `b`, then reading `b` (followed by any memory) the
    way `AbiScanner` and `Engine` do gives the shape tree `build ns 0` and
    the rule tree `buildR (normRules rs) 0`, with the capture flags the
    evaluator model uses (`capOf`), and `Integrity` accepts that condition,
    which is the hypothesis of every evaluation theorem. -/
theorem pack_certain {ns : Array FNode} {rs : Array FRule} {b : Bytes} (hin : InputOK ns rs)
    (h : pack ns rs = some b) (junk : Bytes) :
    integrityOK ns (normRules rs) ∧
    decShapeAt (b ++ junk) ns.size 0 = build ns 0 ∧
    decRuleAt (b ++ junk) rs.size 0 = buildR (normRules rs) 0 ∧
    ∀ i < ns.size,
      shSelfCap (b ++ junk) (shapesPtr + 9 * i) = capOf (buildR (normRules rs) 0) i ∧
      shInnerCap (b ++ junk) (shapesPtr + 9 * i) =
        (build ns i).innerCap (capOf (buildR (normRules rs) 0)) := by
  obtain ⟨hI, hb⟩ := pack_eq h
  have hns : 0 < ns.size := Nat.pos_of_ne_zero hI.1.1
  have hrs : 0 < rs.size := Nat.pos_of_ne_zero hI.2.2.2.1
  refine ⟨integrity_norm hI, pack_shapes junk hin h ns.size 0 hns (by omega),
    pack_rules junk hin h rs.size 0 hrs (by omega), fun i hi => ?_⟩
  have hcap : captured (allOps (toRules rs).toList) = capOf (buildR (normRules rs) 0) :=
    funext (captured_eq rs hI.2.2.2.2.2.1)
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := read_shape junk (packable_of_integrity hin hI) i hi
  rw [hb, ← hcap]; exact ⟨h1, h2⟩

end ConditionPacking
