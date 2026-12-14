import Typing.Spec
import Typing.Util

/-!
# The spec and the contract agree

`integrity_spec`: `Evaluate.integrityOK` (the transcription of
`Integrity.enforce`, tested against `Evaluator.pack`) holds exactly when the
spec transcription `IntegritySpec` does. So `Integrity.sol` implements
`specs/integrity.md`, no more and no less.

Pieces: breadth-first order (`bfs_iff`), ancestors (`anc_iff`), the scope
`_rule` computes top-down against the spec's ancestors (`scope_iff`), the
enclosing Arrays `_shapes` records (`encl_iff`), the kind letters of `_is`
(`isKind_*`), the pattern strings of `_match` (`match_*`), and per node
(`node_iff`) and per shape (`shapes_iff`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Typing
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

/-! ## Order and ancestors -/

theorem bfs_iff (p : Nat → Nat) (n : Nat) :
    BFS p n ↔ ∀ i, 1 ≤ i → i < n → p i < i ∧ (i = 1 ∨ p (i - 1) ≤ p i) := by
  unfold BFS
  constructor
  · intro h i h1 hi
    have := h i h1 hi
    refine ⟨this.1, ?_⟩
    by_cases hi1 : i = 1
    · exact .inl hi1
    · exact .inr (this.2 (by omega))
  · intro h i h1 hi
    have := h i h1 hi
    refine ⟨this.1, fun h2 => ?_⟩
    rcases this.2 with h3 | h3
    · omega
    · exact h3

theorem anc_iff {p : Nat → Nat} {a i : Nat} : Anc p a i ↔ 0 < i ∧ (a = p i ∨ Anc p a (p i)) := by
  constructor
  · intro h
    cases h with
    | parent h0 => exact ⟨h0, .inl rfl⟩
    | up h0 h => exact ⟨h0, .inr h⟩
  · rintro ⟨h0, rfl | h⟩
    · exact .parent h0
    · exact .up h0 h

theorem not_anc_zero {p : Nat → Nat} {a : Nat} : ¬Anc p a 0 := by
  intro h; have := (anc_iff.mp h).1; omega

theorem children_length_eq (p : Nat → Nat) (n i : Nat) :
    (children p n i).length = ((List.range n).filter (fun j => decide (1 ≤ j ∧ p j = i))).length := by
  unfold children
  congr 1

theorem mem_children {p : Nat → Nat} {n i j : Nat} : j ∈ children p n i ↔ j < n ∧ 0 < j ∧ p j = i := by
  simp [children]

/-! ## Scope: `_rule`'s top-down scopes are the spec's ancestors -/

section
variable (ns : Array FNode) (rs : Array FRule)

theorem scopeOf_zero : scopeOf ns rs 0 = rootScope := by simp [scopeOf, scopeF]

theorem scopeOf_succ (hb : rbfsOK rs) {i : Nat} (h1 : 0 < i) (hi : i < rs.size) :
    scopeOf ns rs i = nextScope ns (scopeOf ns rs (rpar rs i)) rs[rpar rs i]!.op rs[rpar rs i]!.ops := by
  apply scopeOf_kid ns rs hb
  have := (hb i h1 hi).1
  exact (mem_rkids rs).mpr ⟨hi, this, rfl⟩

/-- The scope `_rule` hands node `i` is the spec's: the Arrays iterated and
    sliced by its ancestors, and whether one of them is a `Call`. -/
theorem scope_iff (hb : rbfsOK rs) : ∀ i, i < rs.size →
    (∀ b, b ∈ (scopeOf ns rs i).iterated ↔ Iterated rs i b) ∧
    (∀ b, b ∈ (scopeOf ns rs i).sliced ↔ Sliced ns rs i b) ∧
    ((scopeOf ns rs i).returnData = true ↔ InCall rs i) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0
      rw [scopeOf_zero]
      refine ⟨fun b => ?_, fun b => ?_, ?_⟩ <;>
        simp [rootScope, Iterated, Sliced, InCall, not_anc_zero]
    · have h1 : 0 < i := by omega
      have hp := (hb i h1 hi).1
      obtain ⟨ihi, ihs, ihr⟩ := ih (rpar rs i) hp (by omega)
      rw [scopeOf_succ ns rs hb h1 hi]
      generalize hq : rpar rs i = q at ihi ihs ihr
      have hanc : ∀ a, Anc (rpar rs) a i ↔ a = q ∨ Anc (rpar rs) a q := by
        intro a; rw [anc_iff, hq]; simp [h1]
      have hex : ∀ (X : Nat → Prop), (∃ a, Anc (rpar rs) a i ∧ X a) ↔ X q ∨ ∃ a, Anc (rpar rs) a q ∧ X a := by
        intro X; simp only [hanc]
        constructor
        · rintro ⟨a, rfl | h, hx⟩
          · exact .inl hx
          · exact .inr ⟨a, h, hx⟩
        · rintro (hx | ⟨a, h, hx⟩)
          · exact ⟨q, .inl rfl, hx⟩
          · exact ⟨a, .inr h, hx⟩
      refine ⟨fun b => ?_, fun b => ?_, ?_⟩
      · unfold Iterated; rw [hex]; rw [← Iterated, ← ihi]
        unfold nextScope
        cases hop : rs[q]!.op <;> simp
      · unfold Sliced; rw [hex]; rw [← Sliced, ← ihs]
        unfold nextScope
        cases hop : rs[q]!.op <;> simp [isArr, OfArray, @eq_comm _ b]
      · unfold InCall; rw [hex]; rw [← InCall, ← ihr]
        unfold nextScope
        cases hop : rs[q]!.op <;> simp

end

/-! ## Enclosing Arrays and shapes -/

section
variable (ns : Array FNode)

/-- `_shapes`' `arrays` bitmask: the Arrays among a shape's ancestors. -/
theorem encl_iff (hb : bfsOK ns) : ∀ j, j < ns.size → ∀ a,
    a ∈ encl ns j ↔ Anc (par ns) a j ∧ enc' ns a = .array := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj a
    by_cases h0 : j = 0
    · subst h0; simp [encl, enclF, not_anc_zero]
    · have hp := (hb j (by omega) hj).1
      rw [encl_step ns hb (by omega) hj, anc_iff]
      have := ih (par ns j) hp (by omega) a
      by_cases ha : enc' ns (par ns j) = .array
      · simp only [ha, ite_true, List.mem_append, List.mem_singleton, this]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨⟨by omega, .inl rfl⟩, ha⟩
          · exact ⟨⟨by omega, .inr h1⟩, h2⟩
        · rintro ⟨⟨-, rfl | h1⟩, h2⟩
          · exact .inl rfl
          · exact .inr ⟨h1, h2⟩
      · simp only [ha, List.mem_append, this]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · simp at h
          · exact ⟨⟨by omega, .inr h1⟩, h2⟩
        · rintro ⟨⟨-, rfl | h1⟩, h2⟩
          · exact absurd h2 ha
          · exact .inr ⟨h1, h2⟩

theorem childCount_eq (i : Nat) : childCount ns i = (shKids ns i).length := by
  unfold childCount shKids children
  congr 1

/-- §1 and §2: `_shapes` accepts exactly what the spec allows. -/
theorem shapes_iff : ShapesSpec ns ↔ shapesOK ns ∧ ns.size ≤ 65535 ∧ arraysOK ns := by
  unfold ShapesSpec shapesOK arraysOK
  rw [bfs_iff]
  constructor
  · rintro ⟨h1, h2, hb, hroot, hn, ha⟩
    refine ⟨⟨by omega, hb, fun i hi => ?_⟩, h2, ha⟩
    have hni := hn i hi
    unfold Scan.nodeOK
    simp only [childCount_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ShapeNode at hni; split at hni <;> simp_all
    · unfold ShapeNode at hni; split at hni <;> simp_all <;> exact List.length_pos_iff.mpr hni
    · unfold ShapeNode at hni; split at hni <;> simp_all
    · split
      · subst_vars; exact hroot
      · rename_i hi0
        have hp := (hb i (by omega) hi).1
        have hmem : i ∈ shKids ns (par ns i) := mem_children.mpr ⟨hi, by omega, rfl⟩
        have hpn := hn (par ns i) (by omega)
        by_cases hpb : enc' ns (par ns i) = .buffer
        · refine .inr ?_
          unfold ShapeNode at hpn
          rw [hpb] at hpn
          simp only at hpn
          rcases hpn with hpn | ⟨hl, hc⟩ | ⟨hl, hc⟩
          · rw [hpn] at hmem; simp at hmem
          · rw [iteT hl]; exact hc i hmem
          · rw [iteF (by omega)]; exact hc i hmem
        · exact .inl hpb
  · rintro ⟨⟨h1, hb, hn⟩, h2, ha⟩
    refine ⟨by omega, h2, hb, ?_, fun j hj => ?_, ha⟩
    · have := hn 0 (by omega); unfold Scan.nodeOK at this; simpa using this.2.2.2
    · have hnj := hn j hj
      unfold Scan.nodeOK at hnj
      simp only [childCount_eq] at hnj
      obtain ⟨hw, ht, har, -⟩ := hnj
      unfold ShapeNode
      split
      · rename_i he; simpa [he] using hw
      · rename_i he; simp only [he] at ht; simp at ht; exact List.ne_nil_of_length_pos ht
      · rename_i he; simpa [he] using har
      · rename_i he
        have hkid : ∀ c ∈ shKids ns j, enc' ns (par ns c) = .buffer ∧ par ns c = j ∧
            (if childCount ns (par ns c) = 1 then enc' ns c = .tuple ∨ enc' ns c = .word
             else enc' ns c = .buffer ∧ childCount ns c ≤ 1) := by
          intro c hc
          obtain ⟨hcs, hc0, hpc⟩ := mem_children.mp hc
          have := hn c hcs
          unfold Scan.nodeOK at this
          simp only [show c ≠ 0 by omega, ite_false] at this
          refine ⟨hpc ▸ he, hpc, ?_⟩
          rcases this.2.2.2 with h | h
          · exact absurd (hpc ▸ he) h
          · exact h
        rcases hl : (shKids ns j).length with _ | _ | m
        · exact .inl (List.eq_nil_of_length_eq_zero hl)
        · refine .inr (.inl ⟨rfl, fun c hc => ?_⟩)
          obtain ⟨-, hpc, h⟩ := hkid c hc
          rw [hpc, childCount_eq, hl, iteT rfl] at h; exact h
        · refine .inr (.inr ⟨by omega, fun c hc => ?_⟩)
          obtain ⟨-, hpc, h⟩ := hkid c hc
          rw [hpc, childCount_eq, hl, iteF (by omega), childCount_eq] at h; exact h

end

/-! ## Kinds, operand scope, operators -/

section
variable (ns : Array FNode) (rs : Array FRule) (i : Nat) (sc : Scope)
  (hit : ∀ b, b ∈ sc.iterated ↔ Iterated rs i b)
  (hsl : ∀ b, b ∈ sc.sliced ↔ Sliced ns rs i b)
  (hrd : sc.returnData = true ↔ InCall rs i)

include hsl in
theorem isKind_b (o : Operand) : isKind ns sc o 'b' = true ↔ ByteOperand ns (Sliced ns rs i) o := by
  simp only [ByteOperand, OfArray, ← hsl]
  simp [isKind, isArr, Decidable.imp_iff_not_or]

theorem isKind_w (o : Operand) : isKind ns sc o 'w' = true ↔ WordOperand ns o := by
  unfold isKind WordOperand shapeEnc
  by_cases h : o.src = .calldata
  · simp only [h, ite_true]; cases enc' ns o.index <;> simp
  · simp [h]

theorem isKind_u (o : Operand) :
    isKind ns sc o 'u' = true ↔ WordOperand ns o ∧ o.i = .uint := by
  rw [← isKind_w ns sc]; simp [isKind]

theorem isKind_n (o : Operand) :
    isKind ns sc o 'n' = true ↔ WordOperand ns o ∧ (o.i = .uint ∨ o.i = .int) := by
  rw [← isKind_w ns sc]; simp only [isKind]; cases o.i <;> simp

include hsl in
theorem isKind_v (o : Operand) :
    isKind ns sc o 'v' = true ↔ (o.i = .raw → ByteOperand ns (Sliced ns rs i) o) ∧
      (o.i ≠ .raw → WordOperand ns o) := by
  rw [← isKind_w ns sc, ← isKind_b ns rs i sc hsl]
  simp only [isKind]; cases o.i <;> simp

include hit in
theorem isKind_c (o : Operand) :
    isKind ns sc o 'c' = true ↔ o.src = .calldata ∧ o.i = .raw ∧
      ¬(enc' ns o.index = .array ∧ Iterated rs i o.index) := by
  simp only [← hit]
  by_cases h : o.src = .calldata <;> simp [h, isKind, isArr, Decidable.imp_iff_not_or]

include hit hrd in
theorem inScope_iff (hencl : ∀ j < ns.size, ∀ a, a ∈ encl ns j ↔ Anc (par ns) a j ∧ enc' ns a = .array)
    (o : Operand) : inScope ns sc o = true ↔ OperandInScope ns rs i o := by
  unfold inScope OperandInScope
  have hall : o.index < ns.size → (((encl ns o.index).all fun x => decide (x ∈ sc.iterated)) = true ↔
      ∀ a, Anc (par ns) a o.index → enc' ns a = .array → Iterated rs i a) := by
    intro hlt
    simp only [List.all_eq_true, decide_eq_true_eq, hencl _ hlt, hit]
    constructor
    · intro h a h1 h2; exact h a ⟨h1, h2⟩
    · intro h a ⟨h1, h2⟩; exact h a h1 h2
  rcases o with ⟨src, oi, idx, lit⟩
  simp only at hall ⊢
  cases src <;> simp only [reduceCtorEq, false_or, or_false, false_imp_iff, true_imp_iff,
    and_true, true_and, decide_eq_true_eq, hrd]
  · exact ⟨fun ⟨h1, h3⟩ => ⟨h1, (hall h1).mp h3⟩, fun ⟨h1, h3⟩ => ⟨h1, (hall h1).mpr h3⟩⟩
  · exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, (hall h1).mp h3⟩, h2⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, (hall h1).mpr h3⟩⟩
end

section
variable (ns : Array FNode) (rs : Array FRule) (i : Nat) (sc : Scope)
  (hit : ∀ b, b ∈ sc.iterated ↔ Iterated rs i b)
  (hsl : ∀ b, b ∈ sc.sliced ↔ Sliced ns rs i b)
  (hrd : sc.returnData = true ↔ InCall rs i)
  (hencl : ∀ j < ns.size, ∀ a, a ∈ encl ns j ↔ Anc (par ns) a j ∧ enc' ns a = .array)

theorem zeroLit_iff (o : Operand) : isZeroLit o = true ↔ ZeroLiteral o := by
  simp [isZeroLit, ZeroLiteral]

/-! The pattern strings of `_match`, as operand counts and positions. -/

include hsl in
theorem match_vv (ops : List Operand) :
    matchK ns sc ops "vv".toList = true ↔ ops.length = 2 ∧
      ∀ m < 2, ((ops.getD m default).i = .raw → ByteOperand ns (Sliced ns rs i) (ops.getD m default)) ∧
        ((ops.getD m default).i ≠ .raw → WordOperand ns (ops.getD m default)) := by
  rw [show "vv".toList = ['v', 'v'] from rfl]
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, ops⟩⟩⟩ <;>
    simp [matchK, Nat.forall_lt_succ_right, isKind_v ns rs i sc hsl]

include hsl in
theorem match_bbb (ops : List Operand) :
    matchK ns sc ops "bbb".toList = true ↔ ops.length = 3 ∧
      ∀ o ∈ ops, ByteOperand ns (Sliced ns rs i) o := by
  rw [show "bbb".toList = ['b', 'b', 'b'] from rfl]
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, ops⟩⟩⟩⟩ <;>
    simp [matchK, isKind_b ns rs i sc hsl]

include hit in
theorem match_slice (ops : List Operand) :
    matchK ns sc ops "cn|n".toList = true ↔ (ops.length = 2 ∨ ops.length = 3) ∧
      isKind ns sc (ops.getD 0 default) 'c' = true ∧
      ∀ m, 1 ≤ m → m < ops.length → WordOperand ns (ops.getD m default) ∧
        ((ops.getD m default).i = .uint ∨ (ops.getD m default).i = .int) := by
  rw [show "cn|n".toList = ['c', 'n', '|', 'n'] from rfl]
  have hfa : ∀ (P : Nat → Prop) (n : Nat), (∀ m, 1 ≤ m → m < n + 1 → P m) ↔ ∀ m < n, P (m + 1) := by
    intro P n
    constructor
    · intro h m hm; exact h (m + 1) (by omega) (by omega)
    · intro h m h1 hm; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact h m' (by omega)
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, ops⟩⟩⟩⟩ <;>
    simp [matchK, isKind_n ns sc, hfa, Nat.forall_lt_succ_right] <;> omega

include hsl in
theorem match_ratio (ops : List Operand) :
    matchK ns sc ops "uuuu|uu|ub|ub".toList = true ↔
      (ops.length = 4 ∨ ops.length = 6 ∨ ops.length = 8 ∨ ops.length = 10) ∧
      ∀ m < ops.length, if m = 7 ∨ m = 9 then ByteOperand ns (Sliced ns rs i) (ops.getD m default)
        else WordOperand ns (ops.getD m default) ∧ (ops.getD m default).i = .uint := by
  rw [show "uuuu|uu|ub|ub".toList = ['u', 'u', 'u', 'u', '|', 'u', 'u', '|', 'u', 'b', '|', 'u', 'b']
    from rfl]
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7,
    _ | ⟨o8, _ | ⟨o9, _ | ⟨o10, ops⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [matchK, isKind_u ns sc, isKind_b ns rs i sc hsl, Nat.forall_lt_succ_right, and_assoc] <;>
    omega

include hsl in
theorem match_allow (ops : List Operand) :
    matchK ns sc ops "wu|uu|ub".toList = true ↔ (ops.length = 2 ∨ ops.length = 4 ∨ ops.length = 6) ∧
      WordOperand ns (ops.getD 0 default) ∧
      ∀ m, 1 ≤ m → m < ops.length → if m = 5 then ByteOperand ns (Sliced ns rs i) (ops.getD m default)
        else WordOperand ns (ops.getD m default) ∧ (ops.getD m default).i = .uint := by
  rw [show "wu|uu|ub".toList = ['w', 'u', '|', 'u', 'u', '|', 'u', 'b'] from rfl]
  have hfa : ∀ (P : Nat → Prop) (n : Nat), (∀ m, 1 ≤ m → m < n + 1 → P m) ↔ ∀ m < n, P (m + 1) := by
    intro P n
    constructor
    · intro h m hm; exact h (m + 1) (by omega) (by omega)
    · intro h m h1 hm; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; exact h m' (by omega)
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, ops⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [matchK, isKind_u ns sc, isKind_w ns sc, isKind_b ns rs i sc hsl, hfa,
      Nat.forall_lt_succ_right, and_assoc] <;> omega

include hit hsl hrd hencl in
/-- One rule node: `_node` accepts exactly what §1, §3, §4 and §5 allow. -/
theorem node_iff : Evaluate.nodeOK ns sc rs[i]!.op rs[i]!.ops (ruleKids rs i) ↔ NodeSpec ns rs i := by
  have hb := fun o => isKind_b ns rs i sc hsl o
  have hw := fun o => isKind_w ns sc o
  have hu := fun o => isKind_u ns sc o
  have hn := fun o => isKind_n ns sc o
  have hv := fun o => isKind_v ns rs i sc hsl o
  have hc := fun o => isKind_c ns rs i sc hit o
  have hs := fun o => inScope_iff ns rs i sc hit hrd hencl o
  unfold Evaluate.nodeOK NodeSpec
  simp only [List.all_eq_true, hs]
  generalize rs[i]!.ops = ops
  generalize ruleKids rs i = k
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  cases hop : rs[i]!.op <;> dsimp only
  case and | or => simp [List.length_eq_zero_iff]; omega
  case some | every =>
    have h1 : ∀ o : Operand, (isKind ns sc o 'c' = true ∧ shapeEnc ns o = .array) ↔
        o.src = .calldata ∧ o.i = .raw ∧ enc' ns o.index = .array ∧ ¬Iterated rs i o.index := by
      intro o; rw [hc]; unfold shapeEnc
      by_cases h : o.src = .calldata <;> simp [h]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, h2 h3⟩
      · rintro ⟨h1, h3, h2⟩; exact ⟨⟨h1, fun _ => h2⟩, h3⟩
    simp only [decide_eq_true_eq, h1, Nat.pos_iff_ne_zero, ne_eq, Nat.one_le_iff_ne_zero]
  case slice =>
    simp only [decide_eq_true_eq, match_slice ns rs i sc hit, hc]
    unfold shapeEnc
    generalize ops.getD 0 default = t
    by_cases ht : t.src = .calldata
    · simp only [ht, ite_true, true_and]
      cases enc' ns t.index <;> simp [and_assoc]
    · simp [ht]
  case equal | greaterThan | lessThan =>
    simp only [decide_eq_true_eq, match_vv ns rs i sc hsl]
    cases h0 : (ops.getD 0 default).i <;> simp [and_assoc, and_comm, and_left_comm]
  case bitmask =>
    simp only [decide_eq_true_eq, match_bbb ns rs i sc hsl]
  case withinRatio =>
    simp only [decide_eq_true_eq, match_ratio ns rs i sc hsl, zeroLit_iff,
      Classical.not_and_iff_not_or_not, and_assoc]
  case withinAllowance =>
    simp only [decide_eq_true_eq, match_allow ns rs i sc hsl]
    exact ⟨fun ⟨a, ⟨b, c, d⟩, e⟩ => ⟨a, b, c, e, d⟩, fun ⟨a, b, c, e, d⟩ => ⟨a, ⟨b, c, d⟩, e⟩⟩
  case call =>
    simp only [hu, hb]
    have hd : (∀ x ∈ ops.drop 2, isKind ns sc x 'v' = true) ↔ ∀ m, 2 ≤ m → m < ops.length →
        ByteOperand ns (Sliced ns rs i) (ops.getD m default) ∨
          WordOperand ns (ops.getD m default) ∧
            ((ops.getD m default).i = .uint ∨ (ops.getD m default).i = .int) := by
      have hv' : ∀ o, isKind ns sc o 'v' = true ↔ ByteOperand ns (Sliced ns rs i) o ∨
          WordOperand ns o ∧ (o.i = .uint ∨ o.i = .int) := by
        intro o; rw [hv]; unfold ByteOperand
        cases o.i <;> simp
      simp only [hv']
      constructor
      · intro h m h2 hm
        apply h
        rw [List.mem_iff_getElem]
        refine ⟨m - 2, by simp; omega, ?_⟩
        rw [List.getElem_drop]
        simp [List.getD, show 2 + (m - 2) = m by omega, List.getElem?_eq_getElem hm]
      · intro h x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        rw [List.getElem_drop]
        have := h (2 + j) (by omega) (by simp at hj; omega)
        simpa [List.getD, List.getElem?_eq_getElem (show 2 + j < ops.length by simp at hj; omega)]
          using this
    rw [hd]
    exact ⟨fun ⟨a, b, ⟨c, d⟩, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, ⟨c, d⟩, e, f⟩⟩
end

/-! ## The whole condition -/

theorem rchildCount_eq (rs : Array FRule) (i : Nat) : rchildCount rs i = ruleKids rs i := by
  unfold rchildCount ruleKids children
  congr 1

/-- §1, §3 to §5: `_rule` accepts exactly what the spec allows (given the
    shapes in breadth-first order, which `_shapes` checks first). -/
theorem rules_iff (ns : Array FNode) (rs : Array FRule) (hsb : bfsOK ns) :
    rulesOK ns rs ↔ RulesSpec ns rs := by
  have hencl := encl_iff ns hsb
  unfold rulesOK RulesSpec litOffsetsOK
  rw [bfs_iff]
  constructor
  · rintro ⟨h1, h2, hb, hn, hl, hs⟩
    refine ⟨by omega, h2, hb, fun i hi => ?_, hs, hl⟩
    obtain ⟨hit, hsl, hrd⟩ := scope_iff ns rs hb i hi
    rw [← node_iff ns rs i _ hit hsl hrd hencl, ← rchildCount_eq]
    exact hn i hi
  · rintro ⟨h1, h2, hb, hn, hs, hl⟩
    refine ⟨by omega, h2, hb, fun i hi => ?_, hl, hs⟩
    obtain ⟨hit, hsl, hrd⟩ := scope_iff ns rs hb i hi
    rw [rchildCount_eq, node_iff ns rs i _ hit hsl hrd hencl]
    exact hn i hi

/-- **The contract implements the spec.** `Integrity.enforce` (as
    transcribed: `integrityOK`) accepts a condition if and only if it
    satisfies `specs/integrity.md` (`IntegritySpec`). -/
theorem integrity_spec (ns : Array FNode) (rs : Array FRule) :
    integrityOK ns rs ↔ IntegritySpec ns rs := by
  unfold integrityOK IntegritySpec
  rw [shapes_iff]
  constructor
  · rintro ⟨hs, h2, ha, hr⟩
    exact ⟨⟨hs, h2, ha⟩, (rules_iff ns rs hs.2.1).mp hr⟩
  · rintro ⟨⟨hs, h2, ha⟩, hr⟩
    exact ⟨hs, h2, ha, (rules_iff ns rs hs.2.1).mpr hr⟩

end Typing
