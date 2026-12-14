import Evaluate.Integrity
import Evaluate.Threading

/-!
# `Integrity._rule` on the tree

`rulesOK` checks the flat array node by node, each in the scope its parent
hands down. `tree_ok`: the tree `Packer` lays out (`buildR`) then satisfies
`TreeOK`: every node passes `_node`'s checks with its children's count, in
the scope of its parent, recursively. The theorems about evaluation assume
`TreeOK`.
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

section
variable (ns : Array FNode)

/-- Every node of the tree passes `Integrity._node` in the scope its parent
    hands down. -/
def TreeOK : Scope → Rule → Prop
  | sc, .mk op ops kids =>
    nodeOK ns sc op ops kids.length ∧ ∀ k ∈ kids, TreeOK (nextScope ns sc op ops) k
termination_by _ r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem ‹k ∈ kids›
  simp_wf; omega

theorem TreeOK_mk {sc : Scope} {op : Op} {ops : List Operand} {kids : List Rule} :
    TreeOK ns sc (.mk op ops kids) ↔
      nodeOK ns sc op ops kids.length ∧ ∀ k ∈ kids, TreeOK ns (nextScope ns sc op ops) k := by
  rw [TreeOK]

end

/-! ## Operand counts -/

theorem matchK_length (ns : Array FNode) (sc : Scope) :
    ∀ (ops : List Operand) (pat : List Char), matchK ns sc ops pat = true →
      ops.length ≤ (pat.filter (· ≠ '|')).length
  | [], _, _ => by simp
  | o :: os, '|' :: ps, h => by
    simp only [matchK] at h
    have := matchK_length ns sc (o :: os) ps h
    simpa using this
  | o :: os, p :: ps, h => by
    by_cases hp : p = '|'
    · subst hp
      simp only [matchK] at h
      have := matchK_length ns sc (o :: os) ps h
      simpa using this
    · have h' : isKind ns sc o p = true ∧ matchK ns sc os ps = true := by
        simpa [matchK, hp] using h
      have := matchK_length ns sc os ps h'.2
      simp [List.filter_cons, hp]; omega
  | _ :: _, [], h => by simp [matchK] at h
termination_by ops pat => ops.length + pat.length

theorem treeOK_waok (ns : Array FNode) : ∀ (sc : Scope) (r : Rule), TreeOK ns sc r → WAOK r
  | sc, .mk op ops kids, h => by
    rw [TreeOK_mk] at h
    rw [WAOK_mk]
    refine ⟨fun hop => ?_, fun k hk => treeOK_waok ns _ k (h.2 k hk)⟩
    subst hop
    have := h.1
    simp only [nodeOK] at this
    have hm := matchK_length ns sc ops _ this.2.2.2.1
    simpa using hm
termination_by _ r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem hk
  simp_wf; omega

/-! ## From the flat array -/

section
variable (ns : Array FNode) (rs : Array FRule)

theorem rkids_length (hb : rbfsOK rs) (i : Nat) : (rkids rs i).length = rchildCount rs i := by
  unfold rkids rchildCount
  congr 1
  apply List.filter_congr
  intro j hj
  simp only [List.mem_range] at hj
  by_cases h0 : j = 0
  · subst h0; simp
  · have := (hb j (by omega) hj).1
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨_, h⟩; exact ⟨by omega, h⟩

theorem scopeF_eq (hb : rbfsOK rs) : ∀ (f i : Nat), i < rs.size → i ≤ f →
    scopeF ns rs f i = scopeOf ns rs i := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro i hi hf
    unfold scopeOf
    cases f with
    | zero => have : i = 0 := by omega
              subst this; simp [scopeF]
    | succ f =>
      cases i with
      | zero => simp [scopeF]
      | succ i =>
        simp only [scopeF, Nat.add_one_ne_zero, ite_false]
        have hp := (hb (i + 1) (by omega) hi).1
        rw [ih f (by omega) _ (by omega) (by omega), ih i (by omega) _ (by omega) (by omega)]

theorem scopeOf_kid (hb : rbfsOK rs) {i j : Nat} (hj : j ∈ rkids rs i) :
    scopeOf ns rs j = nextScope ns (scopeOf ns rs i) rs[i]!.op rs[i]!.ops := by
  obtain ⟨hjs, hij, hp⟩ := (mem_rkids rs).mp hj
  conv => lhs; unfold scopeOf
  cases j with
  | zero => omega
  | succ j =>
    simp only [scopeF, Nat.add_one_ne_zero, ite_false, hp]
    rw [scopeF_eq ns rs hb j i (by omega) (by omega)]

theorem tree_ok_at (hok : rulesOK ns rs) (i : Nat) (hi : i < rs.size) :
    TreeOK ns (scopeOf ns rs i) (buildR rs i) := by
  rw [buildR_eq, TreeOK_mk]
  refine ⟨?_, ?_⟩
  · rw [List.length_map, rkids_length rs hok.2.2.1]; exact hok.2.2.2.1 i hi
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    rw [← scopeOf_kid ns rs hok.2.2.1 hj]
    have := (mem_rkids rs).mp hj
    exact tree_ok_at hok j this.1
termination_by rs.size - i
decreasing_by have := (mem_rkids rs).mp hj; omega

/-- **The tree `Integrity` accepted.** -/
theorem tree_ok (hok : rulesOK ns rs) : TreeOK ns rootScope (buildR rs 0) := by
  have h0 : 0 < rs.size := by have := hok.1; omega
  have := tree_ok_at ns rs hok 0 h0
  rwa [show scopeOf ns rs 0 = rootScope by simp [scopeOf, scopeF]] at this

end

end Evaluate
