import Typing.Fault

/-!
# Well-typed conditions go wrong only on the data

**`malformed_cause`**: for every condition `Integrity` accepts and every
value `v` its shapes describe, if the rules evaluated on `v`
(`evaluateSpec`, which `Engine.evaluate` on `v`'s calldata equals by
`evaluate_faithful`) end in `Malformed`, then some node of the rule tree,
reached with its scope, its open `Slice` windows and its return data, reads
one of the data-dependent cases (`SpecFault`):

* a `Calldata` / `Length` operand on a node below a variant branch that
  does not fit its bytes (`ClearedAt`: the branch's bytes are no value it
  describes); never an Array element out of range, never anything else;
* or one of the cases of `specs/integrity.md` §6 (`Fault`: word widths,
  addresses, selector width, `Bitmask` lengths, return index), or `Slice`
  bounds outside the length they cut.

`evaluate_malformed_cause`: the same for `Engine.evaluate` on calldata.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Typing
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

section
variable (E : Env) (R : Sh) (v : Val)

/-- A `Calldata` / `Length` operand of the node whose component is missing
    because a variant branch on the way does not fit. -/
def ClearedOperand (ops : List Operand) (S : SpecSt) : Prop :=
  ∃ o ∈ ops, (o.src = .calldata ∨ o.src = .length) ∧ ClearedAt S.β o.index R v

/-- `Fault` with `Unread` made precise on the value: a cleared variant
    branch. -/
def SpecFault (op : Op) (ops : List Operand) (S : SpecSt) (ret : List Nat) : Prop :=
  let Rd := (spec R v).reads S ret
  ClearedOperand R v ops S ∨ BadReturnIndex ops Rd ∨ BadWidth E op ops Rd ∨ BadAddress E op ops Rd ∨
  BadSelector E op ops Rd ∨ BadBitmask E op ops Rd ∨ BadBounds E op ops Rd

end

section
variable {ns : Array FNode} (hok : shapesOK ns) {v : Val} (hd : Desc (build ns 0) v)
include hok hd

/-- On the value, an operand reads nothing only below a variant branch that
    does not fit. -/
theorem unread_cleared {sc : Scope} {W : List Nat} {S : SpecSt} {ret : List Nat} {ops : List Operand}
    (hi : Inv (build ns 0) v sc.iterated W S) (hin : ops.all (inScope ns sc) = true)
    (hu : Unread ops ((spec (build ns 0) v).reads S ret)) : ClearedOperand (build ns 0) v ops S := by
  obtain ⟨-, -, hn⟩ := integrity_wf ns hok
  obtain ⟨o, ho, hs, hr⟩ := hu
  refine ⟨o, ho, hs, ?_⟩
  have hsc : o.index ∈ scopeIds sc.iterated (build ns 0) := by
    have := List.all_eq_true.mp hin o ho
    unfold inScope at this
    rcases hs with hs | hs <;> rw [hs] at this <;> simp only [decide_eq_true_eq] at this <;>
      exact inScope_tree ns hok _ _ this.1 (fun a ha => by simpa using List.all_eq_true.mp this.2.2 a ha)
  have hnone : compAt S.β o.index (build ns 0) v = none := by
    simp only [Mem.reads, spec] at hr
    rcases hr with hr | hr <;> simpa using hr
  obtain ⟨t, ht, hid⟩ := node_of_scope hsc
  have hrange : InRange S.β t.id (build ns 0) v := by
    intro a e hs' he vs hc
    exact hi.beta a (scope_elem hn hs' he (hid ▸ hsc)) vs hc
  rcases comp_or_cleared S.β ht v hn hd hrange with ⟨c, hc⟩ | hc
  · rw [hid, hnone] at hc; simp at hc
  · rw [hid] at hc; exact hc

/-- **Progress, on the value.** -/
theorem malformed_cause (E : Env) {rs : Array FRule} (hrs : rulesOK ns rs) {cons c : List Entry}
    (h : evaluateSpec E (build ns 0) v (buildR rs 0) cons = some (.malformed, c)) :
    ∃ sc W op ops kids S ret, At ns rootScope [] (buildR rs 0) sc W (.mk op ops kids) ∧
      Inv (build ns 0) v sc.iterated W S ∧ (sc.returnData = true → ret ≠ []) ∧
      SpecFault E (build ns 0) v op ops S ret := by
  unfold evaluateSpec at h
  cases he : eval E (spec (build ns 0) v) [] (buildR rs 0) SpecSt.init cons with
  | none => simp [he] at h
  | some p =>
    obtain ⟨st, S', c'⟩ := p
    simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have ht := tree_ok ns rs hrs
    obtain ⟨sc, W, r', S, ret, hat, hi, hret, hl⟩ :=
      eval_mal E hok v [] _ rootScope [] SpecSt.init cons ht (inv_init _ v) (by simp [rootScope]) he
    rcases r' with ⟨op, ops, kids⟩
    have hok' := (hat.treeOK ht)
    rw [TreeOK_mk] at hok'
    have hf := local_fault E ns (build ns 0) v hok'.1 hl
    refine ⟨sc, W, op, ops, kids, S, ret, hat, hi, hret, ?_⟩
    rcases hf with hu | hf
    · exact .inl (unread_cleared hok hd hi hok'.1.2.1 hu)
    · exact .inr hf

/-- **Progress, on calldata.** For a condition `Integrity` accepts and
    calldata encoding a value `v` its shapes describe, `Engine.evaluate`
    returns `Malformed` only when some node, reached as `At` describes,
    meets a data-dependent case on `v` (`SpecFault`). -/
theorem evaluate_malformed_cause (E : Env) {rs : Array FRule} (hrs : rulesOK ns rs) {cd : Bytes}
    (hcd : cd.length < 2 ^ 200) (hc : content v = cd) {cons c : List Entry}
    (h : evaluate E (build ns) cd (buildR rs 0) cons = some (.malformed, c)) :
    ∃ sc W op ops kids S ret, At ns rootScope [] (buildR rs 0) sc W (.mk op ops kids) ∧
      Inv (build ns 0) v sc.iterated W S ∧ (sc.returnData = true → ret ≠ []) ∧
      SpecFault E (build ns 0) v op ops S ret := by
  rw [evaluate_faithful E hok hrs hcd hd hc] at h
  exact malformed_cause hok hd E hrs h

end

end Typing
