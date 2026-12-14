import Evaluate.Tree

/-!
# What an evaluation charges (`evaluator-next`)

* `evaluate_steps`: when `Engine.evaluate` passes a condition `Integrity`
  accepted, the records it returns are the incoming ones after
  `Allowance.consumeAll` over the spends of the passing path
  (`Evaluate.eval_steps`): failed `Or` branches and `Some` elements leave no
  trace.
* `evaluate_consumptions`: so, from records with one entry per key that are
  not overdrawn (Core starts from `[]` and passes each result on, through a
  batch too), the result again has one entry per key, none overdrawn, and
  for every key the entry is what `Allowance.consumeAll_ok` says: the
  balance `accruedAllowance` gave at the first touch, plus the sum of that
  key's charges (`Allowance.Leaves`).

This closes the "tree threading" gap of the `Allowance` library: its
`consumeAll` over a path is what `Engine` does.
-/

namespace EndToEnd
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

/-- `Engine.evaluate` passes on a `WAOK` tree only through steps. -/
theorem evaluate_steps' {E : Env} {shp : Nat → Sh} {cd : Bytes} {r : Rule}
    {cons c' : List Entry} (hw : WAOK r) (h : evaluate E shp cd r cons = some (.ok, c')) :
    Steps E.accrued cons c' := by
  unfold evaluate at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i st s2 c2 he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact eval_steps E _ [] r _ cons hw he

/-- **Failed branches leave no trace**: for a
    condition `Integrity` accepts, a passing evaluation's records are the
    incoming ones after `Allowance.consumeAll` over the spends of the
    passing path. -/
theorem evaluate_steps {E : Env} {ns : Array FNode} {rs : Array FRule} {cd : Bytes}
    {cons c' : List Entry} (hok : rulesOK ns rs)
    (h : evaluate E (build ns) cd (buildR rs 0) cons = some (.ok, c')) :
    ∃ P, Allowance.consumeAll E.accrued cons P = .ok c' :=
  evaluate_steps' (treeOK_waok ns _ _ (tree_ok ns rs hok)) h

/-- **One entry per key, never overdrawn, each key as the `Allowance`
    model says**. -/
theorem evaluate_consumptions {E : Env} {ns : Array FNode} {rs : Array FRule} {cd : Bytes}
    {cons c' : List Entry} (hok : rulesOK ns rs) (hk : Allowance.Keyed cons)
    (hw : Allowance.Wf cons)
    (h : evaluate E (build ns) cd (buildR rs 0) cons = some (.ok, c')) :
    ∃ P, Allowance.consumeAll E.accrued cons P = .ok c' ∧
      Allowance.Keyed c' ∧ Allowance.Wf c' ∧ ∀ k, Allowance.Leaves E.accrued cons P c' k := by
  obtain ⟨P, hP⟩ := evaluate_steps hok h
  exact ⟨P, hP, Allowance.consumeAll_ok E.accrued P cons c' hP hk hw⟩

/-- What Core receives (`Evaluator.evaluate`): status `0` with those
    records, or a failure with none. -/
theorem evaluator_ok {E : Env} {shp : Nat → Sh} {cd : Bytes} {r : Rule}
    {cons c' : List Entry} {code : Nat}
    (h : evaluator E shp cd r cons = some (code, c')) (h0 : code = 0) :
    evaluate E shp cd r cons = some (.ok, c') := by
  unfold evaluator at h
  cases he : evaluate E shp cd r cons with
  | none => simp [he] at h
  | some p =>
    obtain ⟨st, c⟩ := p
    simp only [he, Option.map_some, Option.some.injEq] at h
    by_cases hs : st = .ok
    · subst hs; simp at h; rw [h.2]
    · rw [if_neg hs] at h; simp only [Prod.mk.injEq] at h
      subst h0; exact absurd h.1 (by cases st <;> simp_all [Status.code])

end EndToEnd
