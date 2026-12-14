import Typing.Inv

/-!
# Where a `Malformed` comes from

`Malformed` is a status no combinator makes up: `And`, `Every`, `Slice`
and `Call` pass a child's `Malformed` on, `Or` and `Some` turn every failure
into `OrViolation` / `SomeViolation`. So when the value-level walk
(`Evaluate.eval` on `spec R v`) ends in `Malformed`, some node's own step
produced it (`LocalMal`): a leaf operator, the length checks of `Some` /
`Every`, the bounds of a `Slice`, or the operands of a `Call`.

`eval_mal` finds that node, together with what it saw: the scope and
sliced nodes on the way down (`At`), a table satisfying `Inv` there, and a
non-empty return data inside a `Call`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Typing
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

/-- The nodes a `Slice` around a node targets: `W` grows by the `Slice`'s
    target. -/
def nextW (op : Op) (ops : List Operand) (W : List Nat) : List Nat :=
  if op = .slice then (ops.getD 0 default).index :: W else W

/-- `r'` is a node of `r`, reached with `Integrity`'s scope `sc'` and sliced
    nodes `W'` (each node hands its children `nextScope` and `nextW`). -/
inductive At (ns : Array FNode) : Scope → List Nat → Rule → Scope → List Nat → Rule → Prop
  | refl (sc : Scope) (W : List Nat) (r : Rule) : At ns sc W r sc W r
  | kid {sc : Scope} {W : List Nat} {op : Op} {ops : List Operand} {kids : List Rule} {k : Rule}
      {sc' : Scope} {W' : List Nat} {r' : Rule} :
      k ∈ kids → At ns (nextScope ns sc op ops) (nextW op ops W) k sc' W' r' →
      At ns sc W (.mk op ops kids) sc' W' r'

theorem At.treeOK {ns : Array FNode} {sc sc' : Scope} {W W' : List Nat} {r r' : Rule}
    (h : At ns sc W r sc' W' r') (ht : TreeOK ns sc r) : TreeOK ns sc' r' := by
  induction h with
  | refl => exact ht
  | kid hk _ ih => rw [TreeOK_mk] at ht; exact ih (ht.2 _ hk)

section
variable (E : Env) (R : Sh) (v : Val)

/-- Node `r`'s own step fails as `Malformed` on table `S` (return data
    `ret`): not a child's status passed on. -/
def LocalMal (ret : List Nat) : Rule → SpecSt → Prop
  | .mk op ops _, S =>
    let M := spec R v
    let xs := argsAt E M ret S ops
    match op with
    | .and | .or => False
    | .some | .every => lengths M S ops = .error .malformed
    | .slice =>
      M.ln S (ops.getD 0 default).index = none ∨
      ∃ len, M.ln S (ops.getD 0 default).index = some len ∧
        bounds (nth xs 1) (if ops.length = 3 then some (nth xs 2) else none) len = none
    | .call => callExec E xs = .error .malformed
    | .withinAllowance => ∃ c c', withinAllowance E xs c = some (.malformed, c')
    | .withinRatio => withinRatio E xs = some .malformed
    | .bitmask => bitmask (nth xs 0) (nth xs 1) (nth xs 2) = .malformed
    | .equal | .greaterThan | .lessThan => compare E op (nth xs 0) (nth xs 1) = .malformed

end

theorem words_ne_nil {ret : Bytes} (h1 : ret.length ≠ 0) (h2 : ret.length % 32 = 0) : words ret ≠ [] := by
  unfold words
  have : 0 < ret.length / 32 := by omega
  intro h
  have := congrArg List.length h
  simp at this; omega

section
variable (E : Env) {ns : Array FNode} (hok : shapesOK ns) (v : Val)
include hok

/-- What the walk found: node `r'` reached with scope `sc'`, sliced nodes
    `W'`, return data `ret'`, table `S'` satisfying `Inv`, where its own step
    is `Malformed`. -/
def Found (sc : Scope) (W : List Nat) (r : Rule) : Prop :=
  ∃ sc' W' r' S' ret', At ns sc W r sc' W' r' ∧ Inv (build ns 0) v sc'.iterated W' S' ∧
    (sc'.returnData = true → ret' ≠ []) ∧ LocalMal E (build ns 0) v ret' r' S'

omit hok in
theorem Found.lift {sc : Scope} {W : List Nat} {op : Op} {ops : List Operand} {kids : List Rule}
    {k : Rule} (hk : k ∈ kids) (h : Found E (ns := ns) v (nextScope ns sc op ops) (nextW op ops W) k) :
    Found E (ns := ns) v sc W (.mk op ops kids) := by
  obtain ⟨sc', W', r', S', ret', hat, h1, h2, h3⟩ := h
  exact ⟨sc', W', r', S', ret', .kid hk hat, h1, h2, h3⟩

mutual
  /-- **Every `Malformed` has a node that made it.** -/
  theorem eval_mal (ret : List Nat) : (r : Rule) → (sc : Scope) → (W : List Nat) → (S : SpecSt) →
      (c : List Entry) → {S' : SpecSt} → {c' : List Entry} → TreeOK ns sc r →
      Inv (build ns 0) v sc.iterated W S → (sc.returnData = true → ret ≠ []) →
      eval E (spec (build ns 0) v) ret r S c = some (.malformed, S', c') → Found E (ns := ns) v sc W r
    | .mk op ops kids, sc, W, S, c, S', c', ht, hi, hret, h => by
      have hn := (integrity_wf ns hok).2.2
      have ht' := ht
      rw [TreeOK_mk] at ht
      have hT := treeT_of_ok ns hok sc _ ht'
      rw [TreeT_mk] at hT
      have here : LocalMal E (build ns 0) v ret (.mk op ops kids) S → Found E (ns := ns) v sc W (.mk op ops kids) :=
        fun hl => ⟨sc, W, _, S, ret, .refl _ _ _, hi, hret, hl⟩
      rw [eval.eq_def] at h
      simp only at h
      cases op with
      | and =>
        obtain ⟨k, hk, hf⟩ := logical_mal ret true c kids sc W S c
          (fun k hk => by simpa [nextScope] using ht.2 k hk)
          (fun k hk => by simpa [nextI] using hT.2 k hk) hi hret h
        exact Found.lift E v hk (by simpa [nextScope, nextW] using hf)
      | or =>
        obtain ⟨k, hk, hf⟩ := logical_mal ret false c kids sc W S c
          (fun k hk => by simpa [nextScope] using ht.2 k hk)
          (fun k hk => by simpa [nextI] using hT.2 k hk) hi hret h
        exact Found.lift E v hk (by simpa [nextScope, nextW] using hf)
      | some | every =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · rename_i st hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            exact here (by simp only [LocalMal]; exact hl)
          · rename_i n hl
            have hops := iterOps_of hT.1 (by simp)
            have hsc : ∀ o ∈ ops, o.index ∉ sc.iterated ∧ o.index ∈ scopeIds sc.iterated (build ns 0) := by
              intro o ho
              refine ⟨(hops o ho).1, hT.1.1 o ho (.inl (hT.1.2.1 (by simp) o ho).1)⟩
            exact Found.lift E v (List.mem_cons_self) (iterate_mal ret _ (by simp) ops k c sc W 0 n S S c
              (ht.2 k (by simp)) hsc (by simpa using lengths_ok _ hl) hi (.refl _ _) hret h)
      | slice =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · rename_i hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact here (by simp only [LocalMal]; exact .inl hl)
          · rename_i len hl
            split at h
            · rename_i hb
              exact here (by simp only [LocalMal]; exact .inr ⟨len, hl, hb⟩)
            · rename_i st en hb
              split at h
              · simp at h
              · rename_i r' S2 c2 he
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, -⟩ := h
                have hle := bounds_le hb
                have hin := inv_narrow hn hi (hT.1.2.2 rfl).2 hl hle.1 hle.2
                refine Found.lift E v (List.mem_cons_self) ?_
                refine eval_mal ret k _ _ _ c (ht.2 k (by simp)) ?_ (by simpa [nextScope] using hret) he
                simpa [nextScope, nextW] using hin
      | call =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          split at h
          · rename_i st hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            exact here (by simp only [LocalMal]; exact hc)
          · rename_i ws hc
            have hws : ws ≠ [] := by
              unfold callExec at hc
              split at hc
              · simp at hc
              · split at hc
                · simp at hc
                · split at hc
                  · simp at hc
                  · split at hc
                    · simp at hc
                    · rename_i ret' _ hlen
                      simp only [Except.ok.injEq] at hc
                      rw [← hc]
                      exact words_ne_nil (by omega) (by omega)
            refine Found.lift E v (List.mem_cons_self) ?_
            exact eval_mal ws k _ W S c (ht.2 k (by simp)) (by simpa [nextScope] using hi)
              (fun _ => hws) h
      | withinAllowance =>
        simp only at h
        cases hwa : withinAllowance E (argsAt E (spec (build ns 0) v) ret S ops) c with
        | none => simp [hwa] at h
        | some p =>
          obtain ⟨r, c2⟩ := p
          simp only [hwa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact here (by simp only [LocalMal]; exact ⟨c, c2, hwa⟩)
      | withinRatio =>
        simp only at h
        cases hr : withinRatio E (argsAt E (spec (build ns 0) v) ret S ops) with
        | none => simp [hr] at h
        | some r =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact here (by simp only [LocalMal]; exact hr)
      | bitmask =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact here (by simp only [LocalMal]; exact h.1)
      | equal | greaterThan | lessThan =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact here (by simp only [LocalMal]; exact h.1)
  termination_by r => (sizeOf r, 0)

  theorem logical_mal (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (sc : Scope) → (W : List Nat) → (S : SpecSt) → (c : List Entry) →
      (∀ k ∈ ks, TreeOK ns sc k) →
      (∀ k ∈ ks, TreeT (build ns 0) sc.iterated k) →
      Inv (build ns 0) v sc.iterated W S → (sc.returnData = true → ret ≠ []) →
      {S' : SpecSt} → {c' : List Entry} →
      logical E (spec (build ns 0) v) ret all c0 ks S c = some (.malformed, S', c') →
      ∃ k ∈ ks, Found E (ns := ns) v sc W k
    | [], _, _, _, _, _, _, _, _, _, _, h => by
      unfold logical at h; cases all <;> simp at h
    | k :: ks, sc, W, S, c, ht, hT, hi, hret, S', c', h => by
      have hn := (integrity_wf ns hok).2.2
      unfold logical at h
      split at h
      · simp at h
      · rename_i r S2 c2 he
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact ⟨k, by simp, eval_mal ret k sc W S _ (ht k (by simp)) hi hret he⟩
        · have hk := spec_frame E v ret k _ S _ (hT k (by simp)) he
          obtain ⟨k', hk', hf⟩ := logical_mal ret all c0 ks sc W S2 c2
            (fun k hk => ht k (by simp [hk])) (fun k hk => hT k (by simp [hk])) (inv_keep hn hi hk)
            hret h
          exact ⟨k', by simp [hk'], hf⟩
  termination_by ks => (sizeOf ks, 0)

  theorem iterate_mal (ret : List Nat) (op : Op) (hop : op = .some ∨ op = .every) (ops : List Operand)
      (k : Rule) (c0 : List Entry) (sc : Scope) (W : List Nat) : (index n : Nat) → (S S0 : SpecSt) →
      (c : List Entry) → {S' : SpecSt} → {c' : List Entry} → TreeOK ns (nextScope ns sc op ops) k →
      (∀ o ∈ ops, o.index ∉ sc.iterated ∧ o.index ∈ scopeIds sc.iterated (build ns 0)) →
      (∀ o ∈ ops, (spec (build ns 0) v).ln S0 o.index = some (index + n)) →
      Inv (build ns 0) v sc.iterated W S0 → SpecKeep sc.iterated S0 S →
      (sc.returnData = true → ret ≠ []) →
      iterate E (spec (build ns 0) v) ret (decide (op = .every)) ops k c0 index n S c =
        some (.malformed, S', c') →
      Found E (ns := ns) v (nextScope ns sc op ops) (nextW op ops W) k
    | _, 0, _, _, _, _, _, _, _, _, _, _, _, h => by
      unfold iterate at h; rcases hop with rfl | rfl <;> simp at h
    | index, n + 1, S, S0, c, S', c', ht, hsc, hl, hi, hk, hret, h => by
      have hn := (integrity_wf ns hok).2.2
      have hiS := inv_keep hn hi hk
      have hlS : ∀ o ∈ ops, (spec (build ns 0) v).ln S o.index = some (index + (n + 1)) := by
        intro o ho; rw [spec_ln_keep hn hk (hsc o ho).2]; exact hl o ho
      obtain ⟨h1, h2⟩ := inv_scanAll hn hiS hsc hlS (show index < index + (n + 1) by omega)
      have hsc' : (nextScope ns sc op ops).iterated = ops.map (·.index) ++ sc.iterated := by
        rcases hop with rfl | rfl <;> simp [nextScope]
      have hT : TreeT (build ns 0) (ops.map (·.index) ++ sc.iterated) k := by
        rw [← hsc']; exact treeT_of_ok ns hok _ k ht
      unfold iterate at h
      split at h
      · simp at h
      · rename_i r S2 c2 he
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          refine eval_mal ret k _ _ _ _ ht ?_ ?_ he
          · rw [hsc']; rcases hop with rfl | rfl <;> simpa [nextW] using h1
          · rcases hop with rfl | rfl <;> simpa [nextScope] using hret
        · have hk2 := spec_frame E v ret k _ _ _ hT he
          have hk3 : SpecKeep sc.iterated S0 S2 :=
            hk.trans (h2.trans (hk2.mono (fun x hx => by simp [hx])))
          exact iterate_mal ret op hop ops k c0 sc W (index + 1) n S2 S0 c2 ht hsc
            (fun o ho => by rw [hl o ho]; congr 1; omega) hi hk3 hret h
  termination_by _ n => (sizeOf k, n + 1)
end

end

end Typing
