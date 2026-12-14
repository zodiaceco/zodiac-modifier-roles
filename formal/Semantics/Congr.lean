import Semantics.Pred

/-!
# The denotation reads only what is in scope

`sem_congr`: on the specification's table, a compiled rule that
`Integrity`'s scoping accepts (`TreeT`) means the same at two tables with
the same `Slice` windows and the same element bindings for the Arrays
iterated around it (`SpecKeep`). This is what lets `Or` branches, `And`
children and `Every` iterations be read independently, although the
evaluation threads its table through them.
-/

namespace Semantics
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

theorem headD_eq_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

theorem SpecKeep.symm {I : List Nat} {S S' : SpecSt} (h : SpecKeep I S S') : SpecKeep I S' S :=
  ⟨h.1.symm, fun b hb => (h.2 b hb).symm⟩

section
variable (E : Env) (A : List Arg → Prop) {R : Sh} (v : Val) (hn : R.ids.Nodup)

/-- `scanAll` binds each of its Arrays to the window start plus the index. -/
theorem scanAll_beta (k : Nat) : ∀ (ops : List Operand) (S : SpecSt) (b : Nat),
    (scanAll (spec R v) S ops k).β b =
      if b ∈ ops.map (·.index) then winStart S.w b + k else S.β b
  | [], S, b => by simp [scanAll]
  | o :: os, S, b => by
    have := scanAll_beta k os ((spec R v).elem S o.index k) b
    simp only [scanAll, List.foldl_cons] at this ⊢
    rw [this]
    simp only [spec, List.map_cons, List.mem_cons]
    by_cases h1 : b ∈ os.map (·.index)
    · simp [h1]
    · by_cases h2 : b = o.index
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem scanAll_keep {I : List Nat} {S S' : SpecSt} (h : SpecKeep I S S') (ops : List Operand)
    (k : Nat) : SpecKeep (ops.map (·.index) ++ I) (scanAll (spec R v) S ops k)
      (scanAll (spec R v) S' ops k) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rw [(scanAll_spec (R := R) v k S').1, (scanAll_spec (R := R) v k S).1, h.1]
  · rw [scanAll_beta, scanAll_beta, h.1]
    split
    · rfl
    · rename_i hb'
      exact h.2 b (by simpa [hb'] using hb)

include hn

theorem args_keep {I : List Nat} {S S' : SpecSt} (h : SpecKeep I S S') (ret : List Nat)
    {ops : List Operand}
    (hops : ∀ o ∈ ops, (o.src = .calldata ∨ o.src = .length) → o.index ∈ scopeIds I R) :
    argsAt E (spec R v) ret S' ops = argsAt E (spec R v) ret S ops := by
  unfold argsAt args
  apply List.map_congr_left
  intro o ho
  simp only [Prod.mk.injEq, true_and]
  unfold asBytes
  cases hs : o.src with
  | calldata =>
    simp only [Mem.reads, spec]
    rw [h.1, compAt_congr S'.β o.index S.β R v
      (fun b e hsb he => h.2 b (scope_elem hn hsb he (hops o ho (.inl hs))))]
  | length =>
    simp only [Mem.reads]
    rw [spec_ln_keep hn h (hops o ho (.inr hs))]
  | _ => rfl

theorem lengths_keep {I : List Nat} {S S' : SpecSt} (h : SpecKeep I S S') {ops : List Operand}
    (hops : ∀ o ∈ ops, o.index ∈ scopeIds I R) :
    lengths (spec R v) S' ops = lengths (spec R v) S ops :=
  lengths_congr _ _ _ _ ops (fun o ho => spec_ln_keep hn h (hops o ho))

/-- **Congruence.** -/
theorem sem_congr : ∀ (r : Rule) (I : List Nat) (ret : List Nat) (S S' : SpecSt),
    TreeT R I r → SpecKeep I S S' →
    (sem E A (spec R v) ret S' (compile r) ↔ sem E A (spec R v) ret S (compile r))
  | .mk op ops kids, I, ret, S, S', ht, hk => by
    rw [TreeT_mk] at ht
    obtain ⟨hnode, hkids⟩ := ht
    have hargs := args_keep E v hn hk ret hnode.1
    have kidT : ∀ k ∈ kids, ¬(op = .some ∨ op = .every) → TreeT R I k := fun k hkm hop => by
      have := hkids k hkm; rwa [nextI_other hop] at this
    cases op with
    | and | or =>
      have hk' : ∀ k ∈ kids, (sem E A (spec R v) ret S' (compile k) ↔
          sem E A (spec R v) ret S (compile k)) := fun k hkm =>
        sem_congr k I ret S S' (kidT k hkm (by simp)) hk
      simp only [compile, sem, compileL_eq, semAll_iff, semAny_iff, List.mem_map]
      first
      | exact ⟨fun h p ⟨k, hkm, hp⟩ => hp ▸ (hk' k hkm).mp (h _ ⟨k, hkm, rfl⟩),
               fun h p ⟨k, hkm, hp⟩ => hp ▸ (hk' k hkm).mpr (h _ ⟨k, hkm, rfl⟩)⟩
      | exact ⟨fun ⟨p, ⟨k, hkm, hp⟩, h⟩ => ⟨p, ⟨k, hkm, hp⟩, hp ▸ (hk' k hkm).mp (hp ▸ h)⟩,
               fun ⟨p, ⟨k, hkm, hp⟩, h⟩ => ⟨p, ⟨k, hkm, hp⟩, hp ▸ (hk' k hkm).mpr (hp ▸ h)⟩⟩
    | some | every =>
      rcases hkd : kids with _ | ⟨k, rest⟩
      · simp [compile, sem]
      · have hops : ∀ o ∈ ops, o.index ∈ scopeIds I R := fun o ho =>
          hnode.1 o ho (.inl (hnode.2.1 (by simp) o ho).1)
        have hkT : TreeT R (ops.map (·.index) ++ I) k := by
          have := hkids k (by rw [hkd]; simp); rwa [nextI_iter (by simp)] at this
        have hi : ∀ i, sem E A (spec R v) ret (scanAll (spec R v) S' ops i) (compile k) ↔
            sem E A (spec R v) ret (scanAll (spec R v) S ops i) (compile k) := fun i =>
          sem_congr k _ ret _ _ hkT (scanAll_keep v hk ops i)
        simp only [compile, sem, lengths_keep v hn hk hops, hi]
    | slice =>
      rcases hkd : kids with _ | ⟨k, rest⟩
      · simp [compile, sem]
      · have ht0 : (ops.headD default).index ∈ scopeIds I R := by
          rw [headD_eq_getD]; exact (hnode.2.2 rfl).2
        have hkT := kidT k (by rw [hkd]; simp) (by simp)
        simp only [compile, sem, hargs, spec_ln_keep hn hk ht0]
        refine exists_congr fun len => exists_congr fun st => exists_congr fun en =>
          and_congr_right fun _ => and_congr_right fun _ => ?_
        apply sem_congr k I ret _ _ hkT
        refine ⟨?_, fun b hb => ?_⟩
        · funext i; simp only [spec, hk.1]
        · simp only [spec]; exact hk.2 b hb
    | call =>
      rcases hkd : kids with _ | ⟨k, rest⟩
      · simp [compile, sem]
      · have hkT := kidT k (by rw [hkd]; simp) (by simp)
        simp only [compile, sem, hargs]
        exact exists_congr fun ws => and_congr_right fun _ => sem_congr k I ws S S' hkT hk
    | withinRatio | withinAllowance | bitmask => simp only [compile, sem, hargs]
    | equal | greaterThan | lessThan =>
      simp only [compile]; split <;> simp only [sem, hargs]
termination_by r => sizeOf r
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ kids›; omega)
    | (simp only [‹kids = _ :: _›, List.cons.sizeOf_spec]; omega)

end

end Semantics
