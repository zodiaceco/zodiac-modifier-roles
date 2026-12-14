import Semantics.Congr

/-!
# Evaluation computes the denotation

`eval_sem`: on the specification's table, for a rule tree that
`Integrity`'s scoping accepts (`TreeT`), whenever the walk returns (no
panic):

* it passes ⇒ the compiled predicate holds, reading `allowance` atoms as
  "some incoming records make that `WithinAllowance` pass" (`allowOK`);
* for an allowance-free rule, the predicate holds (for any reading of the
  atoms) ⇒ it passes.

`Equal` with `Raw` means what the contract checks: keccak256 of both sides
agree (byte equality up to a collision on the two values read). No
hypothesis on keccak256.

With `evaluate_faithful`, `evaluate_sem` says the same of `Engine.evaluate`
on calldata that encodes `v`.
-/

namespace Semantics
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

theorem lengths_go_ne_ok {σ : Type} (M : Mem σ) (s : σ) (n : Nat) :
    ∀ (os : List Operand) {st : Status}, lengths.go M s n os = .error st → st ≠ .ok
  | [], _, h => by simp [lengths.go] at h
  | o :: os, st, h => by
    simp only [lengths.go] at h
    split at h
    · simp at h; rw [← h]; simp
    · split at h
      · simp at h; rw [← h]; simp
      · exact lengths_go_ne_ok M s n os h

theorem lengths_ne_ok {σ : Type} (M : Mem σ) (s : σ) :
    ∀ (os : List Operand) {st : Status}, lengths M s os = .error st → st ≠ .ok
  | [], _, h => by simp [lengths] at h; rw [← h]; simp
  | o :: os, st, h => by
    simp only [lengths] at h
    split at h
    · simp at h; rw [← h]; simp
    · exact lengths_go_ne_ok M s _ os h

theorem callExec_ne_ok {E : Env} {xs : List Arg} {st : Status} (h : callExec E xs = .error st) :
    st ≠ .ok := by
  unfold callExec at h
  split at h
  · simp at h; rw [← h]; simp
  · split at h
    · simp at h; rw [← h]; simp
    · split at h
      · simp at h; rw [← h]; simp
      · split at h
        · simp at h; rw [← h]; simp
        · simp at h

theorem allowFree_kid {op : Op} {ops : List Operand} {kids : List Rule} {k : Rule}
    (h : AllowFree (.mk op ops kids)) (hk : k ∈ kids) : AllowFree k :=
  fun r' hr => h r' (.kid hk hr)

section
variable {σ : Type} (E : Env) (A : List Arg → Prop) (M : Mem σ)

theorem semAll_compile (ret : List Nat) (S : σ) (ks : List Rule) :
    semAll E A M ret S (compileL ks) ↔ ∀ k ∈ ks, sem E A M ret S (compile k) := by
  rw [semAll_iff, compileL_eq]; simp

theorem semAny_compile (ret : List Nat) (S : σ) (ks : List Rule) :
    semAny E A M ret S (compileL ks) ↔ ∃ k ∈ ks, sem E A M ret S (compile k) := by
  rw [semAny_iff, compileL_eq]
  constructor
  · rintro ⟨p, hp, h⟩; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, h⟩; exact ⟨compile k, List.mem_map_of_mem hk, h⟩

end

section
variable (E : Env) (A : List Arg → Prop) {R : Sh} (v : Val) (hn : R.ids.Nodup)
include hn

mutual
  theorem eval_sem (ret : List Nat) : (r : Rule) → (I : List Nat) → (S : SpecSt) → (c : List Entry) →
      {st : Status} → {S' : SpecSt} → {c' : List Entry} → TreeT R I r →
      eval E (spec R v) ret r S c = some (st, S', c') →
      (st = .ok → sem E (allowOK E) (spec R v) ret S (compile r)) ∧
      (AllowFree r → sem E A (spec R v) ret S (compile r) → st = .ok)
    | .mk op ops kids, I, S, c, st, S', c', ht, h => by
      have ht' := ht
      rw [TreeT_mk] at ht
      obtain ⟨hnode, hkids⟩ := ht
      have kidT : ∀ k ∈ kids, ¬(op = .some ∨ op = .every) → TreeT R I k := fun k hkm hop => by
        have := hkids k hkm; rwa [nextI_other hop] at this
      rw [eval.eq_def] at h
      simp only at h
      cases op with
      | and =>
        have := logical_sem ret true c kids I S S c (fun k hk => kidT k hk (by simp))
          (.refl _ _) h
        simp only [compile, sem, semAll_compile]
        exact ⟨this.1 rfl |>.1, fun haf => this.1 rfl |>.2 (fun k hk => allowFree_kid haf hk)⟩
      | or =>
        have := logical_sem ret false c kids I S S c (fun k hk => kidT k hk (by simp))
          (.refl _ _) h
        simp only [compile, sem, semAny_compile]
        exact ⟨this.2 rfl |>.1, fun haf => this.2 rfl |>.2 (fun k hk => allowFree_kid haf hk)⟩
      | some =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          have hkT : TreeT R (ops.map (·.index) ++ I) k := by
            have := hkids k (by simp); rwa [nextI_iter (by simp)] at this
          have hio : IterOps R I ops := iterOps_of hnode (by simp)
          simp only [compile, sem]
          split at h
          · rename_i e he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            refine ⟨fun h => absurd h (lengths_ne_ok _ _ _ he), fun _ ⟨n, hl, _⟩ => ?_⟩
            rw [he] at hl; simp at hl
          · rename_i n hl
            have := (iterate_sem ret false ops k c I 0 n S S c hio hkT (.refl _ _) (by simpa using h)).2 rfl
            refine ⟨fun hok => ?_, fun haf ⟨n', hl', i, hi, hs⟩ => ?_⟩
            · obtain ⟨i, -, hi, hs⟩ := this.1 hok
              exact ⟨n, hl, i, by omega, hs⟩
            · rw [hl] at hl'; cases hl'
              exact this.2 (allowFree_kid haf (by simp)) ⟨i, by omega, by omega, hs⟩
      | every =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          have hkT : TreeT R (ops.map (·.index) ++ I) k := by
            have := hkids k (by simp); rwa [nextI_iter (by simp)] at this
          have hio : IterOps R I ops := iterOps_of hnode (by simp)
          simp only [compile, sem]
          split at h
          · rename_i e he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            refine ⟨fun h => absurd h (lengths_ne_ok _ _ _ he), fun _ ⟨n, hl, _⟩ => ?_⟩
            rw [he] at hl; simp at hl
          · rename_i n hl
            have := (iterate_sem ret true ops k c I 0 n S S c hio hkT (.refl _ _) (by simpa using h)).1 rfl
            refine ⟨fun hok => ⟨n, hl, fun i hi => this.1 hok i (by omega) (by omega)⟩,
              fun haf ⟨n', hl', hs⟩ => ?_⟩
            rw [hl] at hl'; cases hl'
            exact this.2 (allowFree_kid haf (by simp)) (fun i _ hi => hs i (by omega))
      | slice =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          have hkT : TreeT R I k := kidT k (by simp) (by simp)
          simp only [compile, sem, headD_eq_getD]
          split at h
          · rename_i hln
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            refine ⟨fun h => absurd h (by simp), fun _ ⟨len, st, en, hl, _⟩ => ?_⟩
            rw [hln] at hl; simp at hl
          · rename_i len hln
            split at h
            · rename_i hb
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, -⟩ := h
              refine ⟨fun h => absurd h (by simp), fun _ ⟨len', st, en, hl, hb', _⟩ => ?_⟩
              rw [hln] at hl; cases hl
              simp only [sliceEnd] at hb'
              rw [hb] at hb'; simp at hb'
            · rename_i st0 en hb
              split at h
              · simp at h
              · rename_i r S2 c2 he
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, -⟩ := h
                have ih := eval_sem ret k I _ c hkT he
                refine ⟨fun hok => ⟨len, st0, en, hln, by simpa [sliceEnd] using hb, ih.1 hok⟩,
                  fun haf ⟨len', st', en', hl', hb', hs⟩ => ?_⟩
                rw [hln] at hl'; cases hl'
                simp only [sliceEnd] at hb'
                rw [hb] at hb'; cases hb'
                exact ih.2 (allowFree_kid haf (by simp)) hs
      | call =>
        simp only at h
        split at h
        · simp at h
        · rename_i k rest
          have hkT : TreeT R I k := kidT k (by simp) (by simp)
          simp only [compile, sem]
          split at h
          · rename_i e he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            refine ⟨fun h => absurd h (callExec_ne_ok he), fun _ ⟨ws, hws, _⟩ => ?_⟩
            rw [he] at hws; simp at hws
          · rename_i ws hws
            have ih := eval_sem ws k I S c hkT h
            refine ⟨fun hok => ⟨ws, hws, ih.1 hok⟩, fun haf ⟨ws', hws', hs⟩ => ?_⟩
            rw [hws] at hws'; cases hws'
            exact ih.2 (allowFree_kid haf (by simp)) hs
      | withinAllowance =>
        simp only at h
        cases hwa : withinAllowance E (argsAt E (spec R v) ret S ops) c with
        | none => simp [hwa] at h
        | some p =>
          obtain ⟨r, c2⟩ := p
          simp only [hwa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          simp only [compile, sem]
          exact ⟨fun hok => ⟨c, r, c2, hwa, hok⟩, fun haf _ => (haf _ (.refl _) rfl).elim⟩
      | withinRatio =>
        simp only at h
        cases hr : withinRatio E (argsAt E (spec R v) ret S ops) with
        | none => simp [hr] at h
        | some r =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          simp only [compile, sem, hr]
          simp
      | bitmask =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        simp only [compile, sem]
        rw [← bitmask_ok]
        exact ⟨id, fun _ => id⟩
      | equal | greaterThan | lessThan =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        have h0 : (nth (argsAt E (spec R v) ret S ops) 0).1 = ops.headD default :=
          nth_args_fst E _ ops
        simp only [compile]
        split
        · rename_i hraw
          simp only [sem]
          rw [compare_raw (by rw [h0]; exact hraw)]
          exact ⟨id, fun _ => id⟩
        · rename_i hraw
          simp only [sem]
          rw [compare_word (by rw [h0]; exact hraw) (by simp), h0]
          exact ⟨id, fun _ => id⟩
  termination_by r => (sizeOf r, 0)

  theorem logical_sem (ret : List Nat) (all : Bool) (c0 : List Entry) :
      (ks : List Rule) → (I : List Nat) → (S0 S : SpecSt) → (c : List Entry) → {st : Status} →
      {S' : SpecSt} → {c' : List Entry} → (∀ k ∈ ks, TreeT R I k) → SpecKeep I S0 S →
      logical E (spec R v) ret all c0 ks S c = some (st, S', c') →
      (all = true →
        (st = .ok → ∀ k ∈ ks, sem E (allowOK E) (spec R v) ret S0 (compile k)) ∧
        ((∀ k ∈ ks, AllowFree k) → (∀ k ∈ ks, sem E A (spec R v) ret S0 (compile k)) → st = .ok)) ∧
      (all = false →
        (st = .ok → ∃ k ∈ ks, sem E (allowOK E) (spec R v) ret S0 (compile k)) ∧
        ((∀ k ∈ ks, AllowFree k) → (∃ k ∈ ks, sem E A (spec R v) ret S0 (compile k)) → st = .ok))
    | [], I, S0, S, c, st, S', c', _, _, h => by
      unfold logical at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      cases all <;> simp
    | k :: ks, I, S0, S, c, st, S', c', ht, hkeep, h => by
      unfold logical at h
      split at h
      · simp at h
      · rename_i r S2 c2 he
        have hkT := ht k (by simp)
        have ih := eval_sem ret k I S _ hkT he
        have hc := sem_congr E (allowOK E) v hn k I ret S0 S hkT hkeep
        have hc' := sem_congr E A v hn k I ret S0 S hkT hkeep
        have hk2 : SpecKeep I S0 S2 := hkeep.trans (spec_frame E v ret k I S _ hkT he)
        split at h
        · rename_i hne
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          cases all
          · have hr : r = .ok := by simpa using hne
            subst hr
            exact ⟨fun h => absurd h (by simp), fun _ => ⟨fun _ => ⟨k, by simp, hc.mp (ih.1 rfl)⟩,
              fun _ _ => rfl⟩⟩
          · have hr : r ≠ .ok := by simpa using hne
            refine ⟨fun _ => ⟨fun h => absurd h hr, fun haf hall => ?_⟩, fun h => absurd h (by simp)⟩
            exact absurd (ih.2 (haf k (by simp)) (hc'.mpr (hall k (by simp)))) hr
        · rename_i hne
          have ihs := logical_sem ret all c0 ks I S0 S2 c2 (fun k hk => ht k (by simp [hk])) hk2 h
          cases all
          · have hr : r ≠ .ok := by simpa using hne
            refine ⟨fun h => absurd h (by simp), fun _ => ⟨fun hst => ?_, fun haf hex => ?_⟩⟩
            · obtain ⟨k', hk', hs⟩ := (ihs.2 rfl).1 hst
              exact ⟨k', by simp [hk'], hs⟩
            · obtain ⟨k', hk', hs⟩ := hex
              rcases List.mem_cons.mp hk' with rfl | hk'
              · exact absurd (ih.2 (haf _ (by simp)) (hc'.mpr hs)) hr
              · exact (ihs.2 rfl).2 (fun k hk => haf k (by simp [hk])) ⟨k', hk', hs⟩
          · have hr : r = .ok := by simpa using hne
            subst hr
            refine ⟨fun _ => ⟨fun hst k' hk' => ?_, fun haf hall => ?_⟩, fun h => absurd h (by simp)⟩
            · rcases List.mem_cons.mp hk' with rfl | hk'
              · exact hc.mp (ih.1 rfl)
              · exact (ihs.1 rfl).1 hst k' hk'
            · exact (ihs.1 rfl).2 (fun k hk => haf k (by simp [hk])) (fun k hk => hall k (by simp [hk]))
  termination_by ks => (sizeOf ks, 0)

  theorem iterate_sem (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) (I : List Nat) : (index n : Nat) → (S0 S : SpecSt) → (c : List Entry) →
      {st : Status} → {S' : SpecSt} → {c' : List Entry} → IterOps R I ops →
      TreeT R (ops.map (·.index) ++ I) k → SpecKeep I S0 S →
      iterate E (spec R v) ret every ops k c0 index n S c = some (st, S', c') →
      (every = true →
        (st = .ok → ∀ i, index ≤ i → i < index + n →
          sem E (allowOK E) (spec R v) ret (scanAll (spec R v) S0 ops i) (compile k)) ∧
        (AllowFree k → (∀ i, index ≤ i → i < index + n →
          sem E A (spec R v) ret (scanAll (spec R v) S0 ops i) (compile k)) → st = .ok)) ∧
      (every = false →
        (st = .ok → ∃ i, index ≤ i ∧ i < index + n ∧
          sem E (allowOK E) (spec R v) ret (scanAll (spec R v) S0 ops i) (compile k)) ∧
        (AllowFree k → (∃ i, index ≤ i ∧ i < index + n ∧
          sem E A (spec R v) ret (scanAll (spec R v) S0 ops i) (compile k)) → st = .ok))
    | index, 0, S0, S, c, st, S', c', _, _, _, h => by
      unfold iterate at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      cases every
      · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_imp_iff, true_and]
        intro _ _ ⟨i, h1, h2, _⟩; omega
      · refine ⟨fun _ => ⟨fun _ i h1 h2 => by omega, fun _ _ => by simp⟩, fun h => by simp at h⟩
    | index, n + 1, S0, S, c, st, S', c', hio, hkT, hkeep, h => by
      unfold iterate at h
      split at h
      · simp at h
      · rename_i r S2 c2 he
        have ih := eval_sem ret k _ _ _ hkT he
        have hk0 := scanAll_keep (R := R) v hkeep ops index
        have hc := sem_congr E (allowOK E) v hn k _ ret _ _ hkT hk0
        have hc' := sem_congr E A v hn k _ ret _ _ hkT hk0
        have hsa := scanAll_spec (R := R) v index (ops := ops) S
        have h0 : SpecKeep I S (scanAll (spec R v) S ops index) :=
          ⟨hsa.1, fun b hb => hsa.2 b (fun o ho he' => (hio o ho).1 (he' ▸ hb))⟩
        have hk2 : SpecKeep I S0 S2 := hkeep.trans
          (h0.trans ((spec_frame E v ret k _ _ _ hkT he).mono (fun x hx => by simp [hx])))
        split at h
        · rename_i hne
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          cases every
          · have hr : r = .ok := by simpa using hne
            subst hr
            exact ⟨fun h => absurd h (by simp), fun _ =>
              ⟨fun _ => ⟨index, Nat.le_refl _, by omega, hc.mp (ih.1 rfl)⟩, fun _ _ => rfl⟩⟩
          · have hr : r ≠ .ok := by simpa using hne
            refine ⟨fun _ => ⟨fun h => absurd h hr, fun haf hall => ?_⟩, fun h => absurd h (by simp)⟩
            exact absurd (ih.2 haf (hc'.mpr (hall index (Nat.le_refl _) (by omega)))) hr
        · rename_i hne
          have ihs := iterate_sem ret every ops k c0 I (index + 1) n S0 S2 c2 hio hkT hk2 h
          cases every
          · have hr : r ≠ .ok := by simpa using hne
            refine ⟨fun h => absurd h (by simp), fun _ => ⟨fun hst => ?_, fun haf hex => ?_⟩⟩
            · obtain ⟨i, h1, h2, hs⟩ := (ihs.2 rfl).1 hst
              exact ⟨i, by omega, by omega, hs⟩
            · obtain ⟨i, h1, h2, hs⟩ := hex
              by_cases hi : i = index
              · subst hi; exact absurd (ih.2 haf (hc'.mpr hs)) hr
              · exact (ihs.2 rfl).2 haf ⟨i, by omega, by omega, hs⟩
          · have hr : r = .ok := by simpa using hne
            subst hr
            refine ⟨fun _ => ⟨fun hst i h1 h2 => ?_, fun haf hall => ?_⟩, fun h => absurd h (by simp)⟩
            · by_cases hi : i = index
              · subst hi; exact hc.mp (ih.1 rfl)
              · exact (ihs.1 rfl).1 hst i (by omega) (by omega)
            · exact (ihs.1 rfl).2 haf (fun i h1 h2 => hall i (by omega) (by omega))
  termination_by _ n => (sizeOf k, n + 1)
end

end

/-! ## On the value, and on calldata -/

/-- **The rule walk on a value computes the denotation** (no panic). -/
theorem evaluateSpec_sem (E : Env) (A : List Arg → Prop) {R : Sh} {v : Val} (hn : R.ids.Nodup)
    {r : Rule} (ht : TreeT R [] r) {cons : List Entry} {st : Status}
    {c' : List Entry} (h : evaluateSpec E R v r cons = some (st, c')) :
    (st = .ok → denote E (allowOK E) R v (compile r)) ∧
    (AllowFree r → denote E A R v (compile r) → st = .ok) := by
  unfold evaluateSpec at h
  cases he : eval E (spec R v) [] r SpecSt.init cons with
  | none => rw [he] at h; simp at h
  | some o =>
    obtain ⟨st', S', c''⟩ := o
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact eval_sem E A v hn [] r [] SpecSt.init cons ht he

/-- **`Engine.evaluate` computes the denotation.** For every condition
    `Integrity` accepts, calldata that encodes a value `v` its shapes
    describe, and an evaluation that does not panic: if it passes, the
    compiled rule holds of `v` (`allowance` atoms read as `allowOK`); for an
    allowance-free rule, if the compiled rule holds of `v` (for any reading
    of the atoms), it passes. No hypothesis on keccak256. -/
theorem evaluate_sem (E : Env) (A : List Arg → Prop) {ns : Array FNode} {rs : Array FRule}
    (hok : shapesOK ns) (hrs : rulesOK ns rs) {cd : Bytes} (hcd : cd.length < 2 ^ 200)
    {v : Val} (hd : Desc (build ns 0) v) (hc : content v = cd)
    {cons : List Entry} {st : Status} {c' : List Entry}
    (h : evaluate E (build ns) cd (buildR rs 0) cons = some (st, c')) :
    (st = .ok → denote E (allowOK E) (build ns 0) v (compile (buildR rs 0))) ∧
    (AllowFree (buildR rs 0) → denote E A (build ns 0) v (compile (buildR rs 0)) → st = .ok) := by
  rw [evaluate_faithful E hok hrs hcd hd hc] at h
  obtain ⟨-, -, hn⟩ := integrity_wf ns hok
  exact evaluateSpec_sem E A hn (treeT_of_ok ns hok rootScope _ (tree_ok ns rs hrs)) h

/-- For an allowance-free condition: passes iff the predicate holds. -/
theorem evaluate_iff (E : Env) {ns : Array FNode} {rs : Array FRule}
    (hok : shapesOK ns) (hrs : rulesOK ns rs) (haf : AllowFree (buildR rs 0))
    {cd : Bytes} (hcd : cd.length < 2 ^ 200)
    {v : Val} (hd : Desc (build ns 0) v) (hc : content v = cd)
    {cons : List Entry} {st : Status} {c' : List Entry}
    (h : evaluate E (build ns) cd (buildR rs 0) cons = some (st, c')) :
    st = .ok ↔ denote E (allowOK E) (build ns 0) v (compile (buildR rs 0)) :=
  let h' := evaluate_sem E (allowOK E) hok hrs hcd hd hc h
  ⟨h'.1, h'.2 haf⟩

end Semantics
