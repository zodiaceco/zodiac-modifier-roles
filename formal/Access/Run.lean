import Access.Exec

/-!
# Any sequence of transactions

`runTop` applies top-level calls in order, each at its own block (`Env`);
a call that reverts changes nothing. `Runs` chains the label sequences of
the calls that committed. The theorems of `Owner` and `Exec`, over runs:

- `runTop_runs`: every run is such a chain.
- `idle_runs`: between top-level calls the guard is off and no module is
  authenticated (the transient slots are back to zero before the
  transaction ends, so the end-of-transaction clearing never matters).
- `noNest_runs`: no execution begins while another is open, in any run.
- `nonOwner_runs`: without owner steps, a run changes no configuration or
  code, memberships only lose uses (their own module's), `consumed` is only
  set (its own module's), and no allowance pays out more at any time `T`
  from the last block on.
-/

namespace Access
open MultiSend EndToEnd

/-- Top-level calls, in order, each at its own block. -/
def runTop (X : Ext) : World → List (Env × Act) → World × List (Env × List Label)
  | w, [] => (w, [])
  | w, (env, a) :: rest =>
    match stepAct X env w a with
    | some (w', ls) =>
      let (w'', segs) := runTop X w' rest
      (w'', (env, ls) :: segs)
    | none => runTop X w rest

inductive Runs (X : Ext) : List (Env × List Label) → World → World → Prop
  | nil (w : World) : Runs X [] w w
  | cons {env : Env} {ls : List Label} {rest : List (Env × List Label)} {w w1 w2 : World} :
      Steps X env ls w w1 → Runs X rest w1 w2 → Runs X ((env, ls) :: rest) w w2

theorem runTop_runs (X : Ext) : ∀ (w : World) (as : List (Env × Act)),
    Runs X (runTop X w as).2 w (runTop X w as).1
  | w, [] => .nil w
  | w, (env, a) :: rest => by
    unfold runTop
    split
    · rename_i w' ls h
      exact .cons (act_steps X env w a w' ls h) (runTop_runs X w' rest)
    · exact runTop_runs X w rest

/-- No execution open: the transient slots are zero. -/
def Idle (w : World) : Prop := w.guard = false ∧ w.auth = 0

theorem one_auth {X : Ext} {env : Env} {l : Label} {w w' : World} (h : One X env l w w')
    (hp : l.prim = true) : w'.auth = w.auth := by
  cases l with
  | owner c => exact (ownerStep_frame h.2.2).2.1
  | setUp =>
    obtain ⟨-, o, a, t, e, h⟩ := h
    unfold setUpStep at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    simp only [Option.some.injEq] at h; rw [← h]
  | renounce => subst h; rfl
  | invalidate => subst h; rfl
  | begin => simp [Label.prim] at hp
  | finish => simp [Label.prim] at hp

/-- Ending idle: in a chain from an idle world whose last execution step is
    a `finish` (or that has none), the world is idle at the end. Stated as:
    the guard is off at the end exactly when `noNest` says no execution is
    open, and then no module is authenticated. -/
theorem steps_idle {X : Ext} {env : Env} :
    ∀ {ls : List Label} {w w' : World}, Steps X env ls w w' → Idle w →
      (∀ l ∈ ls, l.prim = true) ∨ (∃ m r ls', ls = ls' ++ [.finish m r]) → Idle w'
  | [], _, _, .nil _, hi, _ => hi
  | l :: ls, w, w', .cons (w1 := w1) h1 hs, hi, hk => by
    cases hl : l.prim
    · -- `begin` or `finish`
      cases l with
      | begin m r =>
        obtain ⟨-, -, cs, -, rfl⟩ := h1
        rcases hk with hk | ⟨m', r', ls', he⟩
        · simp [Label.prim] at hk
        · -- the rest ends with `finish`; walk to it
          cases ls' with
          | nil => simp at he
          | cons x xs => simp at he; exact steps_end hs he.2
      | finish m r =>
        have hi1 : Idle w1 := by
          rcases h1 with rfl | ⟨cons, w4, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
        apply steps_idle hs hi1
        rcases hk with hk | ⟨m', r', ls', he⟩
        · exact .inl (fun l' h' => hk l' (by simp [h']))
        · cases ls' with
          | nil => simp at he; obtain ⟨-, rfl⟩ := he; exact .inl (by simp)
          | cons x xs => simp at he; obtain ⟨-, rfl⟩ := he; exact .inr ⟨m', r', xs, rfl⟩
      | _ => simp [Label.prim] at hl
    · have hi1 : Idle w1 := ⟨(one_guard h1 hl).trans hi.1, (one_auth h1 hl).trans hi.2⟩
      apply steps_idle hs hi1
      rcases hk with hk | ⟨m', r', ls', he⟩
      · exact .inl (fun l' h' => hk l' (by simp [h']))
      · cases ls' with
        | nil => simp at he; obtain ⟨rfl, -⟩ := he; simp [Label.prim] at hl
        | cons x xs => simp at he; obtain ⟨-, rfl⟩ := he; exact .inr ⟨m', r', xs, rfl⟩
where
  /-- The last step of a chain ending in `finish` leaves it idle. -/
  steps_end {X : Ext} {env : Env} : ∀ {ls : List Label} {w w' : World} {m r : Nat} {ls' : List Label},
      Steps X env ls w w' → ls = ls' ++ [.finish m r] → Idle w'
    | [], _, _, _, _, ls', _, he => by cases ls' <;> simp at he
    | [l], _, _, _, _, ls', .cons h1 (.nil _), he => by
      cases ls' with
      | nil =>
        simp at he; subst he
        rcases h1 with rfl | ⟨cons, w4, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
      | cons x xs => cases xs <;> simp at he
    | l :: l2 :: ls, _, _, _, _, ls', .cons _ hs, he => by
      cases ls' with
      | nil => simp at he
      | cons x xs => simp at he; exact steps_end hs (ls' := xs) he.2

/-- **Between top-level calls, nothing is open.** -/
theorem act_idle {X : Ext} {env : Env} {w w' : World} {a : Act} {ls : List Label} (hi : Idle w)
    (h : stepAct X env w a = some (w', ls)) : Idle w' := by
  have hs := act_steps X env w a w' ls h
  obtain ⟨sender, c, inner, ok⟩ := a
  apply steps_idle hs hi
  cases hc : c.isExec
  · -- a single step that can happen anywhere
    left
    unfold stepAct at h
    split at h; · simp at h
    cases c <;> simp only [Call.isExec, reduceCtorEq] at hc
    all_goals first
      | (obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 h; simp only [Prod.mk.injEq] at he
         rw [← he.2]; simp [Label.prim])
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp [Label.prim])
  · obtain ⟨m, r, ls', rfl, -⟩ := exec_shape hc h
    exact .inr ⟨m, r, .begin m r :: ls', by simp⟩

/-- **Between top-level calls, nothing is open**, in any run. -/
theorem runTop_idle (X : Ext) : ∀ (w : World) (as : List (Env × Act)), Idle w → Idle (runTop X w as).1
  | w, [], h => h
  | w, (env, a) :: rest, h => by
    unfold runTop
    split
    · rename_i w' ls ha
      exact runTop_idle X w' rest (act_idle h ha)
    · exact runTop_idle X w rest h

/-- **Executions never interleave, in any run**: within each committed
    top-level call, no execution begins while another is open. -/
theorem runTop_noNest (X : Ext) : ∀ (w : World) (as : List (Env × Act)), Idle w →
    ∀ seg ∈ (runTop X w as).2, noNest false seg.2 = true
  | w, [], _ => by simp [runTop]
  | w, (env, a) :: rest, h => by
    unfold runTop
    split
    · rename_i w' ls ha
      intro seg hseg
      simp only [List.mem_cons] at hseg
      rcases hseg with rfl | hseg
      · have := steps_noNest (act_steps X env w a w' ls ha)
        rw [h.1] at this; exact this
      · exact runTop_noNest X w' rest (act_idle h ha) seg hseg
    · exact runTop_noNest X w rest h

/-- **Without the owner, over any run** (any blocks, any calls, any
    nesting): no configuration or code changes; a membership only loses
    uses or is cleared, and only if its module was some step's actor;
    `consumed` entries are only set, and only some actor's; and no
    allowance pays out more at any time `T` from the last block on. -/
theorem nonOwner_runs {X : Ext} {T : Nat} :
    ∀ {segs : List (Env × List Label)} {w w' : World}, Runs X segs w w' →
      (∀ seg ∈ segs, seg.1.now ≤ T ∧ ∀ l ∈ seg.2, l.byOwner = false) →
      cfgOf w'.s = cfgOf w.s ∧ w'.code = w.code ∧
      (∀ r m, MemberDecr (w.s.members r m) (w'.s.members r m) ∧
        (w'.s.members r m ≠ w.s.members r m → ∃ seg ∈ segs, ∃ l ∈ seg.2, l.actor = some m)) ∧
      (∀ m d, (w.consumed m d = true → w'.consumed m d = true) ∧
        (w'.consumed m d ≠ w.consumed m d → ∃ seg ∈ segs, ∃ l ∈ seg.2, l.actor = some m)) ∧
      (∀ k, NoGain T (w.s.allowances k) (w'.s.allowances k))
  | [], _, _, .nil _, _ =>
    ⟨rfl, rfl, fun _ _ => ⟨memberDecr_refl _, fun h => absurd rfl h⟩,
      fun _ _ => ⟨id, fun h => absurd rfl h⟩, fun _ => noGain_refl _ _⟩
  | (env, ls) :: rest, w, w', .cons (w1 := w1) hs hr, hall => by
    obtain ⟨hT, hown⟩ := hall (env, ls) (by simp)
    obtain ⟨c1, d1, -, m1, k1, a1⟩ := nonOwner_steps hs hown
    obtain ⟨c2, d2, m2, k2, a2⟩ := nonOwner_runs hr (fun seg h => hall seg (by simp [h]))
    refine ⟨c2.trans c1, d2.trans d1, fun r m => ⟨memberDecr_trans (m1 r m).1 (m2 r m).1, ?_⟩,
      fun m d => ⟨fun h0 => (k2 m d).1 ((k1 m d).1 h0), ?_⟩,
      fun k => noGain_trans (noGain_weaken hT (a1 k)) (a2 k)⟩
    · intro hne
      by_cases e : w1.s.members r m = w.s.members r m
      · rw [← e] at hne
        obtain ⟨seg, hseg, l, hl, ha⟩ := (m2 r m).2 hne
        exact ⟨seg, by simp [hseg], l, hl, ha⟩
      · obtain ⟨l, hl, ha⟩ := (m1 r m).2 e
        exact ⟨(env, ls), by simp, l, hl, ha⟩
    · intro hne
      by_cases e : w1.consumed m d = w.consumed m d
      · rw [← e] at hne
        obtain ⟨seg, hseg, l, hl, ha⟩ := (k2 m d).2 hne
        exact ⟨seg, by simp [hseg], l, hl, ha⟩
      · obtain ⟨l, hl, ha⟩ := (k1 m d).2 e
        exact ⟨(env, ls), by simp, l, hl, ha⟩

/-- `code_stable` and `consumed_mono` over runs. -/
theorem runs_stable {X : Ext} : ∀ {segs : List (Env × List Label)} {w w' : World}, Runs X segs w w' →
    (∀ a, w.code a ≠ [] → w'.code a = w.code a) ∧ (∀ m d, w.consumed m d = true → w'.consumed m d = true)
  | [], _, _, .nil _ => ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | _ :: _, _, _, .cons hs hr => by
    obtain ⟨c2, k2⟩ := runs_stable hr
    refine ⟨fun a ha => ?_, fun m d h => k2 m d (consumed_mono hs m d h)⟩
    have e := code_stable hs a ha
    rw [c2 a (by rw [e]; exact ha), e]

end Access
