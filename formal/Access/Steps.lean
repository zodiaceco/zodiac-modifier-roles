import Access.State

/-!
# What each committed state change is

`stepAct` returns, with the world after a call, the labels of the state
changes it committed, in order. Here each label gets the relation `One` it
satisfies between the world before and after it, and `act_steps` shows that
every call's result is such a chain (`Steps`). The theorems of `Access`
are then statements about `One` and `Steps`, for every call, every nesting
and every evaluator, unwrapper and signer.

- `owner c`: the owner-only setter `c`, run by the current owner.
- `setUp`: `setUp`, only before initialization.
- `renounce m r`: `members[r][m]` cleared.
- `invalidate m d`: `consumed[m][d]` set.
- `begin m r`: an execution starts with the guard off and no module
  authenticated; it sets both, and for a relayed one marks `m`'s digest.
- `finish m r`: the guard and the module are reset; if the call succeeded,
  `_settle` ran on the world as it is then.
-/

namespace Access
open MultiSend EndToEnd

/-- The relation each label stands for. -/
def One (X : Ext) (env : Env) : Label → World → World → Prop
  | .owner c, w, w' => c.Valid ∧ c.ownerOnly = true ∧ ownerStep X env w w.s.owner c = some w'
  | .setUp, w, w' => w.initialized = false ∧ ∃ o a t e, setUpStep w o a t e = some w'
  | .renounce m r, w, w' => w' = { w with s := { w.s with members := upd2 w.s.members r m 0 } }
  | .invalidate m d, w, w' => w' = { w with consumed := mark w.consumed m d }
  | .begin m _, w, w' => w.guard = false ∧ w.auth = 0 ∧
      ∃ cs, (cs = w.consumed ∨ ∃ d, cs = mark w.consumed m d) ∧
        w' = { w with guard := true, auth := m, consumed := cs }
  | .finish m r, w, w' =>
      w' = { w with guard := false, auth := 0 } ∨
      ∃ cons w4, settle env w m r cons = some w4 ∧ w' = { w4 with guard := false, auth := 0 }

/-- A chain of labelled changes. -/
inductive Steps (X : Ext) (env : Env) : List Label → World → World → Prop
  | nil (w : World) : Steps X env [] w w
  | cons {l : Label} {ls : List Label} {w w1 w2 : World} :
      One X env l w w1 → Steps X env ls w1 w2 → Steps X env (l :: ls) w w2

theorem Steps.append {X : Ext} {env : Env} :
    ∀ {ls1 ls2 : List Label} {w w1 w2 : World},
      Steps X env ls1 w w1 → Steps X env ls2 w1 w2 → Steps X env (ls1 ++ ls2) w w2
  | [], _, _, _, _, .nil _, h2 => h2
  | _ :: _, _, _, _, _, .cons h1 hs, h2 => .cons h1 (Steps.append hs h2)

theorem Steps.single {X : Ext} {env : Env} {l : Label} {w w' : World} (h : One X env l w w') :
    Steps X env [l] w w' := .cons h (.nil _)

theorem setter_ownerOnly {X : Ext} {env : Env} {s : Store} {code : Nat → Bytes} {c : Call}
    {r : Store × (Nat → Bytes)} (h : setter X env s code c = some r) : c.ownerOnly = true := by
  cases c <;> simp_all [setter, Call.ownerOnly]

theorem ownerStep_owner {X : Ext} {env : Env} {w w' : World} {sender : Nat} {c : Call}
    (h : ownerStep X env w sender c = some w') : sender = w.s.owner ∧ c.ownerOnly = true := by
  unfold ownerStep at h
  by_cases hs : sender ≠ w.s.owner
  · rw [ite_t hs] at h; simp at h
  · rw [ite_f hs] at h
    obtain ⟨⟨s', code'⟩, hset, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨Decidable.not_not.1 hs, setter_ownerOnly hset⟩

/-- The common tail of the three executions: after `begin`, the calls during
    the avatar's call, then `finish` with settlement. -/
theorem tail_steps {X : Ext} {env : Env} {w2 w' : World} {m r : Nat} {cons : List Consumption}
    {p : World × List Label} {ls : List Label}
    (hL : Steps X env p.2 w2 p.1)
    (h : (settle env p.1 m r cons).map (fun w4 => ({ w4 with guard := false, auth := 0 } : World)) = some w')
    (hls : ls = p.2 ++ [.finish m r]) :
    Steps X env ls w2 w' := by
  obtain ⟨w4, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  subst hls
  exact hL.append (.single (.inr ⟨cons, w4, hs, rfl⟩))

theorem authenticate_some {w : World} {now r m : Nat} (h : authenticate w now r = some m) :
    m = w.auth ∧ r ≠ 0 ∧ w.s.members r m ≠ 0 ∧ w.s.members r m / 2 ^ 192 % 2 ^ 64 ≤ now ∧
      now ≤ w.s.members r m / 2 ^ 128 % 2 ^ 64 := by
  unfold authenticate at h
  by_cases h0 : r = 0
  · simp [h0] at h
  · simp only [h0, ite_false] at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨rfl, h0, ?_, ?_, ?_⟩ <;> omega

/-- The end of an execution whose call succeeded. -/
theorem exec_tail {X : Ext} {env : Env} {w2 w' : World} {m r : Nat} {cons : List Consumption}
    {inner : List Act} {ls : List Label}
    (hL : Steps X env (stepList X env w2 inner).2 w2 (stepList X env w2 inner).1)
    (h : (match stepList X env w2 inner with
          | (w3, ls) => (settle env w3 m r cons).map fun w4 =>
              (({ w4 with guard := false, auth := 0 } : World), Label.begin m r :: ls ++ [Label.finish m r]))
          = some (w', ls)) :
    ∃ ls', ls = .begin m r :: ls' ∧ Steps X env ls' w2 w' := by
  generalize hp : stepList X env w2 inner = p at h hL
  obtain ⟨w3, ls3⟩ := p
  simp only at h hL
  obtain ⟨w4, hs, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, rfl, hL.append (.single (.inr ⟨cons, w4, hs, rfl⟩))⟩

mutual
/-- **Every call is a chain of labelled changes.** Whatever it runs during
    the avatar's call. -/
theorem act_steps (X : Ext) (env : Env) :
    ∀ (w : World) (a : Act) (w' : World) (ls : List Label),
      stepAct X env w a = some (w', ls) → Steps X env ls w w'
  | w, .call sender c inner ok, w', ls, h => by
    unfold stepAct at h
    by_cases hv : c.Valid
    · rw [ite_f (not_not_intro hv)] at h
      cases c with
      | setUp o a t e =>
        obtain ⟨w1, h1, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        refine .single ⟨?_, o, a, t, e, h1⟩
        unfold setUpStep at h1
        cases hi : w.initialized
        · rfl
        · simp [hi] at h1
      | renounceRole r =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .single rfl
      | invalidate d =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .single rfl
      | execFromModule to value data op =>
        simp only at h
        split at h; · simp at h
        rename_i hg
        split at h; · simp at h
        rename_i ha
        split at h; · simp at h
        split at h; · simp at h
        split at h; · simp at h
        rename_i m hm
        obtain ⟨hms, -⟩ := authenticate_some hm
        simp only at hms; subst hms
        split at h; · simp at h
        have hb : One X env (.begin m (w.s.defaultRoles m)) w
            { w with guard := true, auth := m } :=
          ⟨by simpa using hg, by simpa using ha, w.consumed, .inl rfl, rfl⟩
        cases ok
        · simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .cons hb (.single (.inl rfl))
        · simp only [ite_true] at h
          obtain ⟨ls', rfl, hs⟩ := exec_tail (list_steps X env _ inner) h
          exact .cons hb hs
      | execWithRole to value data op r =>
        simp only at h
        split at h; · simp at h
        rename_i hg
        split at h; · simp at h
        rename_i ha
        split at h; · simp at h
        split at h; · simp at h
        rename_i m hm
        obtain ⟨hms, -⟩ := authenticate_some hm
        simp only at hms; subst hms
        split at h; · simp at h
        have hb : One X env (.begin m r) w { w with guard := true, auth := m } :=
          ⟨by simpa using hg, by simpa using ha, w.consumed, .inl rfl, rfl⟩
        cases ok
        · simp at h
        · simp only [ite_true] at h
          obtain ⟨ls', rfl, hs⟩ := exec_tail (list_steps X env _ inner) h
          exact .cons hb hs
      | execSigned rt sig =>
        simp only at h
        split at h; · simp at h
        rename_i hg
        split at h; · simp at h
        rename_i ha
        split at h; · simp at h
        rename_i cs x hr
        obtain ⟨rfl, -, -, -, -, -, rfl⟩ := relay_ok hr
        split at h; · simp at h
        rename_i m hm
        obtain ⟨hms, -⟩ := authenticate_some hm
        simp only at hms; subst hms
        split at h; · simp at h
        have hb : One X env (.begin (signedBy X { w with guard := true } (digest X.K env.chainId env.self rt) sig) rt.roleKey) w
            { w with guard := true, auth := signedBy X { w with guard := true } (digest X.K env.chainId env.self rt) sig,
                     consumed := mark w.consumed _ (digest X.K env.chainId env.self rt) } :=
          ⟨by simpa using hg, by simpa using ha, _, .inr ⟨_, rfl⟩, rfl⟩
        cases ok
        · simp at h
        · simp only [ite_true] at h
          obtain ⟨ls', rfl, hs⟩ := exec_tail (list_steps X env _ inner) h
          exact .cons hb hs
      | _ =>
        obtain ⟨w1, h1, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨rfl, ho⟩ := ownerStep_owner h1
        exact .single ⟨hv, ho, h1⟩
    · rw [ite_t hv] at h; simp at h

theorem list_steps (X : Ext) (env : Env) :
    ∀ (w : World) (as : List Act), Steps X env (stepList X env w as).2 w (stepList X env w as).1
  | w, [] => by simp only [stepList]; exact .nil _
  | w, a :: as => by
    unfold stepList
    split
    · rename_i w' ls ha
      have h1 := act_steps X env w a w' ls ha
      have h2 := list_steps X env w' as
      simp only
      exact h1.append h2
    · exact list_steps X env w as
end

end Access
