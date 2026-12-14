import Access.Owner

/-!
# Executions: reentrancy and attribution

- `exec_guarded`: with the guard set, every execution entry point reverts,
  whoever calls it and whatever it carries (`nonReentrant`).
- `guarded_act`, `guarded_list`: calls made while the guard is set commit
  only owner setters, `renounceRole`, `invalidate` (and `setUp`, which
  `initialized` blocks), and leave the guard and the authenticated module
  as they were.
- `exec_shape`: so an execution's labels are `begin`, then only such
  steps (what happened during the avatar's call), then `finish`.
- `steps_noNest`: in any chain from a world with the guard off, no
  execution begins while another is open.
- `exec_attributed`: an execution runs only for a module that sent it
  (an enabled module) or signed it (the `RoleTx` module, its signature
  checked), holding a membership of a non-zero role valid at the block
  time; `_authorize` passed; and the use is charged, after the call, to
  that membership as it is then.
- `relayed_once`: once a signed execution commits, every later relay of
  the same `RoleTx` reverts, with any signature, after any steps.
- `membersWf_steps`: every membership is cleared or has a use left.
-/

namespace Access
open MultiSend EndToEnd

/-- The changes that can happen while the avatar's call runs. -/
def Label.prim : Label → Bool
  | .begin _ _ | .finish _ _ => false
  | _ => true

def Call.isExec : Call → Bool
  | .execFromModule _ _ _ _ | .execWithRole _ _ _ _ _ | .execSigned _ _ => true
  | _ => false

/-! ## Reentrancy -/

/-- **`nonReentrant`.** With the guard set, an execution entry point
    reverts, for any sender, arguments, and calls it would make. -/
theorem exec_guarded {X : Ext} {env : Env} {w : World} (hg : w.guard = true) {sender : Nat} {c : Call}
    (hc : c.isExec = true) (inner : List Act) (ok : Bool) :
    stepAct X env w (.call sender c inner ok) = none := by
  unfold stepAct
  split; · rfl
  cases c <;> simp_all [Call.isExec]

theorem ownerStep_frame {X : Ext} {env : Env} {w w' : World} {sender : Nat} {c : Call}
    (h : ownerStep X env w sender c = some w') :
    w'.guard = w.guard ∧ w'.auth = w.auth ∧ w'.consumed = w.consumed ∧ w'.initialized = w.initialized := by
  unfold ownerStep at h
  split at h; · simp at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A call made while the guard is set commits only steps that can happen
    during the avatar's call, and keeps the guard and module. -/
theorem guarded_act {X : Ext} {env : Env} {w w' : World} {a : Act} {ls : List Label}
    (hg : w.guard = true) (h : stepAct X env w a = some (w', ls)) :
    (∀ l ∈ ls, l.prim = true) ∧ w'.guard = true ∧ w'.auth = w.auth := by
  obtain ⟨sender, c, inner, ok⟩ := a
  unfold stepAct at h
  split at h; · simp at h
  cases c with
  | setUp o a t e =>
    obtain ⟨w1, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    unfold setUpStep at h1
    split at h1; · simp at h1
    split at h1; · simp at h1
    split at h1; · simp at h1
    simp only [Option.some.injEq] at h1; subst h1
    exact ⟨by simp [Label.prim], hg, rfl⟩
  | renounceRole r =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Label.prim], hg, rfl⟩
  | invalidate d =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Label.prim], hg, rfl⟩
  | execFromModule => simp at h
  | execWithRole => simp at h
  | execSigned => simp at h
  | _ =>
    obtain ⟨w1, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨e1, e2, -, -⟩ := ownerStep_frame h1
    exact ⟨by simp [Label.prim], e1.trans hg, e2⟩

theorem guarded_list {X : Ext} {env : Env} :
    ∀ {w : World} (as : List Act), w.guard = true →
      (∀ l ∈ (stepList X env w as).2, l.prim = true) ∧ (stepList X env w as).1.guard = true ∧
        (stepList X env w as).1.auth = w.auth
  | w, [], hg => by simp [stepList, hg]
  | w, a :: as, hg => by
    unfold stepList
    split
    · rename_i w1 ls1 h1
      obtain ⟨p1, g1, a1⟩ := guarded_act hg h1
      obtain ⟨p2, g2, a2⟩ := guarded_list (w := w1) as g1
      simp only
      refine ⟨fun l hl => ?_, g2, a2.trans a1⟩
      rcases List.mem_append.1 hl with hl | hl
      · exact p1 l hl
      · exact p2 l hl
    · exact guarded_list as hg

/-- **An execution's steps**: `begin`, then only what can happen during
    the avatar's call (owner setters, `renounceRole`, `invalidate`), then
    `finish`. No other execution starts inside it. -/
theorem exec_shape {X : Ext} {env : Env} {w w' : World} {sender : Nat} {c : Call} {inner : List Act}
    {ok : Bool} {ls : List Label} (hc : c.isExec = true)
    (h : stepAct X env w (.call sender c inner ok) = some (w', ls)) :
    ∃ m r ls', ls = .begin m r :: ls' ++ [.finish m r] ∧ ∀ l ∈ ls', l.prim = true := by
  have key : ∀ {w2 : World} {m r : Nat} {cons : List Consumption}, w2.guard = true →
      (match stepList X env w2 inner with
        | (w3, ls) => (settle env w3 m r cons).map fun w4 =>
            (({ w4 with guard := false, auth := 0 } : World), Label.begin m r :: ls ++ [Label.finish m r]))
        = some (w', ls) →
      ∃ m r ls', ls = .begin m r :: ls' ++ [.finish m r] ∧ ∀ l ∈ ls', l.prim = true := by
    intro w2 m r cons hg2 h
    have hp := (guarded_list (X := X) (env := env) inner hg2).1
    generalize hq : stepList X env w2 inner = q at h hp
    obtain ⟨w3, ls3⟩ := q
    obtain ⟨w4, -, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    exact ⟨m, r, ls3, he.2.symm, hp⟩
  unfold stepAct at h
  split at h; · simp at h
  cases c <;> simp only [Call.isExec, reduceCtorEq] at hc
  · simp only at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    cases ok
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨_, _, [], by rw [← h.2]; rfl, by simp⟩
    · exact key rfl h
  · simp only at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    cases ok
    · simp at h
    · exact key rfl h
  · simp only at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    cases ok
    · simp at h
    · exact key rfl h

/-- Whether a label sequence ever begins an execution while one is open
    (`o`: one is open at the start). -/
def noNest : Bool → List Label → Bool
  | _, [] => true
  | false, .begin _ _ :: ls => noNest true ls
  | true, .begin _ _ :: _ => false
  | _, .finish _ _ :: ls => noNest false ls
  | o, _ :: ls => noNest o ls

theorem one_guard {X : Ext} {env : Env} {l : Label} {w w' : World} (h : One X env l w w')
    (hp : l.prim = true) : w'.guard = w.guard := by
  cases l with
  | owner c => exact (ownerStep_frame h.2.2).1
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

/-- **Executions never interleave.** In any chain of committed steps, an
    execution begins only when none is open: the guard is off exactly
    between a `finish` (or the start) and the next `begin`. -/
theorem steps_noNest {X : Ext} {env : Env} :
    ∀ {ls : List Label} {w w' : World}, Steps X env ls w w' → noNest w.guard ls = true
  | [], _, _, .nil _ => by cases ‹World›.guard <;> rfl
  | l :: ls, w, _, .cons (w1 := w1) h1 hs => by
    have ih := steps_noNest hs
    cases l with
    | begin m r =>
      obtain ⟨hg, -, cs, -, rfl⟩ := h1
      rw [hg]; exact ih
    | finish m r =>
      have : w1.guard = false := by
        rcases h1 with rfl | ⟨cons, w4, -, rfl⟩ <;> rfl
      rw [this] at ih
      cases w.guard <;> exact ih
    | owner c =>
      rw [one_guard h1 rfl] at ih
      cases hw : w.guard <;> rw [hw] at ih <;> exact ih
    | setUp =>
      rw [one_guard h1 rfl] at ih
      cases hw : w.guard <;> rw [hw] at ih <;> exact ih
    | renounce =>
      rw [one_guard h1 rfl] at ih
      cases hw : w.guard <;> rw [hw] at ih <;> exact ih
    | invalidate =>
      rw [one_guard h1 rfl] at ih
      cases hw : w.guard <;> rw [hw] at ih <;> exact ih

/-! ## Attribution -/

/-- A module's membership of `r` is valid at `now`: set, started, not
    expired (`_authenticate`). -/
def ValidAt (w : World) (now r m : Nat) : Prop :=
  r ≠ 0 ∧ w.s.members r m ≠ 0 ∧ w.s.members r m / 2 ^ 192 % 2 ^ 64 ≤ now ∧
    now ≤ w.s.members r m / 2 ^ 128 % 2 ^ 64

/-- Who an execution entry point ran for, and on what: the module `m`,
    role `r` and transaction, by entry point. -/
def Origin (X : Ext) (env : Env) (w : World) (sender : Nat) (c : Call) (m r to value : Nat)
    (data : Bytes) (op : Nat) : Prop :=
  (c = .execFromModule to value data op ∧ m = sender ∧ w.s.modules sender ≠ 0 ∧
      r = w.s.defaultRoles sender) ∨
  (c = .execWithRole to value data op r ∧ m = sender ∧ w.s.modules sender ≠ 0) ∨
  (∃ rt sig, c = .execSigned rt sig ∧ m = rt.module ∧ r = rt.roleKey ∧ to = rt.to ∧ value = rt.value ∧
    data = rt.data ∧ op = rt.op ∧
    signedBy X { w with guard := true } (digest X.K env.chainId env.self rt) sig = m ∧
    m ≠ 0 ∧ w.s.modules m ≠ 0 ∧ env.now ≤ rt.deadline ∧
    w.consumed m (digest X.K env.chainId env.self rt) = false)

/-- **Attribution.** An execution entry point that commits ran a
    transaction `(to, value, data, op)` under role `r` for module `m`:
    - `m` sent it and is an enabled module (`execTransactionFromModule*`
      with its default role, `execTransactionWithRole`), or `m` is the
      `RoleTx`'s module, `signedBy` returned `m` on the digest, `m` is an
      enabled module, the digest was unused by `m` and the deadline not
      passed (`execTransactionWithRoleSigned`), and the transaction is
      the `RoleTx`'s;
    - `m`'s membership of `r` was valid at the block time;
    - `_authorize` let the transaction through with consumptions `cons`
      (so `executed_authorized` applies), on the world as it was;
    - either the call failed and nothing but the guard changed (only
      `execTransactionFromModule*`), or it succeeded and, after the calls
      made during it (`stepList`), `_settle` charged `cons` and one use of
      `m`'s membership of `r`, as they are then. -/
theorem exec_attributed {X : Ext} {env : Env} {w w' : World} {sender : Nat} {c : Call}
    {inner : List Act} {ok : Bool} {ls : List Label} (hc : c.isExec = true)
    (h : stepAct X env w (.call sender c inner ok) = some (w', ls)) :
    ∃ m r to value data op cons cs,
      Origin X env w sender c m r to value data op ∧ ValidAt w env.now r m ∧
      (((∀ rt sig, c ≠ .execSigned rt sig) ∧ cs = w.consumed) ∨
        ∃ rt sig, c = .execSigned rt sig ∧ cs = mark w.consumed m (digest X.K env.chainId env.self rt)) ∧
      authorize (reg X { w with guard := true, auth := m, consumed := cs })
        (roleOf w.s r) (evalOf X { w with guard := true, auth := m, consumed := cs }) to value data op = some cons ∧
      ((ok = false ∧ (∃ to' v' d' o', c = .execFromModule to' v' d' o') ∧ w' = w ∧
          ls = [.begin m r, .finish m r]) ∨
       (ok = true ∧ ∃ w3 ls3 w4,
          stepList X env { w with guard := true, auth := m, consumed := cs } inner = (w3, ls3) ∧
          settle env w3 m r cons = some w4 ∧ w' = { w4 with guard := false, auth := 0 } ∧
          w4.s.members r m = settleMembership (w3.s.members r m) ∧
          ls = .begin m r :: ls3 ++ [.finish m r])) := by
  have tail : ∀ {cs : Consumed} {m r : Nat} {cons : List Consumption},
      (match stepList X env { w with guard := true, auth := m, consumed := cs } inner with
        | (w3, ls) => (settle env w3 m r cons).map fun w4 =>
            (({ w4 with guard := false, auth := 0 } : World), Label.begin m r :: ls ++ [Label.finish m r]))
        = some (w', ls) →
      ∃ w3 ls3 w4,
          stepList X env { w with guard := true, auth := m, consumed := cs } inner = (w3, ls3) ∧
          settle env w3 m r cons = some w4 ∧ w' = { w4 with guard := false, auth := 0 } ∧
          w4.s.members r m = settleMembership (w3.s.members r m) ∧
          ls = .begin m r :: ls3 ++ [.finish m r] := by
    intro cs m r cons h
    generalize hq : stepList X env { w with guard := true, auth := m, consumed := cs } inner = q at h
    obtain ⟨w3, ls3⟩ := q
    obtain ⟨w4, hs, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    have hm := (settle_spec' hs).2.1
    refine ⟨w3, ls3, w4, rfl, hs, he.1.symm, ?_, he.2.symm⟩
    rw [hm]; simp [upd2]
  unfold stepAct at h
  split at h; · simp at h
  cases c with
  | execFromModule to value data op =>
    simp only at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i hmod
    split at h; · simp at h
    split at h; · simp at h
    rename_i m hm
    obtain ⟨hms, h1, h2, h3, h4⟩ := authenticate_some hm
    simp only at hms h2 h3 h4; subst hms
    split at h; · simp at h
    rename_i cons hcons
    have hw : ({ w with guard := true, auth := m, consumed := w.consumed } : World) =
        { w with guard := true, auth := m } := rfl
    refine ⟨m, w.s.defaultRoles m, to, value, data, op, cons, w.consumed,
      .inl ⟨rfl, rfl, by simpa using hmod, rfl⟩, ⟨h1, h2, h3, h4⟩,
      .inl ⟨fun _ _ => by simp, rfl⟩, by rw [hw]; exact hcons, ?_⟩
    cases ok
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      left
      refine ⟨rfl, ⟨_, _, _, _, rfl⟩, ?_, h.2.symm⟩
      rw [← h.1]
      cases w; simp_all
    · exact .inr ⟨rfl, tail h⟩
  | execWithRole to value data op r =>
    simp only at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i hmod
    split at h; · simp at h
    rename_i m hm
    obtain ⟨hms, h1, h2, h3, h4⟩ := authenticate_some hm
    simp only at hms h2 h3 h4; subst hms
    split at h; · simp at h
    rename_i cons hcons
    refine ⟨m, r, to, value, data, op, cons, w.consumed,
      .inr (.inl ⟨rfl, rfl, by simpa using hmod⟩), ⟨h1, h2, h3, h4⟩,
      .inl ⟨fun _ _ => by simp, rfl⟩, hcons, ?_⟩
    cases ok
    · simp at h
    · exact .inr ⟨rfl, tail h⟩
  | execSigned rt sig =>
    simp only at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i cs x hrel
    obtain ⟨rfl, hsm, hs0, hmod, hdl, hfree, rfl⟩ := relay_ok hrel
    split at h; · simp at h
    rename_i m hm
    obtain ⟨hms, h1, h2, h3, h4⟩ := authenticate_some hm
    simp only at hms h2 h3 h4
    split at h; · simp at h
    rename_i cons hcons
    subst hms
    refine ⟨_, rt.roleKey, rt.to, rt.value, rt.data, rt.op, cons, _,
      .inr (.inr ⟨rt, sig, rfl, hsm, rfl, rfl, rfl, rfl, rfl, rfl, hs0, by simpa using hmod, hdl, hfree⟩),
      ⟨h1, h2, h3, h4⟩, .inr ⟨rt, sig, rfl, rfl⟩, ?_, ?_⟩
    · simpa [hsm] using hcons
    · cases ok
      · simp at h
      · exact .inr ⟨rfl, by simpa [hsm] using tail h⟩
  | _ => simp [Call.isExec] at hc

/-! ## Signed executions run at most once -/

/-- **A signed `RoleTx` executes at most once**, whatever happens
    afterwards and with whatever signature: once a relay of it commits
    (its module `m` marked the digest), every later relay of it reverts.
    Generalizes `EndToEnd.run_once` (relays and invalidations only) to the
    whole contract: no step of anyone, the owner included, clears
    `consumed`. -/
theorem relayed_once {X : Ext} {env env' : Env} {w w1 w2 : World} {sender sender' : Nat}
    {rt : RoleTx} {sig sig' : Bytes} {inner inner' : List Act} {ok ok' : Bool} {ls ls' : List Label}
    (h : stepAct X env w (.call sender (.execSigned rt sig) inner ok) = some (w1, ls))
    (hs : Steps X env' ls' w1 w2) (he : env'.chainId = env.chainId ∧ env'.self = env.self) :
    stepAct X env' w2 (.call sender' (.execSigned rt sig') inner' ok') = none := by
  have hc1 : w1.consumed rt.module (digest X.K env.chainId env.self rt) = true := by
    obtain ⟨m, r, _, _, _, _, cons, cs, ho, -, hcs, -, hfin⟩ := exec_attributed (by rfl) h
    rcases ho with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨rt', sig'', hc, hm, -⟩
    · cases hc
    · cases hc
    simp only [Call.execSigned.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    subst hm
    rcases hcs with ⟨hne, -⟩ | ⟨rt2, sig2, hc2, rfl⟩
    · exact absurd rfl (hne rt sig)
    simp only [Call.execSigned.injEq] at hc2
    obtain ⟨rfl, rfl⟩ := hc2
    rcases hfin with ⟨-, ⟨_, _, _, _, hc⟩, -⟩ | ⟨-, w3, ls3, w4, hl, hs4, rfl, -, -⟩
    · cases hc
    let w2' : World := { w with guard := true, auth := rt.module,
                                consumed := mark w.consumed rt.module (digest X.K env.chainId env.self rt) }
    have hst := list_steps X env w2' inner
    rw [hl] at hst
    have h3 := consumed_mono hst rt.module (digest X.K env.chainId env.self rt) (by simp [w2', mark])
    show w4.consumed _ _ = true
    rw [(settle_spec' hs4).2.2.2.2.2]; exact h3
  have hc2 := consumed_mono hs _ _ hc1
  rw [← he.1, ← he.2] at hc2
  unfold stepAct
  split; · rfl
  simp only
  split; · rfl
  split; · rfl
  split; · rfl
  rename_i cs x hrel
  obtain ⟨-, hsm, -, -, -, hfree, -⟩ := relay_ok hrel
  rw [hsm, hc2] at hfree
  simp at hfree

/-! ## Memberships keep a use -/

/-- Every membership is cleared or has a use left (and fits its word). -/
def MembersWf (s : Store) : Prop :=
  ∀ r m, s.members r m = 0 ∨ (0 < s.members r m % 2 ^ 128 ∧ s.members r m < 2 ^ 256)

theorem memberWord_wf {st en u : Nat} (h1 : st < 2 ^ 64) (h2 : en < 2 ^ 64) (h3 : u < 2 ^ 128) :
    0 < memberWord st en u % 2 ^ 128 ∧ memberWord st en u < 2 ^ 256 := by
  unfold memberWord MAX64 MAX128
  split <;> split <;> omega

theorem enableModule_members {s s' : Store} {m : Nat} (h : enableModule s m = some s') :
    s'.members = s.members := by
  unfold enableModule at h
  split at h; · simp at h
  split at h; · simp at h
  simp only [Option.some.injEq] at h; rw [← h]

theorem grantRole_wf {s s' : Store} {m r st en u : Nat} (hw : MembersWf s)
    (h1 : st < 2 ^ 64) (h2 : en < 2 ^ 64) (h3 : u < 2 ^ 128) (h : grantRole s m r st en u = some s') :
    MembersWf s' := by
  have hm : s'.members = upd2 s.members r m (memberWord st en u) := by
    unfold grantRole at h
    simp only at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h]
    · rw [enableModule_members h]
  intro r' m'
  rw [hm]; simp only [upd2]
  split
  · exact .inr (memberWord_wf h1 h2 h3)
  · exact hw r' m'

theorem revoke_wf {s : Store} {m r : Nat} (hw : MembersWf s) :
    MembersWf { s with members := upd2 s.members r m 0 } := by
  intro r' m'; simp only [upd2]; split
  · exact .inl rfl
  · exact hw r' m'

theorem assignRoles_wf {m : Nat} : ∀ {s s' : Store} (rs : List Nat) (bs : List Bool), MembersWf s →
    assignRoles s m rs bs = some s' → MembersWf s'
  | s, s', [], _, hw, h => by simp only [assignRoles, Option.some.injEq] at h; rw [← h]; exact hw
  | s, s', _ :: _, [], hw, h => by simp [assignRoles] at h
  | s, s', r :: rs, b :: bs, hw, h => by
    simp only [assignRoles] at h
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    apply assignRoles_wf rs bs _ h2
    cases b
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h1; rw [← h1]; exact revoke_wf hw
    · simp only [ite_true] at h1
      exact grantRole_wf hw (by decide) (by decide) (by decide) h1

theorem setter_wf {X : Ext} {env : Env} {s s' : Store} {code code' : Nat → Bytes} {c : Call}
    (hv : c.Valid) (hw : MembersWf s) (h : setter X env s code c = some (s', code')) : MembersWf s' := by
  cases c <;> simp only [setter] at h
  case grantRole m r st en u =>
    obtain ⟨s1, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.1]
    obtain ⟨-, -, a, b, c⟩ := hv
    exact grantRole_wf hw a b c h1
  case revokeRole m r =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact revoke_wf hw
  case assignRoles m rs bs =>
    obtain ⟨s1, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.1]
    exact assignRoles_wf rs bs hw h1
  case enableModule m =>
    obtain ⟨s1, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.1]
    intro r m'; rw [enableModule_members h1]; exact hw r m'
  case disableModule p m =>
    obtain ⟨s1, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.1]
    unfold disableModule at h1
    split at h1; · simp at h1
    split at h1; · simp at h1
    simp only [Option.some.injEq] at h1; rw [← h1]; exact hw
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hw)
    | (obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 h; simp only [Prod.mk.injEq] at he; rw [← he.1]; exact hw)
    | (split at h
       · simp at h
       · first
         | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hw)
         | (obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 h; simp only [Prod.mk.injEq] at he; rw [← he.1]; exact hw))
    | (split at h <;> (try split at h) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        rw [← h.1] <;> exact hw)

theorem settleMembership_wf {x : Nat} (h : x = 0 ∨ (0 < x % 2 ^ 128 ∧ x < 2 ^ 256)) :
    settleMembership x = 0 ∨ (0 < settleMembership x % 2 ^ 128 ∧ settleMembership x < 2 ^ 256) := by
  unfold settleMembership
  split
  · exact h
  · split
    · exact .inl rfl
    · right; omega

theorem one_wf {X : Ext} {env : Env} {l : Label} {w w' : World} (h : One X env l w w')
    (hw : MembersWf w.s) : MembersWf w'.s := by
  cases l with
  | owner c =>
    obtain ⟨hv, -, h⟩ := h
    unfold ownerStep at h
    split at h; · simp at h
    obtain ⟨⟨s', code'⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact setter_wf hv hw hs
  | setUp =>
    obtain ⟨-, o, a, t, e, h⟩ := h
    unfold setUpStep at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    simp only [Option.some.injEq] at h; rw [← h]; exact hw
  | renounce => subst h; exact revoke_wf hw
  | invalidate => subst h; exact hw
  | begin => obtain ⟨-, -, cs, -, rfl⟩ := h; exact hw
  | finish m r =>
    rcases h with rfl | ⟨cons, w4, hs, rfl⟩
    · exact hw
    · intro r' m'
      show w4.s.members r' m' = 0 ∨ _
      rw [(settle_spec' hs).2.1]; simp only [upd2]
      split
      · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact settleMembership_wf (hw r' m')
      · exact hw r' m'

/-- **A membership is cleared or has a use left**, in every world reached
    from one where that holds: `grantRole` stores at least one use (`0`
    means unlimited), and settlement clears the word at its last use. So
    `_authenticate`, which checks only that the word is set and its window,
    lets through only memberships with uses left. -/
theorem membersWf_steps {X : Ext} {env : Env} :
    ∀ {ls : List Label} {w w' : World}, Steps X env ls w w' → MembersWf w.s → MembersWf w'.s
  | [], _, _, .nil _, h => h
  | _ :: _, _, _, .cons h1 hs, h => membersWf_steps hs (one_wf h1 h)

end Access
