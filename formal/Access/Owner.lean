import Access.Steps
import Allowance.Accrue

/-!
# Who can change what

Access control over any sequence of steps (`specs/core.md`, "Access
control"):

- `nonOwner_one` (one step) and `nonOwner_steps` (any chain): a step that
  is not the owner's changes no configuration (`cfgOf`: owner, avatar,
  target, evaluator, modules, clearances, scopes and their condition
  pointers, allowance parameters, unwrappers, default roles), no code, not
  `initialized`; it changes a membership only by lowering its uses or
  clearing it, and only its actor's; it marks `consumed` entries only for
  its actor and never clears one; and it never raises what an allowance
  can pay at any later time (`NoGain`).
- `owner_needed`: so any other change has an owner step in the chain.
- `consumed_mono`: no step of anyone ever clears `consumed`.
- `code_stable`: no step changes code that is there.
- `membersWf_steps`: a membership is cleared or has a use left.
-/

namespace Access
open MultiSend EndToEnd

/-! ## The owner's fields -/

/-- The configuration: every field of `Store` except the memberships and
    the allowances' balance and timestamp. -/
structure Cfg where
  owner : Nat
  avatar : Nat
  target : Nat
  evaluator : Nat
  modules : Nat → Nat
  clearance : Nat → Nat → Nat
  scope : Nat → Nat → Nat
  allowCfg : Nat → Nat × Nat × Nat
  unwrappers : Nat → Nat
  defaultRoles : Nat → Nat

def cfgOf (s : Store) : Cfg :=
  ⟨s.owner, s.avatar, s.target, s.evaluator, s.modules, s.clearance, s.scope,
    fun k => ((s.allowances k).refill, (s.allowances k).maxRefill, (s.allowances k).period),
    s.unwrappers, s.defaultRoles⟩

/-- Steps only the owner can take. -/
def Label.byOwner : Label → Bool
  | .owner _ | .setUp => true
  | _ => false

/-- Whose own state a step changes. -/
def Label.actor : Label → Option Nat
  | .renounce m _ | .invalidate m _ | .begin m _ | .finish m _ => some m
  | _ => none

/-- A membership only lost uses or was cleared: same validity window and
    fewer uses, or zero. -/
def MemberDecr (x y : Nat) : Prop :=
  y = x ∨ y = 0 ∨ (y / 2 ^ 128 = x / 2 ^ 128 ∧ y % 2 ^ 128 < x % 2 ^ 128)

/-- Settlement of an allowance at `now`: same parameters, the accrued
    timestamp, at most the accrued balance. -/
def Spent (now : Nat) (a a' : Allow) : Prop :=
  a'.refill = a.refill ∧ a'.maxRefill = a.maxRefill ∧ a'.period = a.period ∧
    a'.balance ≤ (accrue now a).1 ∧ a'.timestamp = (accrue now a).2

/-- An allowance that pays out no more, at any time from `T` on: same
    parameters, and at every `t ≥ T` its accrued balance is at most what it
    was. -/
def NoGain (T : Nat) (a a' : Allow) : Prop :=
  a'.refill = a.refill ∧ a'.maxRefill = a.maxRefill ∧ a'.period = a.period ∧
    ∀ t, T ≤ t → (accrue t a').1 ≤ (accrue t a).1

/-! ## Allowances: settlement never adds -/

theorem accrue_bridge (now : Nat) (a : Allow) : accrue now a =
    ((Allowance.accrue ⟨a.refill, a.maxRefill, a.period⟩ ⟨a.balance, a.timestamp⟩ now).balance,
     (Allowance.accrue ⟨a.refill, a.maxRefill, a.period⟩ ⟨a.balance, a.timestamp⟩ now).timestamp) := by
  unfold EndToEnd.accrue Allowance.accrue
  simp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem grow_mono (c : Allowance.Config) {b1 b2 : Nat} (k : Nat) (h : b1 ≤ b2) :
    Allowance.grow c b1 k ≤ Allowance.grow c b2 k := by
  unfold Allowance.grow
  have := Nat.mul_le_mul_left c.refill (Nat.le_refl k)
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem accrue_mono_bal (c : Allowance.Config) {b1 b2 : Nat} (ts t : Nat) (h : b1 ≤ b2) :
    (Allowance.accrue c ⟨b1, ts⟩ t).balance ≤ (Allowance.accrue c ⟨b2, ts⟩ t).balance := by
  rw [Allowance.accrue_eq, Allowance.accrue_eq]
  exact grow_mono c _ h

/-- **Settling never adds.** An allowance settled at `now` accrues, at
    every later time, at most what it would have without the execution.
    (Its stored balance can go up: settlement writes the balance accrued so
    far minus the amount; what it can pay out never does.) -/
theorem spent_noGain {now : Nat} {a a' : Allow} (h : Spent now a a') : NoGain now a a' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun t ht => ?_⟩
  rw [accrue_bridge, accrue_bridge t a]
  simp only
  rw [h1, h2, h3, h5]
  generalize hc : (⟨a.refill, a.maxRefill, a.period⟩ : Allowance.Config) = c
  have e := accrue_bridge now a
  rw [hc] at e
  rw [e] at h4 ⊢
  simp only at h4 ⊢
  calc (Allowance.accrue c ⟨a'.balance, (Allowance.accrue c ⟨a.balance, a.timestamp⟩ now).timestamp⟩ t).balance
      ≤ (Allowance.accrue c ⟨(Allowance.accrue c ⟨a.balance, a.timestamp⟩ now).balance,
          (Allowance.accrue c ⟨a.balance, a.timestamp⟩ now).timestamp⟩ t).balance := accrue_mono_bal c _ _ h4
    _ = (Allowance.accrue c (Allowance.accrue c ⟨a.balance, a.timestamp⟩ now) t).balance := rfl
    _ = (Allowance.accrue c ⟨a.balance, a.timestamp⟩ t).balance := by
        rw [Allowance.accrue_accrue c _ ht]

theorem noGain_refl (T : Nat) (a : Allow) : NoGain T a a :=
  ⟨rfl, rfl, rfl, fun _ _ => Nat.le_refl _⟩

theorem noGain_trans {T : Nat} {a b c : Allow} (h1 : NoGain T a b) (h2 : NoGain T b c) : NoGain T a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun t ht => Nat.le_trans (h2.2.2.2 t ht) (h1.2.2.2 t ht)⟩

theorem noGain_weaken {T T' : Nat} {a b : Allow} (hT : T ≤ T') (h : NoGain T a b) : NoGain T' a b :=
  ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (Nat.le_trans hT ht)⟩

/-! ## Memberships -/

theorem memberDecr_refl (x : Nat) : MemberDecr x x := .inl rfl

theorem memberDecr_trans {x y z : Nat} (h1 : MemberDecr x y) (h2 : MemberDecr y z) : MemberDecr x z := by
  unfold MemberDecr at *
  rcases h1 with rfl | rfl | ⟨a1, b1⟩
  · exact h2
  · rcases h2 with rfl | rfl | ⟨a2, b2⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
    · omega
  · rcases h2 with rfl | rfl | ⟨a2, b2⟩
    · exact .inr (.inr ⟨a1, b1⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨a2.trans a1, Nat.lt_trans b2 b1⟩)

theorem settleMembership_decr (x : Nat) : MemberDecr x (settleMembership x) := by
  unfold settleMembership MemberDecr
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · right; right; omega

/-! ## One step -/

/-- What `_settle` writes. -/
theorem settle_spec' {env : Env} {w w4 : World} {m r : Nat} {cons : List Consumption}
    (h : settle env w m r cons = some w4) :
    (∀ k, w4.s.allowances k = w.s.allowances k ∨ Spent env.now (w.s.allowances k) (w4.s.allowances k)) ∧
    w4.s.members = upd2 w.s.members r m (settleMembership (w.s.members r m)) ∧
    cfgOf w4.s = cfgOf w.s ∧ w4.code = w.code ∧ w4.initialized = w.initialized ∧
    w4.consumed = w.consumed := by
  unfold settle at h
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 h
  have hs := ((settle_spec (accrue_idem env.now) cons w.s.allowances).1 st hst).2
  have hk : ∀ k, st k = w.s.allowances k ∨ Spent env.now (w.s.allowances k) (st k) := by
    intro k
    rw [hs k]
    unfold settled
    split
    · exact .inr ⟨rfl, rfl, rfl, Nat.sub_le _ _, rfl⟩
    · exact .inl rfl
  refine ⟨hk, rfl, ?_, rfl, rfl, rfl⟩
  simp only [cfgOf, Cfg.mk.injEq, true_and, and_true]
  funext k
  rcases hk k with h | ⟨h1, h2, h3, -, -⟩
  · rw [h]
  · rw [h1, h2, h3]

/-- **A step that is not the owner's** (the list of `specs/core.md`,
    "What anyone else can change"): it changes no configuration, no code,
    not `initialized`; a membership only for its actor, only to fewer uses
    (`settleMembership`) or zero; `consumed` only for its actor, only to
    `true`; an allowance only by settling it at `now`. -/
theorem nonOwner_one {X : Ext} {env : Env} {l : Label} {w w' : World} (h : One X env l w w')
    (hl : l.byOwner = false) :
    cfgOf w'.s = cfgOf w.s ∧ w'.code = w.code ∧ w'.initialized = w.initialized ∧
    (∀ r m, w'.s.members r m = w.s.members r m ∨
      (l.actor = some m ∧ (w'.s.members r m = 0 ∨ w'.s.members r m = settleMembership (w.s.members r m)))) ∧
    (∀ m d, w'.consumed m d = w.consumed m d ∨ (l.actor = some m ∧ w'.consumed m d = true)) ∧
    (∀ k, w'.s.allowances k = w.s.allowances k ∨ Spent env.now (w.s.allowances k) (w'.s.allowances k)) := by
  cases l with
  | owner c => simp [Label.byOwner] at hl
  | setUp => simp [Label.byOwner] at hl
  | renounce m0 r0 =>
    subst h
    refine ⟨rfl, rfl, rfl, fun r m => ?_, fun _ _ => .inl rfl, fun _ => .inl rfl⟩
    simp only [upd2]
    split
    · rename_i he; exact .inr ⟨by simp [Label.actor, he.2], .inl rfl⟩
    · exact .inl rfl
  | invalidate m0 d0 =>
    subst h
    refine ⟨rfl, rfl, rfl, fun _ _ => .inl rfl, fun m d => ?_, fun _ => .inl rfl⟩
    simp only [mark]
    split
    · rename_i he; exact .inr ⟨by simp [Label.actor, he.1], rfl⟩
    · exact .inl rfl
  | begin m0 r0 =>
    obtain ⟨-, -, cs, hcs, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, fun _ _ => .inl rfl, fun m d => ?_, fun _ => .inl rfl⟩
    rcases hcs with rfl | ⟨d0, rfl⟩
    · exact .inl rfl
    · simp only [mark]
      split
      · rename_i he; exact .inr ⟨by simp [Label.actor, he.1], rfl⟩
      · exact .inl rfl
  | finish m0 r0 =>
    rcases h with rfl | ⟨cons, w4, hs, rfl⟩
    · exact ⟨rfl, rfl, rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ => .inl rfl⟩
    · obtain ⟨ha, hm, hc, hcode, hi, hcs⟩ := settle_spec' hs
      refine ⟨hc, hcode, hi, fun r m => ?_, fun m d => by simp [hcs], ha⟩
      simp only [hm, upd2]
      split
      · rename_i he; obtain ⟨rfl, rfl⟩ := he
        exact .inr ⟨rfl, .inr rfl⟩
      · exact .inl rfl

/-! ## Any chain of steps -/

/-- **Steps that are not the owner's, over any chain.** No configuration
    or code changes; every membership only loses uses or is cleared, and
    only if some step's actor is its module; `consumed` entries are only
    set, and only for some step's actor; every allowance pays out at most
    what it did, at every time from `now` on. -/
theorem nonOwner_steps {X : Ext} {env : Env} :
    ∀ {ls : List Label} {w w' : World}, Steps X env ls w w' → (∀ l ∈ ls, l.byOwner = false) →
      cfgOf w'.s = cfgOf w.s ∧ w'.code = w.code ∧ w'.initialized = w.initialized ∧
      (∀ r m, MemberDecr (w.s.members r m) (w'.s.members r m) ∧
        (w'.s.members r m ≠ w.s.members r m → ∃ l ∈ ls, l.actor = some m)) ∧
      (∀ m d, (w.consumed m d = true → w'.consumed m d = true) ∧
        (w'.consumed m d ≠ w.consumed m d → ∃ l ∈ ls, l.actor = some m)) ∧
      (∀ k, NoGain env.now (w.s.allowances k) (w'.s.allowances k))
  | [], _, _, .nil _, _ =>
    ⟨rfl, rfl, rfl, fun _ _ => ⟨memberDecr_refl _, fun h => absurd rfl h⟩,
      fun _ _ => ⟨id, fun h => absurd rfl h⟩, fun _ => noGain_refl _ _⟩
  | l :: ls, w, w', .cons (w1 := w1) h1 hs, hl => by
    obtain ⟨c1, d1, i1, m1, k1, a1⟩ := nonOwner_one h1 (hl l (by simp))
    obtain ⟨c2, d2, i2, m2, k2, a2⟩ := nonOwner_steps hs (fun l' h' => hl l' (by simp [h']))
    refine ⟨c2.trans c1, d2.trans d1, i2.trans i1, fun r m => ⟨?_, ?_⟩, fun m d => ⟨?_, ?_⟩, fun k => ?_⟩
    · refine memberDecr_trans ?_ (m2 r m).1
      rcases m1 r m with e | ⟨-, e | e⟩
      · rw [e]; exact memberDecr_refl _
      · rw [e]; exact .inr (.inl rfl)
      · rw [e]; exact settleMembership_decr _
    · intro hne
      by_cases e : w1.s.members r m = w.s.members r m
      · rw [← e] at hne
        obtain ⟨l', hl', ha⟩ := (m2 r m).2 hne
        exact ⟨l', by simp [hl'], ha⟩
      · rcases m1 r m with e' | ⟨ha, -⟩
        · exact absurd e' e
        · exact ⟨l, by simp, ha⟩
    · intro h0
      apply (k2 m d).1
      rcases k1 m d with e | ⟨-, e⟩
      · rw [e]; exact h0
      · exact e
    · intro hne
      by_cases e : w1.consumed m d = w.consumed m d
      · rw [← e] at hne
        obtain ⟨l', hl', ha⟩ := (k2 m d).2 hne
        exact ⟨l', by simp [hl'], ha⟩
      · rcases k1 m d with e' | ⟨ha, -⟩
        · exact absurd e' e
        · exact ⟨l, by simp, ha⟩
    · refine noGain_trans ?_ (a2 k)
      rcases a1 k with e | e
      · rw [e]; exact noGain_refl _ _
      · exact spent_noGain e

/-- **Only the owner changes configuration** (and adds code, grants or
    extends memberships, refills allowances): if a chain changes any of
    them, one of its steps is the owner's. -/
theorem owner_needed {X : Ext} {env : Env} {ls : List Label} {w w' : World} (h : Steps X env ls w w')
    (hc : cfgOf w'.s ≠ cfgOf w.s ∨ w'.code ≠ w.code ∨
      (∃ r m, ¬ MemberDecr (w.s.members r m) (w'.s.members r m)) ∨
      (∃ k, ¬ NoGain env.now (w.s.allowances k) (w'.s.allowances k))) :
    ∃ l ∈ ls, l.byOwner = true := by
  refine Classical.byContradiction fun hn => ?_
  have hall : ∀ l ∈ ls, l.byOwner = false := fun l hl => by
    cases e : l.byOwner
    · rfl
    · exact absurd ⟨l, hl, e⟩ hn
  obtain ⟨c1, d1, -, m1, -, a1⟩ := nonOwner_steps h hall
  rcases hc with hc | hc | ⟨r, m, hm⟩ | ⟨k, hk⟩
  · exact hc c1
  · exact hc d1
  · exact hm (m1 r m).1
  · exact hk (a1 k)

/-! ## Facts about every step, the owner's included -/

theorem setter_code {X : Ext} {env : Env} {s s' : Store} {code code' : Nat → Bytes} {c : Call}
    (h : setter X env s code c = some (s', code')) : ∀ a, code a ≠ [] → code' a = code a := by
  intro a ha
  have hw : ∀ {buf : Bytes} {opt : Nat} {code'' : Nat → Bytes} {sc : Nat},
      storeScope X.K code buf opt = some (code'', sc) → code'' a = code a := by
    intro buf opt code'' sc hs
    obtain ⟨⟨c2, p⟩, hw, he⟩ := Option.map_eq_some_iff.1 hs
    simp only [Prod.mk.injEq] at he
    rw [← he.1]
    exact extWrite_grows hw a ha
  cases c <;> simp only [setter] at h
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]; done)
    | (obtain ⟨⟨c2, sc⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
       simp only [Prod.mk.injEq] at he; rw [← he.2]; exact hw hs)
    | (obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 h; simp only [Prod.mk.injEq] at he; rw [← he.2]; done)
    | (split at h
       · simp at h
       · first
         | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]; done)
         | (obtain ⟨⟨c2, sc⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; rw [← he.2]; exact hw hs))
    | (split at h <;> (try split at h) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        rw [h.2])

/-- **Code that is there stays**, through every step. -/
theorem one_code {X : Ext} {env : Env} {l : Label} {w w' : World} (h : One X env l w w') :
    ∀ a, w.code a ≠ [] → w'.code a = w.code a := by
  intro a ha
  cases l with
  | owner c =>
    obtain ⟨-, -, h⟩ := h
    unfold ownerStep at h
    split at h; · simp at h
    obtain ⟨⟨s', code'⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact setter_code hs a ha
  | setUp =>
    obtain ⟨-, o, a', t, e, h⟩ := h
    unfold setUpStep at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    simp only [Option.some.injEq] at h; rw [← h]
  | renounce => subst h; rfl
  | invalidate => subst h; rfl
  | begin => obtain ⟨-, -, cs, -, rfl⟩ := h; rfl
  | finish =>
    rcases h with rfl | ⟨cons, w4, hs, rfl⟩
    · rfl
    · exact congrFun (settle_spec' hs).2.2.2.1 a

theorem code_stable {X : Ext} {env : Env} :
    ∀ {ls : List Label} {w w' : World}, Steps X env ls w w' → ∀ a, w.code a ≠ [] → w'.code a = w.code a
  | [], _, _, .nil _, _, _ => rfl
  | _ :: _, _, _, .cons h1 hs, a, ha => by
    have e := one_code h1 a ha
    rw [code_stable hs a (by rw [e]; exact ha), e]

/-- **`consumed` is never cleared**, by anyone, the owner included. -/
theorem one_consumed {X : Ext} {env : Env} {l : Label} {w w' : World} (h : One X env l w w') :
    ∀ m d, w.consumed m d = true → w'.consumed m d = true := by
  intro m d hc
  cases l with
  | owner c =>
    obtain ⟨-, -, h⟩ := h
    unfold ownerStep at h
    split at h; · simp at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hc
  | setUp =>
    obtain ⟨-, o, a', t, e, h⟩ := h
    unfold setUpStep at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    simp only [Option.some.injEq] at h; rw [← h]; exact hc
  | renounce => subst h; exact hc
  | invalidate => subst h; exact mark_mono hc
  | begin =>
    obtain ⟨-, -, cs, hcs, rfl⟩ := h
    rcases hcs with rfl | ⟨d0, rfl⟩
    · exact hc
    · exact mark_mono hc
  | finish =>
    rcases h with rfl | ⟨cons, w4, hs, rfl⟩
    · exact hc
    · rw [(settle_spec' hs).2.2.2.2.2]; exact hc

theorem consumed_mono {X : Ext} {env : Env} :
    ∀ {ls : List Label} {w w' : World}, Steps X env ls w w' →
      ∀ m d, w.consumed m d = true → w'.consumed m d = true
  | [], _, _, .nil _, _, _, h => h
  | _ :: _, _, _, .cons h1 hs, m, d, h => consumed_mono hs m d (one_consumed h1 m d h)

end Access
