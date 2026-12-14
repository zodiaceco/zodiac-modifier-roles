import Semantics.Eval
import EndToEnd.Pins

/-!
# Comparing permissions: `narrows`

`narrows p q` (decidable, sound, not complete): every table and return data
at which `p` holds, `q` holds too — "`p` allows nothing `q` doesn't". For
every location table, so in particular on every value (`denote`), and
whatever the oracles (`Env`, the `allowance` reading `A`) answer.

Rules, tried in order:

* `q = and qs`: `p` narrows every `q'`;
* `p = or ps`: every `p'` narrows `q`; `p = and ps`: some `p'` narrows `q`;
* `q = or qs`: `p` narrows some `q'`;
* `all` / `any` / `slice` / `call` with the same operands: the children
  narrow; `ff` narrows anything;
* leaves: the same leaf; or the same subject (an operand read the same way)
  compared against literals: word comparisons by interval inclusion (signed
  for `Int`), a `Raw` equality with a literal against the same literal.
  (No `Raw` equality ⇒ `Bitmask` rule: a `Raw` equality only fixes the
  bytes up to a keccak256 collision, and every rule holds for every `Env`.)

`narrows_sound` is proven for every table; `narrows_evaluate` puts it on
the contract. The pin lint is an instance: `pins x r` makes `compile r`
narrow to the disjunction of `Raw` equalities of `x` with its pinned
literals (`pins_narrows`).
-/

namespace Semantics
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

/-! ## Constraints on one word -/

/-- The word as compared: signed (`Int`) or not. -/
def key (signed : Bool) (w : Nat) : Int := if signed then toInt w else (w : Int)

/-- A constraint on a word against a literal word. -/
inductive Con where
  | eq (l : Nat) | gt (l : Nat) | lt (l : Nat)
  deriving DecidableEq, Repr

def Con.holds (sg : Bool) : Con → Nat → Prop
  | .eq l, w => w = l
  | .gt l, w => key sg l < key sg w
  | .lt l, w => key sg w < key sg l

def conImp (sg : Bool) : Con → Con → Bool
  | .eq a, .eq b => a == b
  | .eq a, .gt b => decide (key sg b < key sg a)
  | .eq a, .lt b => decide (key sg a < key sg b)
  | .gt a, .gt b => decide (key sg b ≤ key sg a)
  | .lt a, .lt b => decide (key sg a ≤ key sg b)
  | _, _ => false

theorem conImp_sound {sg : Bool} {c1 c2 : Con} {w : Nat} (h : conImp sg c1 c2 = true)
    (hw : c1.holds sg w) : c2.holds sg w := by
  cases c1 <;> cases c2 <;> simp [conImp, Con.holds] at h hw ⊢ <;> subst_vars <;> omega

theorem holds_key (op : Op) (sg : Bool) (a b : Nat) :
    Holds op sg a b ↔
      match op with
      | .equal => a = b
      | .greaterThan => key sg b < key sg a
      | _ => key sg a < key sg b := by
  cases op <;> cases sg <;> simp [Holds, key]

/-- Two operands that read the same: equal, or `Calldata` of one shape with
    one interpretation. -/
def sameRead (x y : Operand) : Bool :=
  x == y || (x.src == .calldata && y.src == .calldata && x.index == y.index && x.i == y.i)

theorem sameRead_eq {x y : Operand} (h : sameRead x y = true) (E : Env) (R : Reads) :
    asBytes E R x = asBytes E R y ∧ x.i = y.i := by
  unfold sameRead at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨by simp [asBytes, h1, h2, h3], h4⟩

/-- A word comparison of a subject with a literal: subject, signedness,
    constraint. -/
def leafCon : Pred → Option (Operand × Bool × Con)
  | .cmp op [x, l] =>
    if l.src = .literal then
      match wordOf l.i l.lit with
      | none => none
      | some L =>
        match op with
        | .equal => some (x, x.i = .int, .eq L)
        | .greaterThan => some (x, x.i = .int, .gt L)
        | .lessThan => some (x, x.i = .int, .lt L)
        | _ => none
    else if x.src = .literal then
      match wordOf x.i x.lit with
      | none => none
      | some L =>
        match op with
        | .equal => some (l, x.i = .int, .eq L)
        | .greaterThan => some (l, x.i = .int, .lt L)
        | .lessThan => some (l, x.i = .int, .gt L)
        | _ => none
    else none
  | _ => none

/-- A `Raw` equality of a subject with a literal. -/
def rawLit : Pred → Option (Operand × Bytes)
  | .eqRaw [x, l] =>
    if l.src = .literal then some (x, l.lit)
    else if x.src = .literal then some (l, x.lit) else none
  | _ => none

/-- The same leaf, operands and all. -/
def leafEq : Pred → Pred → Bool
  | .eqRaw a, .eqRaw b => a == b
  | .cmp o a, .cmp o' b => o == o' && a == b
  | .mask a, .mask b => a == b
  | .ratio a, .ratio b => a == b
  | .allowance a, .allowance b => a == b
  | _, _ => false

def leafNarrows (p q : Pred) : Bool :=
  leafEq p q ||
  (match leafCon p, leafCon q with
   | some (x, s, c1), some (y, s', c2) => sameRead x y && s == s' && conImp s c1 c2
   | _, _ => false) ||
  (match rawLit p, rawLit q with
   | some (x, a), some (y, b) => sameRead x y && a == b
   | _, _ => false)

/-- **The check.** -/
def narrows (p q : Pred) : Bool :=
  (match q with
   | .and qs => qs.attach.all fun ⟨q', _⟩ => narrows p q'
   | _ => false) ||
  (match p with
   | .or ps => ps.attach.all fun ⟨p', _⟩ => narrows p' q
   | .and ps => ps.attach.any fun ⟨p', _⟩ => narrows p' q
   | _ => false) ||
  (match q with
   | .or qs => qs.attach.any fun ⟨q', _⟩ => narrows p q'
   | _ => false) ||
  (match p, q with
   | .all o1 p1, .all o2 q1 => o1 == o2 && narrows p1 q1
   | .any o1 p1, .any o2 q1 => o1 == o2 && narrows p1 q1
   | .slice o1 p1, .slice o2 q1 => o1 == o2 && narrows p1 q1
   | .call o1 p1, .call o2 q1 => o1 == o2 && narrows p1 q1
   | .ff, _ => true
   | _, _ => leafNarrows p q)
termination_by sizeOf p + sizeOf q
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
    | omega

/-! ## Soundness -/

section
variable {σ : Type} (E : Env) (A : List Arg → Prop) (M : Mem σ)

theorem leafCon_sem {p : Pred} {x : Operand} {sg : Bool} {c : Con} (h : leafCon p = some (x, sg, c))
    (ret : List Nat) (S : σ) :
    sem E A M ret S p ↔
      ∃ w, (asBytes E (M.reads S ret) x).bind (wordOf x.i) = some w ∧ c.holds sg w := by
  unfold leafCon at h
  split at h
  · rename_i op a b
    simp only [sem, argsAt, args, nth, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, Arg.word, List.headD]
    split at h
    · rename_i hb
      split at h
      · simp at h
      · rename_i L hL
        have hbr : asBytes E (M.reads S ret) b = some b.lit := by simp [asBytes, hb]
        rw [hbr]; simp only [Option.bind_some, hL, Option.some.injEq, exists_eq_left']
        cases op <;> simp at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
          by_cases hi : a.i = .int <;> simp [holds_key, Con.holds, key, hi]
    · split at h
      · rename_i hb ha
        split at h
        · simp at h
        · rename_i L hL
          have har : asBytes E (M.reads S ret) a = some a.lit := by simp [asBytes, ha]
          rw [har]; simp only [Option.bind_some, hL, Option.some.injEq, exists_eq_left']
          cases op <;> simp at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
            by_cases hi : a.i = .int <;> simp [holds_key, Con.holds, key, eq_comm, hi]
      · simp at h
  · simp at h

theorem rawLit_sem {p : Pred} {x : Operand} {a : Bytes} (h : rawLit p = some (x, a))
    (ret : List Nat) (S : σ) :
    sem E A M ret S p ↔ ∃ b, asBytes E (M.reads S ret) x = some b ∧ E.keccak b = E.keccak a := by
  unfold rawLit at h
  split at h
  · rename_i y l
    simp only [sem, argsAt, args, nth, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    split at h
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : asBytes E (M.reads S ret) l = some l.lit := by simp [asBytes, hl]
      rw [this]; simp
    · split at h
      · rename_i hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : asBytes E (M.reads S ret) y = some y.lit := by simp [asBytes, hy]
        rw [this]; simp [eq_comm]
      · simp at h
  · simp at h

theorem leafEq_eq : ∀ {p q : Pred}, leafEq p q = true → p = q := by
  intro p q h
  cases p <;> cases q <;> simp [leafEq] at h ⊢ <;> (try exact h) <;> exact ⟨h.1, h.2⟩

theorem leafNarrows_sound {p q : Pred} (h : leafNarrows p q = true) (ret : List Nat) (S : σ)
    (hp : sem E A M ret S p) : sem E A M ret S q := by
  unfold leafNarrows at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rw [← leafEq_eq h]; exact hp
  · split at h
    · rename_i x s c1 y s' c2 hp' hq'
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hxy, rfl⟩, hc⟩ := h
      obtain ⟨w, hw, hh⟩ := (leafCon_sem E A M hp' ret S).mp hp
      obtain ⟨hr, hi⟩ := sameRead_eq hxy E (M.reads S ret)
      exact (leafCon_sem E A M hq' ret S).mpr ⟨w, by rw [← hr, ← hi]; exact hw, conImp_sound hc hh⟩
    · simp at h
  · split at h
    · rename_i x a y b hp' hq'
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hxy, rfl⟩ := h
      have := (rawLit_sem E A M hp' ret S).mp hp
      exact (rawLit_sem E A M hq' ret S).mpr ((sameRead_eq hxy E _).1 ▸ this)

    · simp at h

/-- **`narrows` is sound**: on every table, for every return data, every
    environment and every reading of `allowance` atoms. -/
theorem narrows_sound_n : ∀ (n : Nat) (p q : Pred), sizeOf p + sizeOf q < n → narrows p q = true →
    ∀ (ret : List Nat) (S : σ), sem E A M ret S p → sem E A M ret S q
  | 0, _, _, hz, _, _, _, _ => absurd hz (Nat.not_lt_zero _)
  | n + 1, p, q, hz, h, ret, S, hp => by
    rw [narrows.eq_def] at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · split at h
      · rename_i qs
        simp only [List.all_eq_true] at h
        simp only [sem, semAll_iff]
        intro q' hq'
        exact narrows_sound_n n p q' (by have := List.sizeOf_lt_of_mem hq'; simp at hz; omega) (h ⟨q', hq'⟩ (List.mem_attach _ _)) ret S hp
      · simp at h
    · split at h
      · rename_i ps
        simp only [List.all_eq_true] at h
        simp only [sem, semAny_iff] at hp
        obtain ⟨p', hp', hs⟩ := hp
        exact narrows_sound_n n p' q (by have := List.sizeOf_lt_of_mem hp'; simp at hz; omega) (h ⟨p', hp'⟩ (List.mem_attach _ _)) ret S hs
      · rename_i ps
        simp only [List.any_eq_true] at h
        obtain ⟨⟨p', hp'⟩, -, hn⟩ := h
        simp only [sem, semAll_iff] at hp
        exact narrows_sound_n n p' q (by have := List.sizeOf_lt_of_mem hp'; simp at hz; omega) hn ret S (hp p' hp')
      · simp at h
    · split at h
      · rename_i qs
        simp only [List.any_eq_true] at h
        obtain ⟨⟨q', hq'⟩, -, hn⟩ := h
        simp only [sem, semAny_iff]
        exact ⟨q', hq', narrows_sound_n n p q' (by have := List.sizeOf_lt_of_mem hq'; simp at hz; omega) hn ret S hp⟩
      · simp at h
    · split at h
      · rename_i o1 p1 o2 q1
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hn⟩ := h
        simp only [sem] at hp ⊢
        obtain ⟨m, hl, hall⟩ := hp
        exact ⟨m, hl, fun i hi => narrows_sound_n n p1 q1 (by simp at hz; omega) hn ret _ (hall i hi)⟩
      · rename_i o1 p1 o2 q1
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hn⟩ := h
        simp only [sem] at hp ⊢
        obtain ⟨m, hl, i, hi, hs⟩ := hp
        exact ⟨m, hl, i, hi, narrows_sound_n n p1 q1 (by simp at hz; omega) hn ret _ hs⟩
      · rename_i o1 p1 o2 q1
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hn⟩ := h
        simp only [sem] at hp ⊢
        obtain ⟨len, st, en, hl, hb, hs⟩ := hp
        exact ⟨len, st, en, hl, hb, narrows_sound_n n p1 q1 (by simp at hz; omega) hn ret _ hs⟩
      · rename_i o1 p1 o2 q1
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hn⟩ := h
        simp only [sem] at hp ⊢
        obtain ⟨ws, hw, hs⟩ := hp
        exact ⟨ws, hw, narrows_sound_n n p1 q1 (by simp at hz; omega) hn ws S hs⟩
      · simp [sem] at hp
      · exact leafNarrows_sound E A M h ret S hp

theorem narrows_sound {p q : Pred} (h : narrows p q = true) (ret : List Nat) (S : σ)
    (hp : sem E A M ret S p) : sem E A M ret S q :=
  narrows_sound_n E A M _ p q (Nat.lt_succ_self _) h ret S hp

end

/-! ## Rules as lemmas -/

theorem narrows_orR {p : Pred} {qs : List Pred} (h : ∃ q ∈ qs, narrows p q = true) :
    narrows p (.or qs) = true := by
  rw [narrows.eq_def]
  simp only [Bool.or_eq_true]
  refine .inl (.inr ?_)
  simp only [List.any_eq_true]
  obtain ⟨q, hq, h⟩ := h
  exact ⟨⟨q, hq⟩, List.mem_attach _ _, h⟩

theorem narrows_orL {ps : List Pred} {q : Pred} (h : ∀ p ∈ ps, narrows p q = true) :
    narrows (.or ps) q = true := by
  rw [narrows.eq_def]
  simp only [Bool.or_eq_true]
  refine .inl (.inl (.inr ?_))
  simp only [List.all_eq_true]
  exact fun ⟨p, hp⟩ _ => h p hp

theorem narrows_andL {ps : List Pred} {q : Pred} (h : ∃ p ∈ ps, narrows p q = true) :
    narrows (.and ps) q = true := by
  rw [narrows.eq_def]
  simp only [Bool.or_eq_true]
  refine .inl (.inl (.inr ?_))
  simp only [List.any_eq_true]
  obtain ⟨p, hp, h⟩ := h
  exact ⟨⟨p, hp⟩, List.mem_attach _ _, h⟩

theorem narrows_eqRaw {o1 o2 : List Operand} (h : leafNarrows (.eqRaw o1) (.eqRaw o2) = true) :
    narrows (.eqRaw o1) (.eqRaw o2) = true := by
  rw [narrows.eq_def]
  simp only [Bool.or_eq_true]
  exact .inr h

/-! ## The pin lint is an instance -/

def cdRaw (x : Nat) : Operand := ⟨.calldata, .raw, x, []⟩
def litOp (l : Bytes) : Operand := ⟨.literal, .raw, 0, l⟩

/-- "Shape `x` reads one of the literals `L`." -/
def pinPred (x : Nat) (L : List Bytes) : Pred := .or (L.map fun l => .eqRaw [cdRaw x, litOp l])

/-- **The pin lint is an instance of `narrows`**: a rule that pins `x`
    narrows to "`x` reads a pinned literal" (or any superset of them). -/
theorem pins_narrows (x : Nat) : ∀ (r : Rule) (L : List Bytes), EndToEnd.pins x r = true →
    (∀ l ∈ EndToEnd.pinned x r, l ∈ L) → narrows (compile r) (pinPred x L) = true
  | .mk op ops kids, L, hp, hL => by
    rw [EndToEnd.pins_mk] at hp
    rcases hp with hl | ⟨rfl, hall⟩ | ⟨rfl, k, hk, hpk⟩
    · obtain ⟨lit, hlit⟩ := Option.isSome_iff_exists.mp hl
      have hmem : lit ∈ L := hL lit (by rw [EndToEnd.pinned, hlit]; simp)
      obtain ⟨a, b, kids', hr, hab⟩ := EndToEnd.pinLit_some hlit
      simp only [Rule.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      apply narrows_orR
      refine ⟨_, List.mem_map_of_mem hmem, ?_⟩
      rcases hab with ⟨h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, h3, h4, h5, rfl⟩
      · simp only [compile, List.headD, h2, ite_true]
        apply narrows_eqRaw
        simp [leafNarrows, rawLit, sameRead, cdRaw, litOp, h1, h2, h3, h4]
      · simp only [compile, List.headD, h5, ite_true]
        apply narrows_eqRaw
        have : b.src ≠ .literal := by rw [h1]; simp
        simp [leafNarrows, rawLit, sameRead, cdRaw, litOp, h1, h2, h3, h4, this]
    · simp only [compile]
      apply narrows_orL
      intro p hp
      rw [compileL_eq] at hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact pins_narrows x k L (hall k hk) (fun l hl => hL l (EndToEnd.mem_pinned_kid hk hl))
    · simp only [compile]
      apply narrows_andL
      refine ⟨compile k, by rw [compileL_eq]; exact List.mem_map_of_mem hk, ?_⟩
      exact pins_narrows x k L hpk (fun l hl => hL l (EndToEnd.mem_pinned_kid hk hl))
termination_by r => sizeOf r
decreasing_by all_goals (have := List.sizeOf_lt_of_mem hk; simp_wf; omega)

section
variable {σ : Type} (E : Env) (A : List Arg → Prop) (M : Mem σ)

/-- Read through `narrows_sound`: where a pinning rule holds, shape `x`
    reads bytes with the keccak256 of a pinned literal. -/
theorem pins_sem {x : Nat} {r : Rule} (hp : EndToEnd.pins x r = true) {ret : List Nat} {S : σ}
    (hs : sem E A M ret S (compile r)) :
    ∃ bs lit, M.rd S x = some bs ∧ lit ∈ EndToEnd.pinned x r ∧ E.keccak bs = E.keccak lit := by
  have := narrows_sound E A M (pins_narrows x r _ hp (fun _ h => h)) ret S hs
  simp only [pinPred, sem, semAny_iff] at this
  obtain ⟨q, hq, hs⟩ := this
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
  simp only [sem, argsAt, args, nth, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, asBytes, cdRaw, litOp, Mem.reads, Option.some.injEq] at hs
  obtain ⟨y, z, hy, rfl, hk⟩ := hs
  exact ⟨y, l, hy, hl, hk⟩

end

/-! ## On the contract -/

/-- **`narrows` on the contract.** Two conditions over the same shapes,
    both accepted by `Integrity`, the second allowance-free: if
    `narrows (compile r₁) (compile r₂)`, then on every calldata that
    encodes a value the shapes describe, whenever `r₁` passes, `r₂` passes
    too (unless it panics, `evaluate_panic`), from any incoming records.
    No hypothesis on keccak256. -/
theorem narrows_evaluate (E : Env) {ns : Array FNode} {rs₁ rs₂ : Array FRule}
    (hok : shapesOK ns) (h1 : rulesOK ns rs₁) (h2 : rulesOK ns rs₂)
    (haf : AllowFree (buildR rs₂ 0))
    (hn : narrows (compile (buildR rs₁ 0)) (compile (buildR rs₂ 0)) = true)
    {cd : Bytes} (hcd : cd.length < 2 ^ 200) {v : Val} (hd : Desc (build ns 0) v)
    (hc : content v = cd) {cons₁ c₁ cons₂ c₂ : List Entry} {st : Status}
    (hp : evaluate E (build ns) cd (buildR rs₁ 0) cons₁ = some (.ok, c₁))
    (he : evaluate E (build ns) cd (buildR rs₂ 0) cons₂ = some (st, c₂)) : st = .ok := by
  have s1 := (evaluate_sem E (allowOK E) hok h1 hcd hd hc hp).1 rfl
  exact (evaluate_sem E (allowOK E) hok h2 hcd hd hc he).2 haf
    (narrows_sound E (allowOK E) _ hn [] SpecSt.init s1)

/-- **Pins on the value**: a condition `Integrity` accepts whose rule pins
    shape `x`, passing on the calldata of `v`, reads at `x` (the top-level
    component, no window) bytes that are a pinned literal, or keccak256
    collides on those bytes and the pinned literals (as `pinsArg_value`). -/
theorem pins_value (E : Env) {ns : Array FNode} {rs : Array FRule}
    (hok : shapesOK ns) (hrs : rulesOK ns rs) {x : Nat}
    (hpin : EndToEnd.pins x (buildR rs 0) = true)
    {cd : Bytes} (hcd : cd.length < 2 ^ 200) {v : Val} (hd : Desc (build ns 0) v)
    (hc : content v = cd) {cons c' : List Entry}
    (hp : evaluate E (build ns) cd (buildR rs 0) cons = some (.ok, c')) :
    ∃ c lit, compAt (fun _ => 0) x (build ns 0) v = some c ∧ lit ∈ EndToEnd.pinned x (buildR rs 0) ∧
      (view c none = lit ∨
        EndToEnd.CollisionIn E.keccak (view c none :: EndToEnd.pinned x (buildR rs 0))) := by
  have s1 := (evaluate_sem E (allowOK E) hok hrs hcd hd hc hp).1 rfl
  obtain ⟨bs, lit, hrd, hl, hk⟩ := pins_sem E (allowOK E) _ hpin s1
  simp only [spec, SpecSt.init] at hrd
  cases hcx : compAt (fun _ => 0) x (build ns 0) v with
  | none => rw [hcx] at hrd; simp at hrd
  | some c =>
    rw [hcx] at hrd
    simp only [Option.map_some, Option.some.injEq] at hrd
    subst hrd
    exact ⟨c, lit, rfl, hl, EndToEnd.eq_or_coll (by simp) (by simp [hl]) hk⟩

end Semantics
