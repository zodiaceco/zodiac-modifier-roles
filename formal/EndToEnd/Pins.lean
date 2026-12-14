import Evaluate.Faithful
import EndToEnd.RoleTx

/-!
# A pinned argument is pinned (`evaluator-next`)

The check a permission lint makes (`pins x r`, decidable): every way rule
`r` can pass goes, through `Or` (every branch) and `And` (some child), to an
`Equal` with `Raw` between a `Calldata` operand of shape `x` and a
`Literal` (either order). `pinned x r` lists those literals.

`pinsArg_sound`: when `Engine.evaluate` passes such a rule, the slot the
scan recorded for `x` reads bytes whose keccak256 is that of a pinned
literal: so the bytes are a pinned literal, or keccak256 collides on two of
the named inputs (`CollisionIn`, as in `RoleTx.digest_binds`). The shape
`x` must lie outside every Array's element subtree (`OutsideArrays`; an
element's slot changes with the iteration). No other assumption: not on the
calldata (a passing evaluation implies the scan accepted it), not on
`Integrity`, not on the evaluator's other operators.

With `DecoderFaithfulness.faithful_reading`, on calldata that encodes a
value `v`, that slot reads the ABI encoding of `x`'s component of `v` (the
content of a `bytes` value); `Faithful.lean` names it (`compAt`).

The lint names a shape node, the slot is where the
strict scan put that node, and keccak256 is a parameter.
-/

namespace EndToEnd
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

/-- The literal of an `Equal` with `Raw` between `Calldata x` and a
    `Literal`, if `r` is one. -/
def pinLit (x : Nat) : Rule → Option Bytes
  | .mk .equal [a, b] _ =>
    if a.src = .calldata ∧ a.i = .raw ∧ a.index = x ∧ b.src = .literal then some b.lit
    else if b.src = .calldata ∧ b.i = .raw ∧ b.index = x ∧ a.src = .literal ∧ a.i = .raw then
      some a.lit
    else none
  | _ => none

mutual
  /-- **The lint.** Every way `r` passes reaches, through `Or` branches and
      `And` children, an `Equal(Raw)` of `Calldata x` against a `Literal`. -/
  def pins (x : Nat) : Rule → Bool
    | .mk op ops kids =>
      (pinLit x (.mk op ops kids)).isSome || (op == .or && pinsAll x kids) ||
        (op == .and && pinsAny x kids)
  def pinsAll (x : Nat) : List Rule → Bool
    | [] => true
    | k :: ks => pins x k && pinsAll x ks
  def pinsAny (x : Nat) : List Rule → Bool
    | [] => false
    | k :: ks => pins x k || pinsAny x ks
end

mutual
  /-- The literals the lint found. -/
  def pinned (x : Nat) : Rule → List Bytes
    | .mk op ops kids => (pinLit x (.mk op ops kids)).toList ++ pinnedL x kids
  def pinnedL (x : Nat) : List Rule → List Bytes
    | [] => []
    | k :: ks => pinned x k ++ pinnedL x ks
end

theorem pinsAll_iff {x : Nat} : ∀ {ks : List Rule}, pinsAll x ks = true ↔ ∀ k ∈ ks, pins x k = true
  | [] => by simp [pinsAll]
  | k :: ks => by simp [pinsAll, pinsAll_iff]

theorem pinsAny_iff {x : Nat} : ∀ {ks : List Rule}, pinsAny x ks = true ↔ ∃ k ∈ ks, pins x k = true
  | [] => by simp [pinsAny]
  | k :: ks => by simp [pinsAny, pinsAny_iff]

theorem pins_mk {x : Nat} {op : Op} {ops : List Operand} {kids : List Rule} :
    pins x (.mk op ops kids) = true ↔
      (pinLit x (.mk op ops kids)).isSome ∨ (op = .or ∧ ∀ k ∈ kids, pins x k) ∨
        (op = .and ∧ ∃ k ∈ kids, pins x k) := by
  rw [pins]; simp [pinsAll_iff, pinsAny_iff, or_assoc]

theorem mem_pinnedL {x : Nat} {l : Bytes} : ∀ {ks : List Rule} {k : Rule}, k ∈ ks →
    l ∈ pinned x k → l ∈ pinnedL x ks
  | k' :: ks, k, hk, hl => by
    rw [pinnedL]
    rcases List.mem_cons.mp hk with rfl | hk
    · exact List.mem_append_left _ hl
    · exact List.mem_append_right _ (mem_pinnedL hk hl)

theorem mem_pinned_kid {x : Nat} {op : Op} {ops : List Operand} {kids : List Rule} {k : Rule}
    {l : Bytes} (hk : k ∈ kids) (hl : l ∈ pinned x k) : l ∈ pinned x (.mk op ops kids) := by
  rw [pinned]; exact List.mem_append_right _ (mem_pinnedL hk hl)

theorem mem_pinnedL_iff {x : Nat} {l : Bytes} : ∀ {ks : List Rule}, l ∈ pinnedL x ks →
    ∃ k ∈ ks, l ∈ pinned x k
  | [], h => by simp [pinnedL] at h
  | k :: ks, h => by
    rw [pinnedL] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨k, by simp, h⟩
    · obtain ⟨k', hk', hl⟩ := mem_pinnedL_iff h; exact ⟨k', by simp [hk'], hl⟩

theorem pinLit_some {x : Nat} {r : Rule} {lit : Bytes} (h : pinLit x r = some lit) :
    ∃ a b kids, r = .mk .equal [a, b] kids ∧
      ((a.src = .calldata ∧ a.i = .raw ∧ a.index = x ∧ b.src = .literal ∧ lit = b.lit) ∨
       (b.src = .calldata ∧ b.i = .raw ∧ b.index = x ∧ a.src = .literal ∧ a.i = .raw ∧
         lit = a.lit)) := by
  rcases r with ⟨op, ops, kids⟩
  cases op <;> try simp [pinLit] at h
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, ops⟩⟩⟩ <;> try simp [pinLit] at h
  refine ⟨a, b, kids, rfl, ?_⟩
  split at h
  · simp only [Option.some.injEq] at h; rename_i hh; exact .inl ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, h.symm⟩
  · split at h
    · simp only [Option.some.injEq] at h; rename_i hh
      exact .inr ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2, h.symm⟩
    · simp at h

/-- A pinned shape is captured: the pinning `Equal` reads it. -/
theorem pinned_captured {x : Nat} {l : Bytes} : ∀ (r : Rule), l ∈ pinned x r → x ∈ captures r
  | .mk op ops kids, h => by
    rw [pinned] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a, b, kids', hr, hab⟩ := pinLit_some (by simpa using h)
      simp only [Rule.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      rcases hab with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩
      · rw [← h3]; exact captures_op (by simp) (.inl h1)
      · rw [← h3]; exact captures_op (by simp) (.inl h1)
    · obtain ⟨k, hk, hl⟩ := mem_pinnedL_iff h
      exact captures_kid hk (pinned_captured k hl)
termination_by r => sizeOf r
decreasing_by have := List.sizeOf_lt_of_mem hk; simp_wf; omega

/-- Shape `x` is outside every Array's element subtree. -/
def OutsideArrays (shp : Nat → Sh) (x : Nat) : Prop := ∀ j e, elemOf shp j = some e → x ∉ e.ids

/-! ## An `Or` that passes has a branch that passes; an `And` every child -/

section
variable {σ : Type} (E : Env) (M : Mem σ)

/-- A passing `Or` has a branch that passed from the incoming records, on a
    table every invariant of evaluation keeps. -/
theorem logical_or_ok (ret : List Nat) (c0 : List Entry) (Inv : σ → Prop)
    (hInv : ∀ k s c st s' c', eval E M ret k s c = some (st, s', c') → Inv s → Inv s') :
    ∀ (ks : List Rule) (s : σ) (c : List Entry) {s' : σ} {c' : List Entry}, Inv s →
      logical E M ret false c0 ks s c = some (.ok, s', c') →
      ∃ k ∈ ks, ∃ s1, Inv s1 ∧ eval E M ret k s1 c0 = some (.ok, s', c')
  | [], _, _, _, _, _, h => by unfold logical at h; simp at h
  | k :: ks, s, c, s', c', hs, h => by
    unfold logical at h
    split at h
    · simp at h
    · rename_i r s2 c2 he
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨k, by simp, s, hs, by simpa using he⟩
      · obtain ⟨k', hk', s1, hs1, h1⟩ :=
          logical_or_ok ret c0 Inv hInv ks s2 c2 (hInv _ _ _ _ _ _ he hs) h
        exact ⟨k', by simp [hk'], s1, hs1, h1⟩

/-- Every child of a passing `And` passed, on a table every invariant of
    evaluation keeps. -/
theorem logical_and_ok (ret : List Nat) (c0 : List Entry) (Inv : σ → Prop)
    (hInv : ∀ k s c st s' c', eval E M ret k s c = some (st, s', c') → Inv s → Inv s') :
    ∀ (ks : List Rule) (s : σ) (c : List Entry) {s' : σ} {c' : List Entry}, Inv s →
      logical E M ret true c0 ks s c = some (.ok, s', c') →
      ∀ k ∈ ks, ∃ s1 c1 s2 c2, Inv s1 ∧ eval E M ret k s1 c1 = some (.ok, s2, c2)
  | [], _, _, _, _, _, _, k, hk => by simp at hk
  | k :: ks, s, c, s', c', hs, h, k', hk' => by
    unfold logical at h
    split at h
    · simp at h
    · rename_i r s2 c2 he
      split at h
      · rename_i hne; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [h.1] at hne; simp at hne
      · rename_i hne
        have hr : r = .ok := by simpa using hne
        subst hr
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact ⟨s, c, s2, c2, hs, by simpa using he⟩
        · exact logical_and_ok ret c0 Inv hInv ks s2 c2 (hInv _ _ _ _ _ _ he hs) h k' hk'

end

/-! ## Soundness -/

section
variable (E : Env) (cap : Nat → Bool) (cd : Bytes) (shp : Nat → Sh) (x : Nat)

/-- A passing evaluation of a pinning rule, from a table whose slot `x`
    reads `bs`, compared a pinned literal with `bs` (through keccak256). -/
theorem pins_sound (hx : OutsideArrays shp x) (ret : List Nat) :
    ∀ (r : Rule) (L : Loc) (c : List Entry) {L' : Loc} {c' : List Entry},
      pins x r = true → eval E (engine cap cd shp) ret r L c = some (.ok, L', c') →
      ∃ bs lit, readSlot cd (L x) = some bs ∧ lit ∈ pinned x r ∧ E.keccak bs = E.keccak lit
  | .mk op ops kids, L, c, L', c', hp, h => by
    rw [pins_mk] at hp
    rcases hp with hl | ⟨rfl, hall⟩ | ⟨rfl, k, hk, hpk⟩
    · -- the `Equal` itself
      obtain ⟨lit, hlit⟩ := Option.isSome_iff_exists.mp hl
      have hmem : lit ∈ pinned x (.mk op ops kids) := by rw [pinned, hlit]; simp
      obtain ⟨a, b, kids', hr, hab⟩ := pinLit_some hlit
      simp only [Rule.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      rw [eval.eq_def] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hc := h.1
      simp only [argsAt, args, List.map_cons, List.map_nil, nth, List.getD_cons_zero,
        List.getD_cons_succ] at hc
      rcases hab with ⟨h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, h3, h4, h5, rfl⟩
      · obtain ⟨x1, y1, hx1, hy1, hk⟩ := (compare_raw h2).mp hc
        simp only [asBytes, h1, h4, Mem.reads, engine, h3] at hx1 hy1
        simp only [Option.some.injEq] at hy1; subst hy1
        exact ⟨x1, b.lit, hx1, hmem, hk⟩
      · obtain ⟨x1, y1, hx1, hy1, hk⟩ := (compare_raw h5).mp hc
        simp only [asBytes, h1, h4, Mem.reads, engine, h3] at hx1 hy1
        simp only [Option.some.injEq] at hx1; subst hx1
        exact ⟨y1, a.lit, hy1, hmem, hk.symm⟩
    · -- `Or`: some branch passed, on a table whose slot `x` is unchanged
      rw [eval.eq_def] at h
      simp only at h
      obtain ⟨k, hk, L1, hL1, h1⟩ := logical_or_ok E _ ret c (fun L1 => L1 x = L x)
        (fun k s c st s' c' he hs => (eval_frame E cap cd shp (· = x)
          (fun j e he' y hy hyx => hx j e he' (hyx ▸ hy)) ret k s c he x rfl).trans hs)
        kids L c rfl h
      obtain ⟨bs, lit, hbs, hl, hkk⟩ := pins_sound hx ret k L1 c (hall k hk) h1
      exact ⟨bs, lit, hL1 ▸ hbs, mem_pinned_kid hk hl, hkk⟩
    · -- `And`: the pinning child passed, on a table whose slot `x` is unchanged
      rw [eval.eq_def] at h
      simp only at h
      obtain ⟨L1, c1, L2, c2, hL1, h1⟩ := logical_and_ok E _ ret c (fun L1 => L1 x = L x)
        (fun k s c st s' c' he hs => (eval_frame E cap cd shp (· = x)
          (fun j e he' y hy hyx => hx j e he' (hyx ▸ hy)) ret k s c he x rfl).trans hs)
        kids L c rfl h k hk
      obtain ⟨bs, lit, hbs, hl, hkk⟩ := pins_sound hx ret k L1 c1 hpk h1
      exact ⟨bs, lit, hL1 ▸ hbs, mem_pinned_kid hk hl, hkk⟩
termination_by r => sizeOf r
decreasing_by all_goals (have := List.sizeOf_lt_of_mem hk; simp_wf; omega)

omit cap in
/-- **A pinned argument passes only as a pinned value** (`pinsArg_sound`).
    If `Engine.evaluate` passes a rule that pins shape `x` (outside every
    Array's elements), the bytes the scan recorded for `x` are one of the
    pinned literals, or keccak256 collides on two of those named inputs. -/
theorem pinsArg_sound (hw : (shp 0).WF) (hn : (shp 0).ids.Nodup) (hx : OutsideArrays shp x)
    {r : Rule} {cons c' : List Entry}
    (hp : pins x r = true) (h : evaluate E shp cd r cons = some (.ok, c')) :
    ∃ bs lit, readSlot cd ((scan cd (shp 0)).2 x) = some bs ∧ lit ∈ pinned x r ∧
      (bs = lit ∨ CollisionIn E.keccak (bs :: pinned x r)) := by
  unfold evaluate at h
  split at h
  · simp at h
  · rename_i hs
    split at h
    · simp at h
    · rename_i st L2 c2 he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨bs, lit, hbs, hl, hk⟩ := pins_sound E (capOf r) cd shp x hx [] r _ cons hp he
      rw [scanCap_accepts cd _ _ hw hn] at hs
      rw [scanCap_slot cd _ _ hw hn (by simpa using hs)
        (capOf_iff.mpr (pinned_captured r hl))] at hbs
      exact ⟨bs, lit, hbs, hl, eq_or_coll (by simp) (by simp [hl]) hk⟩

end

/-! ## On the value -/

/-- A shape outside every Array (`encl` empty: what a lint checks on the
    flat shape array) is `OutsideArrays`. -/
theorem outside_of_encl {ns : Array FNode} (hok : shapesOK ns) {x : Nat} (hx : x < ns.size)
    (he : encl ns x = []) : OutsideArrays (build ns) x := by
  obtain ⟨-, -, hn⟩ := integrity_wf ns hok
  have hsc := inScope_tree ns hok [] x hx (by simp [he])
  intro a e hae hxe
  unfold elemOf at hae
  have hsub : SubSh (.array a e) (build ns 0) := by
    by_cases ha : a < ns.size
    · split at hae
      · rename_i i e' h
        simp only [Option.some.injEq] at hae; subst hae
        have hid : i = a := by have := build_id ns a; rw [h] at this; exact this
        subst hid
        rw [← h]; exact build_sub ns hok _ ha
      · simp at hae
    · rw [build_eq] at hae
      have : enc' ns a = .word := by simp [enc', getElem!_neg ns a ha]; rfl
      simp [this] at hae
  exact absurd (scope_elem hn hsub hxe hsc) (by simp)

/-- **The pinned argument's value.** On calldata that encodes a value `v`
    the shapes describe, if `Engine.evaluate` passes a rule that pins a
    shape `x` outside every Array, then the component of `v` at `x` reads
    (`bytesOf`: its encoding, or the content of a `bytes` value) one of the
    pinned literals, or keccak256 collides on two of those named inputs. -/
theorem pinsArg_value (E : Env) {ns : Array FNode} (hok : shapesOK ns) {cd : Bytes}
    (hcd : cd.length < 2 ^ 200) {v : Val} (hd : Desc (build ns 0) v) (hc : content v = cd)
    {x : Nat} (hx : x < ns.size) (he : encl ns x = []) {r : Rule} {cons c' : List Entry}
    (hp : pins x r = true) (h : evaluate E (build ns) cd r cons = some (.ok, c')) :
    ∃ c lit, compAt (fun _ => 0) x (build ns 0) v = some c ∧ lit ∈ pinned x r ∧
      (bytesOf c = lit ∨ CollisionIn E.keccak (bytesOf c :: pinned x r)) := by
  obtain ⟨hb, hw, hn⟩ := integrity_wf ns hok
  obtain ⟨bs, lit, hbs, hl, hk⟩ := pinsArg_sound E cd (build ns) x hw hn (outside_of_encl hok hx he) hp h
  obtain ⟨-, hgood⟩ := scan_locations cd hcd (build ns 0) v hb hw hn hd hc
  have hat : At cd 0 (content v) := by rw [hc]; simpa using At_take cd 0 cd.length (by omega)
  have hrel : Rel (fun _ => true) cd (build ns 0) v [] (scan cd (build ns 0)).2 SpecSt.init :=
    ⟨fun t ht hsc _ => slot_goodB _ cd hcd (build ns 0) v 0 _ hb hgood hd hat hw hn t ht hsc,
      fun _ _ => rfl, fun b hb => by simp at hb⟩
  have hrd := rd_eq hrel (inScope_tree ns hok [] x hx (by simp [he])) rfl
  rw [hbs] at hrd
  cases hcx : compAt SpecSt.init.β x (build ns 0) v with
  | none => rw [hcx] at hrd; simp at hrd
  | some c =>
    rw [hcx] at hrd
    simp only [Option.map_some, Option.some.injEq] at hrd
    have hv : view c (SpecSt.init.w x) = bytesOf c := by
      cases c <;> simp [view, SpecSt.init, bytesOf]
    rw [hv] at hrd
    subst hrd
    exact ⟨c, lit, hcx, hl, hk⟩

end EndToEnd
