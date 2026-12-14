import Typing.Progress

/-!
# A static check under which a condition never goes wrong

`staticOK ns rs` is decidable on the condition alone (shapes and rules).
`static_never_malformed`: when `Integrity` accepts the condition and
`staticOK` holds, `Engine.evaluate` never returns `Malformed` on calldata
that encodes a value the shapes describe, whatever the value, the
environment, the `Call` targets and the incoming records.

What the check asks of each node, beyond `Integrity` (`W`: the nodes a
`Slice` above targets):

* **No variant branch above an operand.** A `Calldata` / `Length` operand
  is not on a node inside a branch of a variant `Buffer` (`varAbove`); a
  branch may not fit, and is then cleared.
* **Widths fixed.** Every `Uint` / `Int` operand, and the `Raw` allowance
  key, has a static byte length (`staticLen`) of 1 to 32 bytes (32 for the
  key): a `Literal` of that length, a `Calldata` operand of a `Word` no
  `Slice` above narrows, or one of the 32-byte sources.
* **Addresses are literals** that fit in 20 bytes (a word from calldata
  may carry upper bytes, even in canonical calldata).
* **The selector of a `Call` is a 4-byte literal.**
* **`Bitmask` operands share one non-zero static length.**
* **`ReturnData` reads word 0** (a `Call` that passes returns at least one
  word).
* **`Slice` cuts a `Word`** no `Slice` above narrows, with literal bounds
  that fit its 32 bytes (the bounds of a `Buffer` or an `Array` depend on
  the data).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Typing
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

/-! ## Variant branches above a node -/

mutual
  /-- Node `j` lies in a branch of a variant `Buffer` of `s`. -/
  def varAbove (j : Nat) : Sh → Bool
    | .word _ => false
    | .tuple _ ks => varAboveL j ks
    | .array _ e => varAbove j e
    | .buffer _ _ ks => (ks.length != 1 && (idsAll ks).contains j) || varAboveL j ks
  def varAboveL (j : Nat) : List Sh → Bool
    | [] => false
    | k :: ks => varAbove j k || varAboveL j ks
end

theorem varAboveL_of {j : Nat} {k : Sh} : ∀ {ks : List Sh}, k ∈ ks → varAbove j k = true →
    varAboveL j ks = true
  | k' :: ks, hk, h => by
    rw [varAboveL]
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [h]
    · simp [varAboveL_of hk h]

theorem varAbove_sub {j : Nat} {t s : Sh} (hs : SubSh t s) (h : varAbove j t = true) :
    varAbove j s = true := by
  induction hs with
  | refl => exact h
  | buffer hk' _ ih => rw [varAbove]; simp [varAboveL_of hk' (ih h)]
  | tuple hk' _ ih => rw [varAbove]; exact varAboveL_of hk' (ih h)
  | array _ ih => rw [varAbove]; exact ih h

theorem varAbove_of_cleared {β : Nat → Nat} {j : Nat} {s : Sh} {x : Val} (h : ClearedAt β j s x) :
    varAbove j s = true := by
  obtain ⟨i, lead, ks, k, x', hs, hv, hk, hj, -, -⟩ := h
  apply varAbove_sub hs
  have h1 : ks.length ≠ 1 := by
    intro h1
    match ks, h1 with
    | [k'], _ => exact hv k' rfl
  have h2 : j ∈ idsAll ks := mem_idsAll.mpr ⟨k, hk, hj⟩
  simp [varAbove, h1, h2]

/-! ## The check -/

section
variable (ns : Array FNode)

/-- The byte length an operand reads whatever the calldata (`W`: nodes a
    `Slice` above narrows): `none` when it depends on the data. -/
def staticLen (W : List Nat) (o : Operand) : Option Nat :=
  match o.src with
  | .calldata => if enc' ns o.index = .word ∧ o.index ∉ W then some 32 else none
  | .literal => some o.lit.length
  | _ => some 32

/-- A static length of 1 to 32 bytes. -/
def widthOK : Option Nat → Bool
  | some n => 1 ≤ n && n ≤ 32
  | none => false

theorem widthOK_iff {x : Option Nat} : widthOK x = true ↔ ∃ n, x = some n ∧ 1 ≤ n ∧ n ≤ 32 := by
  cases x <;> simp [widthOK]

/-- One non-zero static length for all. -/
def sameLen (xs : List (Option Nat)) : Bool :=
  match xs.head? with
  | some (some n) => n != 0 && xs.all (· == some n)
  | _ => false

theorem sameLen_iff {xs : List (Option Nat)} (h : sameLen xs = true) :
    ∃ n, n ≠ 0 ∧ ∀ x ∈ xs, x = some n := by
  unfold sameLen at h
  split at h
  · rename_i n _
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at h
    exact ⟨n, h.1, h.2⟩
  · simp at h

/-- A literal address that fits in 20 bytes. -/
def litAddr (o : Operand) : Prop :=
  o.src = .literal ∧ ∃ w, wordOf o.i o.lit = some w ∧ w < 2 ^ 160

instance (o : Operand) : Decidable (litAddr o) := by
  unfold litAddr
  cases wordOf o.i o.lit <;> simp <;> infer_instance

/-- Operand `m`. -/
abbrev argAt (ops : List Operand) (m : Nat) : Operand := ops.getD m default

/-- The checks on one node. -/
def StaticNode (W : List Nat) (op : Op) (ops : List Operand) : Prop :=
  (∀ o ∈ ops, (o.src = .calldata ∨ o.src = .length) → varAbove o.index (build ns 0) = false) ∧
  (∀ o ∈ ops, o.src = .returnData → o.index = 0) ∧
  (∀ o ∈ ops, o.i ≠ .raw → widthOK (staticLen ns W o) = true) ∧
  (op = .withinAllowance → staticLen ns W (argAt ops 0) = some 32) ∧
  (∀ k < ops.length, AddrPos op ops.length k → litAddr (argAt ops k)) ∧
  (op = .call → 3 ≤ ops.length → (argAt ops 1).src = .literal ∧ (argAt ops 1).lit.length = 4) ∧
  (op = .bitmask → sameLen (ops.map (staticLen ns W)) = true) ∧
  (op = .slice →
    enc' ns (argAt ops 0).index = .word ∧ (argAt ops 0).index ∉ W ∧ (argAt ops 1).src = .literal ∧
    (ops.length = 3 → (argAt ops 2).src = .literal) ∧
    bounds (argAt ops 1, some (argAt ops 1).lit)
      (if ops.length = 3 then some (argAt ops 2, some (argAt ops 2).lit) else none) 32
      ≠ none)

instance (op : Op) (n k : Nat) : Decidable (AddrPos op n k) := by unfold AddrPos; infer_instance

set_option synthInstance.maxSize 1024 in
instance (W : List Nat) (op : Op) (ops : List Operand) : Decidable (StaticNode ns W op ops) := by
  unfold StaticNode; infer_instance

/-- The check on the tree, `W` handed down as `Slice`s open. -/
def staticTree : List Nat → Rule → Bool
  | W, .mk op ops kids =>
    decide (StaticNode ns W op ops) && kids.attach.all fun ⟨k, _⟩ => staticTree (nextW op ops W) k
termination_by _ r => sizeOf r
decreasing_by have := List.sizeOf_lt_of_mem ‹k ∈ kids›; simp_wf; omega

theorem staticTree_mk {W : List Nat} {op : Op} {ops : List Operand} {kids : List Rule} :
    staticTree ns W (.mk op ops kids) = true ↔
      StaticNode ns W op ops ∧ ∀ k ∈ kids, staticTree ns (nextW op ops W) k = true := by
  rw [staticTree]; simp

/-- **The static check** on a condition. -/
def staticOK (rs : Array FRule) : Bool := staticTree ns [] (buildR rs 0)

theorem At.static {sc sc' : Scope} {W W' : List Nat} {r r' : Rule} (h : At ns sc W r sc' W' r')
    (hs : staticTree ns W r = true) : staticTree ns W' r' = true := by
  induction h with
  | refl => exact hs
  | kid hk _ ih => rw [staticTree_mk] at hs; exact ih (hs.2 _ hk)

end

/-! ## Soundness -/

section
variable {ns : Array FNode} (hok : shapesOK ns) {v : Val} (hd : Desc (build ns 0) v)
include hok hd

/-- What `staticLen` promises: an operand that reads, reads that many
    bytes. -/
theorem staticLen_sound (E : Env) {I W : List Nat} {S : SpecSt} {ret : List Nat}
    (hi : Inv (build ns 0) v I W S) {o : Operand} {n : Nat} (hs : staticLen ns W o = some n)
    {bs : Bytes} (hb : asBytes E ((spec (build ns 0) v).reads S ret) o = some bs) : bs.length = n := by
  obtain ⟨-, -, hn⟩ := integrity_wf ns hok
  have h0 : 0 < ns.size := by have := hok.1; omega
  unfold staticLen at hs
  unfold asBytes at hb
  cases hsrc : o.src <;> simp only [hsrc] at hs hb
  · -- calldata
    split at hs
    · rename_i hw
      simp only [Option.some.injEq] at hs; subst hs
      simp only [Mem.reads, spec] at hb
      cases hc : compAt S.β o.index (build ns 0) v with
      | none => simp [hc] at hb
      | some c =>
        rw [hc] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        have hmem : o.index ∈ (build ns 0).ids := by
          by_cases hm : o.index ∈ (build ns 0).ids
          · exact hm
          · rw [compAt_out S.β o.index _ v hm] at hc; simp at hc
        obtain ⟨t, ht, hid⟩ := exists_sub _ _ hmem
        have htb : t = build ns o.index := hid ▸ sub_build ns hok ht 0 h0 rfl
        have hword : t = .word o.index := by rw [htb, build_eq, hw.1]
        have hdc := compAt_desc S.β ht v c hn hd (hid ▸ hc)
        rw [hword] at hdc
        have hwin : S.w o.index = none := by
          cases hwo : S.w o.index with
          | none => rfl
          | some p => exact absurd (hi.winW o.index (by simp [hwo])) hw.2
        rw [hwin] at hb
        cases c with
        | word w => simp [Desc] at hdc; simp [view, bytesOf, enc] at hb; rw [← hb]; exact hdc
        | _ => simp [Desc] at hdc
    · simp at hs
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  all_goals first
    | (simp only [Option.some.injEq] at hb; subst hb; simp)
    | (obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hb; simp)

/-- **A node the static check accepts meets no data-dependent case.** -/
theorem static_no_fault (E : Env) {sc : Scope} {W : List Nat} {op : Op} {ops : List Operand}
    {kids : List Rule} {S : SpecSt} {ret : List Nat} (ht : TreeOK ns sc (.mk op ops kids))
    (hs : StaticNode ns W op ops) (hi : Inv (build ns 0) v sc.iterated W S)
    (hret : sc.returnData = true → ret ≠ []) : ¬SpecFault E (build ns 0) v op ops S ret := by
  rw [TreeOK_mk] at ht
  have hnode := ht.1
  obtain ⟨hvar, hrd, hwid, hkey, haddr, hsel, hbm, hsl⟩ := hs
  simp only [argAt] at hkey haddr hsel hsl
  have hlen : ∀ {o : Operand} {n : Nat} {bs : Bytes}, staticLen ns W o = some n →
      asBytes E ((spec (build ns 0) v).reads S ret) o = some bs → bs.length = n :=
    fun hs hb => staticLen_sound hok hd E hi hs hb
  generalize hRd : (spec (build ns 0) v).reads S ret = Rd at hlen
  have hxs : ∀ k (hk : k < ops.length), nth (args E Rd ops) k = (ops[k], asBytes E Rd ops[k]) :=
    fun k hk => nth_args hk
  intro hf
  unfold SpecFault at hf
  rw [hRd] at hf
  rcases hf with ⟨o, ho, hsrc, hc⟩ | ⟨o, ho, hsrc, hr⟩ | hw | ⟨k, hpos, w, hw, hbig⟩ |
    ⟨rfl, h3, bs, hb, h4⟩ | ⟨rfl, a, b, c, ha, hb, hc, hh⟩ | ⟨rfl, len, hl, hb⟩
  · -- cleared variant branch
    have := varAbove_of_cleared hc
    rw [hvar o ho hsrc] at this; simp at this
  · -- return index
    have h0 := hrd o ho hsrc
    have hin := List.all_eq_true.mp hnode.2.1 o ho
    unfold inScope at hin; rw [hsrc] at hin
    have hne := hret hin
    rw [← hRd] at hr; simp only [Mem.reads] at hr
    rw [h0] at hr
    cases ret with
    | nil => exact hne rfl
    | cons _ _ => simp at hr
  · rcases hw with ⟨o, ho, hi', bs, hb, hbad⟩ | ⟨hop, bs, hb, hbad⟩
    · obtain ⟨n, hn, h1, h2⟩ := widthOK_iff.mp (hwid o ho hi')
      have := hlen hn hb; omega
    · subst hop
      have hk := hkey rfl
      have h2 : 2 ≤ ops.length := by
        unfold Evaluate.nodeOK at hnode
        have := matchK_length ns sc ops _ hnode.2.2.2.1
        have := (kinds_allow ns sc hnode.2.2.2.1).1; omega
      rw [hxs 0 (by omega)] at hb
      rw [getD_eq (show 0 < ops.length by omega)] at hk
      have := hlen hk hb; omega
  · -- address
    have hk : k < ops.length := by
      have hpos' := hpos
      rcases hpos' with ⟨hop, rfl⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
      · subst hop; unfold Evaluate.nodeOK at hnode; simp only at hnode; omega
      · exact h
      · exact h
    obtain ⟨hlit, w0, hw0, hlt⟩ := haddr k hk hpos
    rw [hxs k hk] at hw
    rw [getD_eq hk] at hlit hw0
    unfold Arg.word at hw
    simp only [asBytes, hlit, Option.bind_some] at hw
    rw [hw0] at hw; simp only [Option.some.injEq] at hw; omega
  · -- selector
    obtain ⟨hlit, h4'⟩ := hsel rfl h3
    rw [hxs 1 (by omega)] at hb
    rw [getD_eq (show 1 < ops.length by omega)] at hlit h4'
    simp only [asBytes, hlit, Option.some.injEq] at hb
    rw [← hb] at h4; exact h4 h4'
  · -- bitmask
    obtain ⟨n, hn0, hn'⟩ := sameLen_iff (hbm rfl)
    have hn : ∀ o ∈ ops, staticLen ns W o = some n := fun o ho => hn' _ (List.mem_map_of_mem ho)
    have h3 : ops.length = 3 := by
      unfold Evaluate.nodeOK at hnode; exact kinds_bbb ns sc hnode.2.2.2
    rw [hxs 0 (by omega)] at ha; rw [hxs 1 (by omega)] at hb; rw [hxs 2 (by omega)] at hc
    have la := hlen (hn _ (List.getElem_mem (by omega))) ha
    have lb := hlen (hn _ (List.getElem_mem (by omega))) hb
    have lc := hlen (hn _ (List.getElem_mem (by omega))) hc
    omega
  · -- slice bounds
    obtain ⟨hw, hW, hl1, hl2, hbd⟩ := hsl rfl
    have hn23 : ops.length = 2 ∨ ops.length = 3 := by
      unfold Evaluate.nodeOK at hnode; exact (kinds_slice ns sc hnode.2.2.2.1).1
    -- the target reads 32 bytes
    have hlen32 : len = 32 := by
      rw [← hRd] at hl
      generalize ht0 : ops.getD 0 default = t0 at hl hw hW
      simp only [Mem.reads, spec] at hl
      cases hc : compAt S.β t0.index (build ns 0) v with
      | none => simp [hc] at hl
      | some c =>
        rw [hc] at hl
        simp only [Option.map_some, Option.some.injEq] at hl
        have hwin : S.w t0.index = none := by
          cases hwo : S.w t0.index with
          | none => rfl
          | some p => exact absurd (hi.winW _ (by simp [hwo])) hW
        rw [hwin] at hl
        simp only [Option.map_none, Option.getD_none] at hl
        obtain ⟨-, -, hn⟩ := integrity_wf ns hok
        have h0 : 0 < ns.size := by have := hok.1; omega
        have hmem : t0.index ∈ (build ns 0).ids := by
          by_cases hm : t0.index ∈ (build ns 0).ids
          · exact hm
          · rw [compAt_out S.β _ _ v hm] at hc; simp at hc
        obtain ⟨t, ht, hid⟩ := exists_sub _ _ hmem
        have htb : t = build ns _ := hid ▸ sub_build ns hok ht 0 h0 rfl
        have hword : t = .word t0.index := by rw [htb, build_eq, hw]
        have hdc := compAt_desc S.β ht v c hn hd (hid ▸ hc)
        rw [hword] at hdc
        cases c with
        | word w => simp [Desc] at hdc; simp [lenOf, bytesOf, enc] at hl; omega
        | _ => simp [Desc] at hdc
    subst hlen32
    apply hbd
    rw [← hb, hxs 1 (by omega)]
    rw [getD_eq (show 1 < ops.length by omega)] at hl1 ⊢
    simp only [asBytes, hl1]
    by_cases h3 : ops.length = 3
    · rw [iteT h3, iteT h3, hxs 2 (by omega)]
      have := hl2 h3
      rw [getD_eq (show 2 < ops.length by omega)] at this ⊢
      simp only [asBytes, this]
    · rw [iteF h3, iteF h3]

end

/-- **Well-typed conditions don't go wrong.** For a condition `Integrity`
    accepts (`integrityOK`) and the static check accepts (`staticOK`), and
    calldata encoding a value its shapes describe, `Engine.evaluate` never
    returns `Malformed`: for every environment (`Call` targets, adapters,
    allowances, keccak256) and every incoming records. -/
theorem static_never_malformed (E : Env) {ns : Array FNode} {rs : Array FRule}
    (hok : integrityOK ns rs) (hs : staticOK ns rs = true) {v : Val} (hd : Desc (build ns 0) v)
    {cd : Bytes} (hcd : cd.length < 2 ^ 200) (hc : content v = cd) (cons c : List Entry) :
    evaluate E (build ns) cd (buildR rs 0) cons ≠ some (.malformed, c) := by
  intro h
  obtain ⟨sc, W, op, ops, kids, S, ret, hat, hi, hret, hf⟩ :=
    evaluate_malformed_cause hok.1 hd E hok.2.2.2 hcd hc h
  have ht := hat.treeOK (tree_ok ns rs hok.2.2.2)
  have hst := At.static ns hat hs
  rw [staticTree_mk] at hst
  exact static_no_fault hok.1 hd E ht hst.1 hi hret hf

/-! ## Non-vacuity -/

/-- `f(uint256)`: the root `Buffer` (4-byte selector), its `Tuple`, one
    `Word`. -/
def exShapes : Array FNode := #[⟨.buffer, 0, 4⟩, ⟨.tuple, 0, 0⟩, ⟨.word, 1, 0⟩]

/-- `Equal(Uint)` of the argument and the 1-byte literal `7`. -/
def exRules : Array FRule :=
  #[⟨0, .equal, [⟨.calldata, .uint, 2, []⟩, ⟨.literal, .uint, 0, [⟨7, by omega⟩]⟩]⟩]

/-- The same, reading the whole calldata (`Buffer` 0) as a `Uint`: its width
    depends on the data. -/
def exWide : Array FRule :=
  #[⟨0, .equal, [⟨.calldata, .uint, 0, []⟩, ⟨.literal, .uint, 0, [⟨7, by omega⟩]⟩]⟩]

theorem ex_static : integrityOK exShapes exRules ∧ staticOK exShapes exRules = true :=
  ⟨by decide, by decide +kernel⟩

theorem ex_wide : integrityOK exShapes exWide ∧ staticOK exShapes exWide = false :=
  ⟨by decide, by decide +kernel⟩

end Typing
