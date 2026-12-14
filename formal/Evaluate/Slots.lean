import Evaluate.Scope

/-!
# What a slot holds, against the value

`SlotFor cd sl oc win t`: the location slot `sl` of node `t` holds the
component `oc` of the value (`compAt`), cut to the `Slice` window `win`:

* no component (a variant branch that does not fit): the slot is unset;
* an Array value: an `Array` slot over exactly its encoding, with the
  element range of the window (all of it without one);
* any other value: a slot over exactly `bytesOf` it, narrowed to the
  window.

`good_slots`: what `DecoderFaithfulness.Good` (the slots `scan` and
`scanArrayElement` record) says, node by node, for every node not below an
Array of the subtree: `SlotFor` its component, without a window.
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-- A `Word` / `Buffer` / `Tuple` slot at `off` over `len` bytes, narrowed
    to the window. -/
def plainSlot (off len : Nat) (win : Option (Nat × Nat)) : Slot :=
  match win with
  | none => .plain off len
  | some (a, b) => .set off len a (a + b) true

/-- An `Array` slot over `len` bytes with `n` elements, narrowed to the
    window. -/
def arrSlot (off len n : Nat) (win : Option (Nat × Nat)) : Slot :=
  match win with
  | none => .arr off len n
  | some (a, b) => .set off len a (a + b) true

def winCount (win : Option (Nat × Nat)) (n : Nat) : Nat := (win.map Prod.snd).getD n

def SlotFor (cd : Bytes) (sl : Slot) (oc : Option Val) (win : Option (Nat × Nat)) (t : Sh) : Prop :=
  match oc with
  | none => sl = .unset
  | some c => Desc t c ∧
    match c with
    | .array vs =>
      ∃ off, At cd off (enc c) ∧
        sl = arrSlot off (enc c).length vs.length win ∧
        ∀ a b, win = some (a, b) → a + b ≤ vs.length
    | _ =>
      ∃ off, At cd off (bytesOf c) ∧ sl = plainSlot off (bytesOf c).length win ∧
        ∀ a b, win = some (a, b) → a + b ≤ (bytesOf c).length

theorem SlotFor.plain {cd : Bytes} {off : Nat} {c : Val} {t : Sh} (hd : Desc t c)
    (hna : ∀ vs, c ≠ .array vs) (hat : At cd off (bytesOf c)) :
    SlotFor cd (.plain off (bytesOf c).length) (some c) none t := by
  unfold SlotFor
  refine ⟨hd, ?_⟩
  cases c with
  | array vs => exact absurd rfl (hna vs)
  | _ => exact ⟨off, hat, rfl, fun _ _ h => by simp at h⟩

theorem bytesOf_tuple (vs : List Val) : bytesOf (.tuple vs) = encTuple vs := by
  simp [bytesOf, enc_tuple]

section
variable (β : Nat → Nat) (cd : Bytes) (hcd : cd.length < 2 ^ 200)
include hcd

theorem At.small {off : Nat} {bs : Bytes} (h : At cd off bs) : bs.length < 2 ^ 256 := by
  have := h.2; omega

omit hcd in
theorem desc_params {i lead : Nat} {k : Sh} {pre : Bytes} {args : List Val}
    (hd : Desc (.buffer i lead [k]) (.call pre args)) :
    Desc k (paramsVal k args) ∧ enc (paramsVal k args) = encTuple args := by
  cases k with
  | word j =>
    rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
    · simp [Desc] at hd
    · cases a <;> simp [Desc] at hd
      simp [paramsVal, Desc, hd.2, enc, encTuple_word]
    · simp [Desc] at hd
  | tuple j ks' => rw [Desc] at hd; simp only [paramsVal]; rw [Desc, enc_tuple]; exact ⟨hd.2, rfl⟩
  | _ => simp [Desc] at hd

omit hcd in
theorem same_branch {x : Nat} : ∀ {ks : List Sh} {k k' : Sh}, (idsAll ks).Nodup → k ∈ ks → k' ∈ ks →
    x ∈ k.ids → x ∈ k'.ids → k = k'
  | k0 :: ks, k, k', hn, hk, hk', hx, hx' => by
    rcases List.mem_cons.mp hk with h1 | h1 <;> rcases List.mem_cons.mp hk' with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd ((mem_idsAll (ks := ks)).mpr ⟨k', h2, hx'⟩) (disjoint_of_nodup hn hx)
    · subst h2; exact absurd ((mem_idsAll (ks := ks)).mpr ⟨k, h1, hx⟩) (disjoint_of_nodup hn hx')
    · simp only [idsAll] at hn
      exact same_branch (List.nodup_append.mp hn).2.1 h1 h2 hx hx'

omit hcd in
theorem wfAll_mem : ∀ {ks : List Sh} {k : Sh}, WFAll ks → k ∈ ks → k.WF
  | k0 :: ks, k, h, hk => by
    simp only [WFAll] at h
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h.1
    · exact wfAll_mem h.2 hk

omit hcd in
/-- The root slot of a `Buffer` node. -/
theorem buffer_root {i lead : Nat} {ks : List Sh} {x : Val} {L : Loc} {off : Nat}
    (hd : Desc (.buffer i lead ks) x) (hl : L i = .plain off (content x).length)
    (hat : At cd off (content x)) :
    SlotFor cd (L (Sh.buffer i lead ks).id) (compAt β (Sh.buffer i lead ks).id (.buffer i lead ks) x) none
      (.buffer i lead ks) := by
  have hbx : bytesOf x = content x := by
    rcases desc_buffer hd with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ <;> rfl
  have hna : ∀ vs, x ≠ .array vs := by
    intro vs h; subst h
    rcases desc_buffer hd with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, h, -⟩ <;> simp at h
  rw [compAt_self]
  simp only [Sh.id, hl]
  have := SlotFor.plain (cd := cd) (off := off) (c := x) (t := .buffer i lead ks) hd hna
    (by rw [hbx]; exact hat)
  rwa [hbx] at this

mutual
  theorem slot_good : (s : Sh) → (x : Val) → (off : Nat) → (L : Loc) → Good L s x off → Desc s x →
      At cd off (enc x) → s.WF → s.ids.Nodup →
      ∀ t, SubSh t s → t.id ∈ scopeIds [] s → SlotFor cd (L t.id) (compAt β t.id s x) none t
    | .word i, .word w, off, L, hg, hd, hat, _, _, t, ht, hsc => by
      cases ht
      simp only [Good] at hg
      rw [compAt_self]
      simp only [Sh.id, hg]
      have hw : w.length = 32 := by simpa [Desc] using hd
      have := SlotFor.plain (cd := cd) (off := off) (c := .word w) (t := .word i) hd (by simp) (by simpa [bytesOf, enc] using hat)
      simpa [bytesOf, enc, hw] using this
    | .tuple i ks, .tuple vs, off, L, hg, hd, hat, hw, hn, t, ht, hsc => by
      simp only [Good] at hg
      by_cases hti : t = .tuple i ks
      · subst hti
        rw [compAt_self]; simp only [Sh.id, hg.1]
        have := SlotFor.plain (cd := cd) (off := off) (c := .tuple vs) (t := .tuple i ks) hd (by simp)
          (by rw [bytesOf_tuple, ← enc_tuple]; exact hat)
        rwa [bytesOf_tuple] at this
      · have hne : t.id ≠ i := ht.not_root hn hti
        cases ht with
        | refl => exact absurd rfl hti
        | tuple hk hs =>
          rename_i k
          obtain ⟨n, hkn⟩ := List.mem_iff_getElem?.mp hk
          simp only [Sh.ids, List.nodup_cons] at hn
          rw [compAt_tuple, if_neg (Ne.symm hne)]
          simp only
          rw [compL_pos β _ ks vs n k hn.2 hkn hs.id_mem]
          simp only [scopeIds, List.mem_cons, hne, false_or] at hsc
          rw [Desc] at hd
          simp only [Sh.WF] at hw
          have hat' := hat
          rw [enc_tuple, show encTuple vs = (encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2
            from rfl, At_append, encParts_fst_length] at hat'
          exact slot_fields ks vs off 0 (headLen vs) L hg.2 hd.2 (by simpa using hat'.1) hat'.2 hw.2 hn.2
            t n k hkn hs hsc
    | .array i e, .array vs, off, L, hg, hd, hat, hw, hn, t, ht, hsc => by
      simp only [Good] at hg
      have hti : t = .array i e := Classical.byContradiction fun hti => by
        have hne : t.id ≠ i := ht.not_root hn hti
        simp only [scopeIds, List.not_mem_nil, ite_false, List.mem_cons, or_false] at hsc
        exact hne hsc
      subst hti
      rw [compAt_self]
      simp only [Sh.id, hg, SlotFor]
      exact ⟨hd, off, hat, rfl, fun _ _ h => by simp at h⟩
    | .buffer i lead ks, x, off, L, hg, hd, hat, hw, hn, t, ht, hsc => by
      simp only [Good] at hg
      rw [enc_buffer hd] at hat
      unfold encBytes at hat
      rw [At_append, At_append] at hat
      simp only [length_word] at hat
      exact slot_goodB _ x (off + 32) L rfl hg hd hat.1.2 hw hn t ht hsc
    | .word _, .tuple _, _, _, _, hd, _, _, _, _, _, _ | .word _, .array _, _, _, _, hd, _, _, _, _, _, _
    | .word _, .bytes _, _, _, _, hd, _, _, _, _, _, _ | .word _, .call _ _, _, _, _, hd, _, _, _, _, _, _
    | .tuple _ _, .word _, _, _, _, hd, _, _, _, _, _, _ | .tuple _ _, .array _, _, _, _, hd, _, _, _, _, _, _
    | .tuple _ _, .bytes _, _, _, _, hd, _, _, _, _, _, _ | .tuple _ _, .call _ _, _, _, _, hd, _, _, _, _, _, _
    | .array _ _, .word _, _, _, _, hd, _, _, _, _, _, _ | .array _ _, .tuple _, _, _, _, hd, _, _, _, _, _, _
    | .array _ _, .bytes _, _, _, _, hd, _, _, _, _, _, _ | .array _ _, .call _ _, _, _, _, hd, _, _, _, _, _, _ => by
      simp [Desc] at hd
  termination_by s => (sizeOf s, 2)
  decreasing_by
    all_goals
      simp_wf
      first
        | (apply Prod.Lex.right; omega)
        | (apply Prod.Lex.left; simp; omega)
        | (apply Prod.Lex.left; simp)
        | (apply Prod.Lex.left; omega)

  theorem slot_goodB : (s : Sh) → (x : Val) → (off : Nat) → (L : Loc) → s.isBuffer = true →
      GoodB L s x off → Desc s x → At cd off (content x) → s.WF → s.ids.Nodup →
      ∀ t, SubSh t s → t.id ∈ scopeIds [] s → SlotFor cd (L t.id) (compAt β t.id s x) none t
    | .buffer i lead [k], x, off, L, _, hg, hd, hat, hw, hn, t, ht, hsc => by
      by_cases hti : t = .buffer i lead [k]
      · subst hti
        cases x with
        | call => simp only [GoodB] at hg; exact buffer_root β cd hd hg.1 hat
        | _ => simp [GoodB] at hg
      · have hne : t.id ≠ i := ht.not_root hn hti
        simp only [scopeIds, List.mem_cons, hne, false_or] at hsc
        simp only [Sh.ids, List.nodup_cons] at hn
        cases ht with
        | refl => exact absurd rfl hti
        | buffer hk hs =>
          rename_i k2
          simp only [List.mem_singleton] at hk; subst k2
          rw [compAt_buffer1, if_neg (Ne.symm hne)]
          unfold bufStep
          cases x with
          | call pre args =>
            simp only [GoodB] at hg
            simp only [Sh.WF] at hw
            obtain ⟨hdk, hek⟩ := desc_params hd
            have hpre : pre.length = lead := by
              rcases desc_buffer hd with ⟨_, _, _, _, h, hp, -⟩ | ⟨_, _, _, _, _, h, hp, -⟩ | ⟨_, h, -⟩
              · simp at h; rw [h.1]; exact hp
              · simp at h; rw [h.1]; exact hp
              · simp at h
            simp only [content] at hat
            rw [At_append, hpre] at hat
            exact slot_good _ (paramsVal _ args) (off + lead) L hg.2 hdk (by rw [hek]; exact hat.2) hw.2
              (by simpa [idsAll] using hn.2) t hs (by simpa [scopeAll] using hsc)
          | _ => simp [GoodB] at hg
    | .buffer i lead [], x, off, L, _, hg, hd, hat, hw, hn, t, ht, hsc => by
      have hti : t = .buffer i lead [] := by
        cases ht with
        | refl => rfl
        | buffer hk _ => simp at hk
      subst hti
      simp only [GoodB] at hg
      exact buffer_root β cd hd hg.1 hat
    | .buffer i lead (k1 :: k2 :: ks), x, off, L, _, hg, hd, hat, hw, hn, t, ht, hsc => by
      simp only [GoodB] at hg
      by_cases hti : t = .buffer i lead (k1 :: k2 :: ks)
      · subst hti; exact buffer_root β cd hd hg.1 hat
      · have hne : t.id ≠ i := ht.not_root hn hti
        simp only [scopeIds, List.mem_cons, hne, false_or] at hsc
        simp only [Sh.ids, List.nodup_cons] at hn
        cases ht with
        | refl => exact absurd rfl hti
        | buffer hk hs =>
          rename_i k
          rw [compAt_bufferV β _ _ _ _ (fun k h' => by simp at h'), if_neg (Ne.symm hne),
            compV_find β _ _ k _ hn.2 hk hs.id_mem]
          simp only [Sh.WF] at hw
          have hw' : ∀ k ∈ k1 :: k2 :: ks, k.isBuffer = true ∧ k.WF :=
            fun k hk => ⟨hw.1 k hk, wfAll_mem hw.2 hk⟩
          obtain ⟨k', hk', hsc'⟩ := mem_scopeAll.mp hsc
          have hkk : k' = k := same_branch hn.2 hk' hk (scopeIds_sub_ids [] k' _ hsc') hs.id_mem
          rw [hkk] at hsc'
          exact slot_variants _ (content x) off L hg.2 hat hw' hn.2 t k hk hs hsc'
    | .word _, _, _, _, hb, _, _, _, _, _, _, _, _ | .tuple _ _, _, _, _, hb, _, _, _, _, _, _, _, _
    | .array _ _, _, _, _, hb, _, _, _, _, _, _, _, _ => by simp [Sh.isBuffer] at hb
  termination_by s => (sizeOf s, 1)
  decreasing_by
    all_goals
      simp_wf
      first
        | (apply Prod.Lex.right; omega)
        | (apply Prod.Lex.left; simp; omega)
        | (apply Prod.Lex.left; simp)
        | (apply Prod.Lex.left; omega)

  theorem slot_fields : (ks : List Sh) → (vs : List Val) → (off head cursor : Nat) → (L : Loc) →
      GoodFields L ks vs off head cursor → DescL ks vs →
      At cd (off + head) (encParts vs cursor).1 → At cd (off + cursor) (encParts vs cursor).2 →
      WFAll ks → (idsAll ks).Nodup →
      ∀ t (n : Nat) k, ks[n]? = some k → SubSh t k → t.id ∈ scopeAll [] ks →
        SlotFor cd (L t.id) (vs[n]?.bind (compAt β t.id k)) none t
    | [], _, _, _, _, _, _, _, _, _, _, _, t, n, k, hkn, _, _ => by simp at hkn
    | _ :: _, [], _, _, _, _, _, hd, _, _, _, _, _, _, _, _, _, _ => by simp [DescL] at hd
    | k0 :: ks, v :: vs, off, head, cursor, L, hg, hd, hh, ht, hw, hn, t, n, k, hkn, hs, hsc => by
      rw [DescL] at hd
      simp only [WFAll] at hw
      have hn0 := hn
      simp only [idsAll] at hn0
      have hn' := List.nodup_append.mp hn0
      simp only [GoodFields] at hg
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hkn; subst hkn
        simp only [List.getElem?_cons_zero, Option.bind_some]
        have hsc0 : t.id ∈ scopeIds [] k0 := by
          simp only [scopeAll, List.mem_append] at hsc
          rcases hsc with h | h
          · exact h
          · obtain ⟨k2, hk2, h2⟩ := mem_scopeAll.mp h
            exact absurd (mem_idsAll.mpr ⟨k2, hk2, scopeIds_sub_ids [] k2 _ h2⟩)
              (disjoint_of_nodup hn hs.id_mem)
        by_cases hst : v.isStatic
        · simp only [hst, ite_true] at hg
          rw [encParts_cons_static hst, At_append] at hh
          exact slot_good k0 v _ L hg.1 hd.1 hh.1 hw.1 hn'.1 t hs hsc0
        · simp only [hst, Bool.false_eq_true, ite_false] at hg
          rw [encParts_cons_dyn (by simpa using hst), At_append] at ht
          exact slot_good k0 v _ L hg.1 hd.1 ht.1 hw.1 hn'.1 t hs hsc0
      | succ m =>
        simp only [List.getElem?_cons_succ] at hkn ⊢
        have hsc' : t.id ∈ scopeAll [] ks := by
          simp only [scopeAll, List.mem_append] at hsc
          rcases hsc with h | h
          · exact absurd (mem_idsAll.mpr ⟨k, List.mem_of_getElem? hkn, hs.id_mem⟩)
              (disjoint_of_nodup hn (scopeIds_sub_ids [] k0 _ h))
          · exact h
        by_cases hst : v.isStatic
        · simp only [hst, ite_true] at hg
          rw [encParts_cons_static hst, At_append] at hh
          rw [encParts_cons_static hst] at ht
          exact slot_fields ks vs off (head + (enc v).length) cursor L hg.2 hd.2
            (by rw [← Nat.add_assoc]; exact hh.2) ht hw.2 hn'.2.1 t m k hkn hs hsc'
        · simp only [hst, Bool.false_eq_true, ite_false] at hg
          rw [encParts_cons_dyn (by simpa using hst), At_append] at hh ht
          simp only [length_word] at hh
          exact slot_fields ks vs off (head + 32) (cursor + (enc v).length) L hg.2 hd.2
            (by rw [← Nat.add_assoc]; exact hh.2) (by rw [← Nat.add_assoc]; exact ht.2) hw.2 hn'.2.1
            t m k hkn hs hsc'
  termination_by ks => (sizeOf ks, 3)
  decreasing_by
    all_goals
      simp_wf
      first
        | (apply Prod.Lex.right; omega)
        | (apply Prod.Lex.left; simp; omega)
        | (apply Prod.Lex.left; simp)
        | (apply Prod.Lex.left; omega)

  theorem slot_variants : (ks : List Sh) → (b : Bytes) → (off : Nat) → (L : Loc) →
      GoodVariants L ks b off → At cd off b → (∀ k ∈ ks, k.isBuffer = true ∧ k.WF) →
      (idsAll ks).Nodup →
      ∀ t k, k ∈ ks → SubSh t k → t.id ∈ scopeIds [] k →
        SlotFor cd (L t.id) (varStep β t.id k b) none t
    | [], _, _, _, _, _, _, _, _, _, hk, _, _ => by simp at hk
    | k0 :: ks, b, off, L, hg, hat, hw, hn, t, k, hk, hs, hsc => by
      simp only [GoodVariants] at hg
      have hn0 := hn
      simp only [idsAll] at hn0
      have hn' := List.nodup_append.mp hn0
      rcases List.mem_cons.mp hk with hkk | hk
      · subst k
        rcases hg.1 with ⟨v, hdv, hcv, hgb⟩ | ⟨hno, hcl⟩
        · have hex : ∃ y, Desc k0 y ∧ content y = b := ⟨v, hdv, hcv⟩
          unfold varStep
          rw [dif_pos hex]
          have hch := Classical.choose_spec hex
          have hveq : Classical.choose hex = v :=
            content_inj k0 _ v (hw k0 (by simp)).1 hch.1 hdv (hch.2.trans hcv.symm)
              (by rw [hch.2]; exact At.small cd hcd hat)
          rw [hveq]
          exact slot_goodB k0 v off L (hw k0 (by simp)).1 hgb hdv (by rw [hcv]; exact hat)
            (hw k0 (by simp)).2 hn'.1 t hs hsc
        · unfold varStep
          rw [dif_neg (fun ⟨y, hy1, hy2⟩ => hno y hy1 hy2)]
          simp only [SlotFor]
          exact hcl t.id hs.id_mem
      · have hk0 : t.id ∉ k0.ids := fun h => disjoint_of_nodup hn h (mem_idsAll.mpr ⟨k, hk, hs.id_mem⟩)
        exact slot_variants ks b off L hg.2 hat (fun k hk => hw k (by simp [hk])) hn'.2.1 t k hk hs hsc
  termination_by ks => (sizeOf ks, 3)
  decreasing_by
    all_goals
      simp_wf
      first
        | (apply Prod.Lex.right; omega)
        | (apply Prod.Lex.left; simp; omega)
        | (apply Prod.Lex.left; simp)
        | (apply Prod.Lex.left; omega)
end

end

end Evaluate
