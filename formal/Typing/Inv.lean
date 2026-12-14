import Typing.Equiv

/-!
# What the specification's table keeps during evaluation

The value-level walk (`Evaluate.spec`, `evaluateSpec`) binds each iterated
Array to an element and keeps a `Slice` window per node. `Inv` says those
bindings and windows stay inside the value:

* every iterated Array is bound to an index below its element count;
* every window `(start, length)` ends within the component it cuts
  (byte length, or element count of an Array);
* windows sit only on nodes in scope, and only on nodes a `Slice` around
  the current node targets (`W`).

The operations the walk performs keep `Inv` (`inv_init`, `inv_keep`,
`inv_narrow`, `inv_scanAll`). With it, a component is missing only below a
variant branch that does not fit (`comp_or_cleared`): the bindings never
point past an array.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Typing
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

section
variable (R : Sh) (v : Val)

/-- The specification table `S` under iterated Arrays `I` and sliced nodes
    `W`. -/
structure Inv (I W : List Nat) (S : SpecSt) : Prop where
  wins : ∀ j, j ∉ scopeIds I R → S.w j = none
  winW : ∀ j, S.w j ≠ none → j ∈ W
  iter : ∀ b ∈ I, b ∈ scopeIds I R
  win : ∀ j a l c, S.w j = some (a, l) → compAt S.β j R v = some c → a + l ≤ lenOf c
  beta : ∀ b ∈ I, ∀ vs, compAt S.β b R v = some (.array vs) → S.β b < vs.length

theorem inv_init : Inv R v [] [] SpecSt.init := by
  refine ⟨fun _ _ => rfl, fun j h => ?_, fun b hb => by simp at hb, fun j a l c h => ?_,
    fun b hb => by simp at hb⟩
  · exact absurd rfl h
  · simp [SpecSt.init] at h

end

section
variable {R : Sh} {v : Val} (hn : R.ids.Nodup)
include hn

/-- In scope, a component depends only on the bindings of `I`. -/
theorem comp_keep {I : List Nat} {β β' : Nat → Nat} (h : ∀ b ∈ I, β' b = β b) {j : Nat}
    (hj : j ∈ scopeIds I R) : compAt β' j R v = compAt β j R v :=
  compAt_congr β' j β R v (fun b _ hs he => h b (scope_elem hn hs he hj))

theorem inv_keep {I W : List Nat} {S S' : SpecSt} (h : Inv R v I W S) (hk : SpecKeep I S S') :
    Inv R v I W S' := by
  have hc : ∀ j ∈ scopeIds I R, compAt S'.β j R v = compAt S.β j R v :=
    fun j hj => comp_keep hn hk.2 hj
  have hsc : ∀ j, S.w j ≠ none → j ∈ scopeIds I R := by
    intro j hw
    by_cases hj : j ∈ scopeIds I R
    · exact hj
    · exact absurd (h.wins j hj) hw
  refine ⟨fun j hj => by rw [hk.1]; exact h.wins j hj, fun j hj => by rw [hk.1] at hj; exact h.winW j hj,
    h.iter, fun j a l c hw hcj => ?_, fun b hb vs hcb => ?_⟩
  · rw [hk.1] at hw
    have hj := hsc j (by simp [hw])
    rw [hc j hj] at hcj
    exact h.win j a l c hw hcj
  · rw [hc b (h.iter b hb)] at hcb
    rw [hk.2 b hb]
    exact h.beta b hb vs hcb

theorem inv_W {I W W' : List Nat} {S : SpecSt} (h : Inv R v I W S) (hW : ∀ x ∈ W, x ∈ W') :
    Inv R v I W' S :=
  ⟨h.wins, fun j hj => hW j (h.winW j hj), h.iter, h.win, h.beta⟩

theorem inv_narrow {I W : List Nat} {S : SpecSt} (h : Inv R v I W S) {j len st en : Nat}
    (hj : j ∈ scopeIds I R) (hl : (spec R v).ln S j = some len) (hst : st ≤ en) (hen : en ≤ len) :
    Inv R v I (j :: W) ((spec R v).narrow S j st en) := by
  simp only [spec] at hl ⊢
  obtain ⟨c, hc, hlen⟩ : ∃ c, compAt S.β j R v = some c ∧
      ((S.w j).map Prod.snd).getD (lenOf c) = len := by
    cases hcj : compAt S.β j R v with
    | none => simp [hcj] at hl
    | some c => simp [hcj] at hl; exact ⟨c, rfl, hl⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, h.iter, fun i a l c' hw hci => ?_, h.beta⟩
  · simp only
    rw [iteF (fun he : i = j => hi (he ▸ hj))]
    exact h.wins i hi
  · simp only at hi
    by_cases he : i = j
    · simp [he]
    · rw [iteF he] at hi; exact List.mem_cons_of_mem _ (h.winW i hi)
  · simp only at hw
    by_cases he : i = j
    · subst he
      rw [iteT rfl] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [hc] at hci; simp only [Option.some.injEq] at hci; subst hci
      unfold winStart
      cases hw0 : S.w i with
      | none => simp [hw0] at hlen ⊢; omega
      | some p =>
        obtain ⟨a0, l0⟩ := p
        simp [hw0] at hlen ⊢
        have := h.win i a0 l0 c hw0 hc
        omega
    · rw [iteF he] at hw; exact h.win i a l c' hw hci

/-- `scanArrayElement` on an Array `a` not iterated yet, at an index below
    its (window's) count: `a` joins the iterated Arrays. -/
theorem inv_elem {I W : List Nat} {S : SpecSt} (h : Inv R v I W S) {a : Nat} {k n : Nat}
    (hsa : a ∈ scopeIds I R) (hl : (spec R v).ln S a = some n) (hk : k < n)
    (hsame : a ∈ I → S.β a = winStart S.w a + k) :
    Inv R v (a :: I) W ((spec R v).elem S a k) ∧ Inv R v I W ((spec R v).elem S a k) := by
  have hβ : ∀ b, b ≠ a → ((spec R v).elem S a k).β b = S.β b := by
    intro b hb; simp only [spec]; rw [iteF hb]
  have hc : ∀ j ∈ scopeIds I R, compAt ((spec R v).elem S a k).β j R v = compAt S.β j R v := by
    intro j hj
    apply comp_keep hn _ hj
    intro b hb
    by_cases hba : b = a
    · subst hba; simp only [spec, iteT]; exact (hsame hb).symm
    · exact hβ b hba
  have hw : ((spec R v).elem S a k).w = S.w := rfl
  have hsc : ∀ j, S.w j ≠ none → j ∈ scopeIds I R := by
    intro j hwj
    by_cases hj : j ∈ scopeIds I R
    · exact hj
    · exact absurd (h.wins j hj) hwj
  have hmono : ∀ j ∈ scopeIds I R, j ∈ scopeIds (a :: I) R :=
    scopeIds_mono (fun x hx => List.mem_cons_of_mem _ hx) R
  have hwin : ∀ j a' l c, ((spec R v).elem S a k).w j = some (a', l) →
      compAt ((spec R v).elem S a k).β j R v = some c → a' + l ≤ lenOf c := by
    intro j a' l c hwj hcj
    rw [hw] at hwj
    rw [hc j (hsc j (by simp [hwj]))] at hcj
    exact h.win j a' l c hwj hcj
  have hbeta : ∀ b ∈ a :: I, ∀ vs, compAt ((spec R v).elem S a k).β b R v = some (.array vs) →
      ((spec R v).elem S a k).β b < vs.length := by
    intro b hb vs hcb
    by_cases hba : b = a
    · subst hba
      rw [hc b hsa] at hcb
      simp only [spec, iteT]
      simp only [spec, hcb, Option.map_some, Option.some.injEq] at hl
      unfold winStart
      cases hw0 : S.w b with
      | none => simp [hw0, lenOf] at hl ⊢; omega
      | some p =>
        obtain ⟨a0, l0⟩ := p
        simp [hw0] at hl ⊢
        have := h.win b a0 l0 _ hw0 hcb
        simp [lenOf] at this; omega
    · have hbI : b ∈ I := by simpa [hba] using hb
      rw [hc b (h.iter b hbI)] at hcb
      rw [hβ b hba]
      exact h.beta b hbI vs hcb
  refine ⟨⟨fun j hj => ?_, fun j hj => h.winW j hj, fun b hb => ?_, hwin, hbeta⟩,
    ⟨fun j hj => h.wins j hj, fun j hj => h.winW j hj, h.iter, hwin,
      fun b hb => hbeta b (List.mem_cons_of_mem _ hb)⟩⟩
  · exact h.wins j (fun h' => hj (hmono j h'))
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono _ hsa
    · exact hmono _ (h.iter b hb)

/-- What `lengths` checked: every Array operand has `n` elements (in its
    window). -/
theorem inv_scanAll {I W : List Nat} {S : SpecSt} (h : Inv R v I W S) {ops : List Operand}
    {n idx : Nat} (hops : ∀ o ∈ ops, o.index ∉ I ∧ o.index ∈ scopeIds I R)
    (hl : ∀ o ∈ ops, (spec R v).ln S o.index = some n) (hidx : idx < n) :
    Inv R v (ops.map (·.index) ++ I) W (scanAll (spec R v) S ops idx) ∧
      SpecKeep I S (scanAll (spec R v) S ops idx) := by
  -- process the operands one by one; `done` are the Arrays bound so far
  suffices H : ∀ (os done : List Operand) (S' : SpecSt),
      (∀ o ∈ os, o ∈ ops) → (∀ o ∈ done, o ∈ ops) →
      Inv R v (done.map (·.index) ++ I) W S' → SpecKeep I S S' →
      (∀ o ∈ done, S'.β o.index = winStart S'.w o.index + idx) →
      Inv R v ((done ++ os).map (·.index) ++ I) W (os.foldl (fun s o => (spec R v).elem s o.index idx) S') ∧
        SpecKeep I S (os.foldl (fun s o => (spec R v).elem s o.index idx) S') by
    have := H ops [] S (fun o h => h) (fun o h => by simp at h) (by simpa using h) (.refl _ _)
      (fun o h => by simp at h)
    simpa [scanAll] using this
  intro os
  induction os with
  | nil => intro done S' _ _ hi hk _; simpa using ⟨hi, hk⟩
  | cons o os ih =>
    intro done S' hos hdone hi hk hb
    have ho := hos o (by simp)
    obtain ⟨hoI, hos'⟩ := hops o ho
    have hsa : o.index ∈ scopeIds (done.map (·.index) ++ I) R :=
      scopeIds_mono (fun x hx => by simp [hx]) R _ hos'
    have hln : (spec R v).ln S' o.index = some n := by
      rw [spec_ln_keep hn hk hos']; exact hl o ho
    have hsame : o.index ∈ done.map (·.index) ++ I →
        S'.β o.index = winStart S'.w o.index + idx := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨o', ho', he⟩ := List.mem_map.mp hm
        rw [← he]; exact hb o' ho'
      · exact absurd hm hoI
    obtain ⟨h1, -⟩ := inv_elem hn hi hsa hln hidx hsame
    have hperm : ∀ x, x ∈ (done ++ [o]).map (·.index) ++ I → x ∈ o.index :: (done.map (·.index) ++ I) := by
      intro x hx
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact .inr (.inl hx)
      · exact .inl hx
      · exact .inr (.inr hx)
    have hperm' : ∀ x, x ∈ o.index :: (done.map (·.index) ++ I) → x ∈ (done ++ [o]).map (·.index) ++ I := by
      intro x hx
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with hx | hx | hx
      · exact .inl (.inr hx)
      · exact .inl (.inl hx)
      · exact .inr hx
    have h1' : Inv R v ((done ++ [o]).map (·.index) ++ I) W ((spec R v).elem S' o.index idx) := by
      refine ⟨fun j hj => h1.wins j (fun h' => hj ?_), h1.winW, fun b hb => ?_, h1.win,
        fun b hb => h1.beta b (hperm b hb)⟩
      · exact scopeIds_mono (fun x hx => hperm' x hx) R _ h'
      · exact scopeIds_mono (fun x hx => hperm' x hx) R _ (h1.iter b (hperm b hb))
    have hk' : SpecKeep I S ((spec R v).elem S' o.index idx) := by
      refine hk.trans ⟨rfl, fun b hb => ?_⟩
      simp only [spec]; rw [iteF (fun he : b = o.index => hoI (he ▸ hb))]
    have := ih (done ++ [o]) ((spec R v).elem S' o.index idx) (fun o' h' => hos o' (by simp [h']))
      (fun o' h' => by
        simp at h'
        rcases h' with h' | rfl
        · exact hdone o' h'
        · exact ho) h1' hk'
      (fun o' h' => by
        simp at h'
        simp only [spec]
        by_cases he : o'.index = o.index
        · rw [he, iteT rfl]
        · rw [iteF he]
          rcases h' with h' | rfl
          · exact hb o' h'
          · exact absurd rfl he)
    simpa using this

end

/-! ## Missing components are cleared variant branches -/

section
variable (β : Nat → Nat)

/-- Node `j`'s component of `x` (shape `s`) is missing because a variant
    branch on the way does not fit: a variant `Buffer` `i` of `s` whose
    branch `k` holds `j`, and whose bytes (`content` of its component) are
    no value `k` describes. -/
def ClearedAt (j : Nat) (s : Sh) (x : Val) : Prop :=
  ∃ i lead ks k x', SubSh (.buffer i lead ks) s ∧ (∀ k', ks ≠ [k']) ∧ k ∈ ks ∧ j ∈ k.ids ∧
    compAt β i s x = some x' ∧ ¬∃ y, Desc k y ∧ content y = content x'

/-- Binding of the Arrays above node `j`, in range. -/
def InRange (j : Nat) (s : Sh) (x : Val) : Prop :=
  ∀ a e, SubSh (.array a e) s → j ∈ e.ids → ∀ vs, compAt β a s x = some (.array vs) → β a < vs.length

theorem lift {s k : Sh} {x y : Val} (hstep : ∀ a ∈ k.ids, compAt β a s x = compAt β a k y)
    (hsub : ∀ t, SubSh t k → SubSh t s) {j : Nat} (hj : j ∈ k.ids) :
    (InRange β j s x → InRange β j k y) ∧ (ClearedAt β j k y → ClearedAt β j s x) := by
  refine ⟨fun h a e hs he vs hc => ?_, fun ⟨i, lead, ks, k', x', hs, h1, h2, h3, h4, h5⟩ => ?_⟩
  · have ha : a ∈ k.ids := hs.id_mem
    rw [← hstep a ha] at hc
    exact h a e (hsub _ hs) he vs hc
  · refine ⟨i, lead, ks, k', x', hsub _ hs, h1, h2, h3, ?_, h5⟩
    rw [hstep i hs.id_mem]; exact h4

/-- **A component is there, or a variant branch on the way does not fit**
    (with the Array bindings in range). -/
theorem comp_or_cleared {t s : Sh} (h : SubSh t s) : ∀ (x : Val), s.ids.Nodup → Desc s x →
    InRange β t.id s x → (∃ c, compAt β t.id s x = some c) ∨ ClearedAt β t.id s x := by
  induction h with
  | refl s => intro x _ _ _; exact .inl ⟨x, compAt_self β s x⟩
  | @buffer i lead ks k t hk hs ih =>
    intro x hn hd hr
    have htk : t.id ∈ k.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hnk : k.ids.Nodup := nodup_of_mem hn.2 hk
    have hne : ∀ a ∈ k.ids, i ≠ a := fun a ha he => hn.1 (he ▸ mem_idsAll.mpr ⟨k, hk, ha⟩)
    have hsub : ∀ t', SubSh t' k → SubSh t' (.buffer i lead ks) := fun t' h' => .buffer hk h'
    by_cases h1 : ∃ k', ks = [k']
    · obtain ⟨k', rfl⟩ := h1
      simp only [List.mem_singleton] at hk; subst hk
      cases x with
      | call pre args =>
        have hstep : ∀ a ∈ k.ids, compAt β a (.buffer i lead [k]) (.call pre args) =
            compAt β a k (paramsVal k args) := by
          intro a ha; rw [compAt_buffer1, iteF (hne a ha)]; rfl
        have hdk : Desc k (paramsVal k args) := by
          cases k with
          | word j =>
            rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
            · simp [Desc] at hd
            · cases a <;> simp [Desc] at hd
              simp [paramsVal, Desc, hd.2]
            · simp [Desc] at hd
          | tuple j ks' => rw [Desc] at hd; simp only [paramsVal]; rw [Desc]; exact hd.2
          | _ => simp [Desc] at hd
        have hl := lift β hstep hsub htk
        rcases ih _ hnk hdk (hl.1 hr) with ⟨c, hc⟩ | hc
        · exact .inl ⟨c, by rw [hstep _ htk]; exact hc⟩
        · exact .inr (hl.2 hc)
      | _ => cases k <;> simp [Desc] at hd
    · have hv : ∀ k', ks ≠ [k'] := fun k' h' => h1 ⟨k', h'⟩
      have hfind : ∀ a ∈ k.ids, compAt β a (.buffer i lead ks) x = varStep β a k (content x) := by
        intro a ha
        rw [compAt_bufferV β _ _ _ ks hv, iteF (hne a ha), compV_find β _ ks k _ hn.2 hk ha]
      by_cases hfit : ∃ y, Desc k y ∧ content y = content x
      · have hstep : ∀ a ∈ k.ids, compAt β a (.buffer i lead ks) x =
            compAt β a k (Classical.choose hfit) := by
          intro a ha; rw [hfind a ha]; unfold varStep; rw [dif_pos hfit]
        have hl := lift β hstep hsub htk
        rcases ih _ hnk (Classical.choose_spec hfit).1 (hl.1 hr) with ⟨c, hc⟩ | hc
        · exact .inl ⟨c, by rw [hstep _ htk]; exact hc⟩
        · exact .inr (hl.2 hc)
      · exact .inr ⟨i, lead, ks, k, x, .refl _, hv, hk, htk, compAt_self β (.buffer i lead ks) x, hfit⟩
  | @tuple i ks k t hk hs ih =>
    intro x hn hd hr
    have htk : t.id ∈ k.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hnk : k.ids.Nodup := nodup_of_mem hn.2 hk
    have hne : ∀ a ∈ k.ids, i ≠ a := fun a ha he => hn.1 (he ▸ mem_idsAll.mpr ⟨k, hk, ha⟩)
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.mp hk
    cases x with
    | tuple vs =>
      rw [Desc] at hd
      obtain ⟨y, hy⟩ : ∃ y, vs[n]? = some y := by
        have hlen : vs.length = ks.length := by
          have := hd.2
          clear hn hd hr ih hs hk hn' hne
          induction ks generalizing vs with
          | nil => cases vs <;> simp_all [DescL]
          | cons k0 ks ih => cases vs <;> simp_all [DescL]
        have : n < ks.length := (List.getElem?_eq_some_iff.mp hn').1
        exact ⟨vs[n], List.getElem?_eq_getElem (by omega)⟩
      have hstep : ∀ a ∈ k.ids, compAt β a (.tuple i ks) (.tuple vs) = compAt β a k y := by
        intro a ha
        rw [compAt_tuple, iteF (hne a ha)]; simp only
        rw [compL_pos β _ ks vs n k hn.2 hn' ha, hy]; rfl
      have hl := lift β hstep (fun t' h' => .tuple hk h') htk
      rcases ih _ hnk (descL_get hd.2 hn' hy) (hl.1 hr) with ⟨c, hc⟩ | hc
      · exact .inl ⟨c, by rw [hstep _ htk]; exact hc⟩
      · exact .inr (hl.2 hc)
    | _ => simp [Desc] at hd
  | @array i e t hs ih =>
    intro x hn hd hr
    have hte : t.id ∈ e.ids := hs.id_mem
    simp only [Sh.ids, List.nodup_cons] at hn
    have hne : ∀ a ∈ e.ids, i ≠ a := fun a ha he => hn.1 (he ▸ ha)
    cases x with
    | array vs =>
      rw [Desc] at hd
      have hlt := hr i e (.refl _) hte vs (compAt_self β (.array i e) (.array vs))
      have hy : vs[β i]? = some vs[β i] := List.getElem?_eq_getElem hlt
      have hstep : ∀ a ∈ e.ids, compAt β a (.array i e) (.array vs) = compAt β a e vs[β i] := by
        intro a ha
        rw [compAt_array, iteF (hne a ha)]; simp only; rw [hy]; rfl
      have hl := lift β hstep (fun t' h' => .array h') hte
      rcases ih _ hn.2 (descAll_get hd hy) (hl.1 hr) with ⟨c, hc⟩ | hc
      · exact .inl ⟨c, by rw [hstep _ hte]; exact hc⟩
      · exact .inr (hl.2 hc)
    | _ => simp [Desc] at hd

end

end Typing
