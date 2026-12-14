import DecoderFaithfulness.Main

/-!
# `Integrity._shapes` ⇒ the decoder's hypotheses

Transcribed from `contracts/evaluator-next/Integrity.sol`
(`_shapes`, `_isBFS`; branch `contracts-v3-next`, commit cad7518b). `shapesOK`
is true exactly when `_shapes` does not revert.

`integrity_wf`: for every flat shape array `Integrity` accepts, the tree
`Packer` lays out from it (`build`: the children of node `i` are the later
nodes whose parent is `i`, in order) is a `Buffer`, is well-formed (`WF`),
and has distinct slot indices. These are the shape hypotheses of `scan_iff`,
`scan_locations` and `scanElement_good`, so those theorems hold for every
shape the contract accepts.

Deviations: `_shapes` also bounds the number of `Array`s (256, for its
bitmask) and the node count (`2^16`); neither matters here and both are
left out (a stronger `shapesOK` would only weaken nothing: the theorem
assumes less).
-/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

inductive Enc where
  | word | buffer | array | tuple
  deriving DecidableEq, Repr, Inhabited

/-- An entry of `Condition.shapes` (`PackTypes.Shape`). -/
structure FNode where
  enc : Enc
  parent : Nat
  lead : Nat
  deriving Inhabited

section
variable (ns : Array FNode)

def par (j : Nat) : Nat := ns[j]!.parent
def enc' (j : Nat) : Enc := ns[j]!.enc

/-- The children of node `i`: later nodes whose parent is `i`, in order. -/
def kids (i : Nat) : List Nat :=
  (List.range ns.size).filter (fun j => decide (i < j ∧ par ns j = i))

/-- `children[i]` in `_shapes`: nodes `1..n-1` whose parent is `i`. -/
def childCount (i : Nat) : Nat :=
  ((List.range ns.size).filter (fun j => decide (1 ≤ j ∧ par ns j = i))).length

/-- `_isBFS` for every node after the root. -/
def bfsOK : Prop :=
  ∀ i, 1 ≤ i → i < ns.size → par ns i < i ∧ (i = 1 ∨ par ns (i - 1) ≤ par ns i)

/-- The per-node check of `_shapes`. -/
def nodeOK (i : Nat) : Prop :=
  let e := enc' ns i
  let n := childCount ns i
  (e ≠ .word ∨ n = 0) ∧ (e ≠ .tuple ∨ n > 0) ∧ (e ≠ .array ∨ n = 1) ∧
  (if i = 0 then e = .buffer
   else enc' ns (par ns i) ≠ .buffer ∨
     (if childCount ns (par ns i) = 1 then e = .tuple ∨ e = .word
      else e = .buffer ∧ n ≤ 1))

/-- `_shapes` does not revert (up to the deviations above). -/
def shapesOK : Prop := ns.size ≠ 0 ∧ bfsOK ns ∧ ∀ i < ns.size, nodeOK ns i

instance : Decidable (bfsOK ns) :=
  decidable_of_iff (∀ i < ns.size, 1 ≤ i → par ns i < i ∧ (i = 1 ∨ par ns (i - 1) ≤ par ns i))
    ⟨fun h i h1 hi => h i hi h1, fun h i hi h1 => h i h1 hi⟩

instance (i : Nat) : Decidable (nodeOK ns i) := by unfold nodeOK; infer_instance

instance : Decidable (shapesOK ns) := by unfold shapesOK; infer_instance

theorem mem_kids {i j : Nat} : j ∈ kids ns i ↔ j < ns.size ∧ i < j ∧ par ns j = i := by
  simp [kids]

/-- The tree `Packer` lays out. -/
def build (i : Nat) : Sh :=
  match enc' ns i with
  | .word => .word i
  | .buffer => .buffer i ns[i]!.lead ((kids ns i).attach.map fun ⟨j, _⟩ => build j)
  | .tuple => .tuple i ((kids ns i).attach.map fun ⟨j, _⟩ => build j)
  | .array =>
    match h : kids ns i with
    | j :: _ => .array i (build j)
    | [] => .array i (.word i)
termination_by ns.size - i
decreasing_by
  all_goals first
    | (have := (mem_kids ns).mp ‹_ ∈ kids ns i›; omega)
    | (have := (mem_kids ns).mp (h ▸ List.mem_cons_self); omega)

/-! ## Unfolding `build` -/

theorem build_eq (i : Nat) : build ns i =
    match enc' ns i with
    | .word => .word i
    | .buffer => .buffer i ns[i]!.lead ((kids ns i).map (build ns))
    | .tuple => .tuple i ((kids ns i).map (build ns))
    | .array =>
      match kids ns i with
      | j :: _ => .array i (build ns j)
      | [] => .array i (.word i) := by
  rw [build]
  cases enc' ns i
  · rfl
  · simp only [List.attach_map_val]
  · simp only; split <;> simp_all
  · simp only [List.attach_map_val]

theorem isBuffer_build (i : Nat) : (build ns i).isBuffer = true ↔ enc' ns i = .buffer := by
  rw [build_eq]
  cases h : enc' ns i
  · simp [Sh.isBuffer]
  · simp [Sh.isBuffer]
  · simp only; split <;> simp [Sh.isBuffer]
  · simp [Sh.isBuffer]

theorem isParams_build (i : Nat) :
    (build ns i).isParams = true ↔ enc' ns i = .tuple ∨ enc' ns i = .word := by
  rw [build_eq]
  cases h : enc' ns i
  · simp [Sh.isParams]
  · simp [Sh.isParams]
  · simp only; split <;> simp [Sh.isParams]
  · simp [Sh.isParams]

/-! ## Children -/

theorem kids_eq (hb : bfsOK ns) (i : Nat) :
    kids ns i = (List.range ns.size).filter (fun j => decide (1 ≤ j ∧ par ns j = i)) := by
  unfold kids
  apply List.filter_congr
  intro j hj
  simp only [List.mem_range] at hj
  by_cases h1 : 1 ≤ j
  · have := (hb j h1 hj).1
    by_cases h2 : par ns j = i
    · simp [h2]; omega
    · simp [h2]
  · have : j = 0 := by omega
    subst this; simp

theorem kids_length (hb : bfsOK ns) (i : Nat) : (kids ns i).length = childCount ns i := by
  rw [kids_eq ns hb]; rfl

theorem kids_nodup (i : Nat) : (kids ns i).Nodup :=
  (List.nodup_range).filter _

theorem kids_one {i : Nat} (hb : bfsOK ns) (h : childCount ns i = 1) : ∃ j, kids ns i = [j] := by
  have := kids_length ns hb i
  rw [h] at this
  match hk : kids ns i, this with
  | [j], _ => exact ⟨j, rfl⟩

/-- What `nodeOK` says about a child `j` of a `Buffer` node `i`. -/
theorem child_of_buffer {i j : Nat} (hok : shapesOK ns) (hj : j ∈ kids ns i)
    (hi : enc' ns i = .buffer) :
    (childCount ns i = 1 → enc' ns j = .tuple ∨ enc' ns j = .word) ∧
    (childCount ns i ≠ 1 → enc' ns j = .buffer) := by
  obtain ⟨hjn, hij, hpj⟩ := (mem_kids ns).mp hj
  have hn := (hok.2.2 j hjn)
  simp only [nodeOK] at hn
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ite_false, hpj, hi] at hn
  obtain ⟨_, _, _, hn⟩ := hn
  simp only [ne_eq, not_true_eq_false, false_or] at hn
  constructor
  · intro h1; simp only [h1, ite_true] at hn; exact hn
  · intro h1; simp only [h1, ite_false] at hn; exact hn.1

/-! ## Well-formed -/

theorem wfAll_of : (ks : List Sh) → (∀ k ∈ ks, k.WF) → WFAll ks
  | [], _ => by simp [WFAll]
  | k :: ks, h => by
    simp only [WFAll]
    exact ⟨h k (by simp), wfAll_of ks (fun x hx => h x (by simp [hx]))⟩

theorem build_wf (hok : shapesOK ns) (i : Nat) (hi : i < ns.size) : (build ns i).WF := by
  have hn := hok.2.2 i hi
  simp only [nodeOK] at hn
  obtain ⟨hw, ht, ha, _⟩ := hn
  rw [build_eq]
  cases he : enc' ns i
  · simp [Sh.WF]
  · -- Buffer
    simp only
    have hall : ∀ k ∈ (kids ns i).map (build ns), k.WF := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have := (mem_kids ns).mp hj
      exact build_wf hok j this.1
    by_cases h1 : childCount ns i = 1
    · obtain ⟨j, hj⟩ := kids_one ns hok.2.1 h1
      have hjm : j ∈ kids ns i := by rw [hj]; simp
      have hc := (child_of_buffer ns hok hjm he).1 h1
      rw [hj]
      simp only [List.map_cons, List.map_nil, Sh.WF]
      refine ⟨(isParams_build ns j).mpr hc, ?_⟩
      have := (mem_kids ns).mp hjm
      exact build_wf hok j this.1
    · have hbuf : ∀ k ∈ (kids ns i).map (build ns), k.isBuffer = true := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
        exact (isBuffer_build ns j).mpr ((child_of_buffer ns hok hj he).2 h1)
      have hlen : ((kids ns i).map (build ns)).length ≠ 1 := by
        rw [List.length_map, kids_length ns hok.2.1]; exact h1
      revert hall hbuf hlen
      generalize (kids ns i).map (build ns) = ks
      intro hall hbuf hlen
      match ks, hlen with
      | [], _ => simp [Sh.WF, WFAll]
      | k1 :: k2 :: ks, _ =>
        simp only [Sh.WF]
        exact ⟨hbuf, wfAll_of _ hall⟩
  · -- Array
    simp only [he, ne_eq, not_true_eq_false, false_or] at ha
    obtain ⟨j, hj⟩ := kids_one ns hok.2.1 ha
    simp only [hj, Sh.WF]
    have := (mem_kids ns).mp (show j ∈ kids ns i by rw [hj]; simp)
    exact build_wf hok j this.1
  · -- Tuple
    simp only [he, ne_eq, not_true_eq_false, false_or] at ht
    simp only [Sh.WF]
    refine ⟨?_, wfAll_of _ ?_⟩
    · intro h
      have := congrArg List.length h
      rw [List.length_map, kids_length ns hok.2.1] at this
      simp at this; omega
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have := (mem_kids ns).mp hj
      exact build_wf hok j this.1
termination_by ns.size - i
decreasing_by all_goals omega

/-! ## Distinct slot indices -/

def up (x : Nat) : Nat := if x = 0 then 0 else par ns x

def upN : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => up ns (upN m x)

theorem up_le (hb : bfsOK ns) (x : Nat) : up ns x ≤ x := by
  unfold up
  split
  · omega
  · by_cases hx : x < ns.size
    · have := (hb x (by omega) hx).1; omega
    · simp only [par]
      rw [getElem!_neg ns x hx]
      exact Nat.zero_le x

theorem upN_le (hb : bfsOK ns) : (m x : Nat) → upN ns m x ≤ x
  | 0, x => by simp [upN]
  | m + 1, x => by
    simp only [upN]
    exact Nat.le_trans (up_le ns hb _) (upN_le hb m x)

theorem upN_add : (a d x : Nat) → upN ns (a + d) x = upN ns d (upN ns a x)
  | a, 0, x => by simp [upN]
  | a, d + 1, x => by
    rw [← Nat.add_assoc]; simp only [upN]; rw [upN_add a d x]

theorem upN_succ' : (d x : Nat) → upN ns (d + 1) x = upN ns d (up ns x)
  | 0, x => by simp [upN]
  | d + 1, x => by
    show up ns (upN ns (d + 1) x) = up ns (upN ns d (up ns x))
    rw [upN_succ' d x]

/-- Every slot index in the subtree of `i` is `i` or below it. -/
theorem ids_anc (hb : bfsOK ns) (i : Nat) :
    ∀ x ∈ (build ns i).ids, i ≤ x ∧ ∃ m, upN ns m x = i := by
  rw [build_eq]
  have hsub : ∀ x ∈ idsAll ((kids ns i).map (build ns)), i < x ∧ ∃ m, upN ns m x = i := by
    intro x hx
    have : ∀ ks : List Nat, (∀ j ∈ ks, j ∈ kids ns i) →
        x ∈ idsAll (ks.map (build ns)) → i < x ∧ ∃ m, upN ns m x = i := by
      intro ks
      induction ks with
      | nil => simp [idsAll]
      | cons j ks ih =>
        intro hks hx
        simp only [List.map_cons, idsAll, List.mem_append] at hx
        rcases hx with hx | hx
        · have hj := (mem_kids ns).mp (hks j (by simp))
          obtain ⟨hle, m, hm⟩ := ids_anc hb j x hx
          refine ⟨by omega, m + 1, ?_⟩
          simp only [upN, hm, up]
          rw [if_neg (by omega)]; exact hj.2.2
        · exact ih (fun j hj => hks j (by simp [hj])) hx
    exact this (kids ns i) (fun j hj => hj) hx
  cases he : enc' ns i
  · intro x hx; simp [Sh.ids] at hx; subst hx; exact ⟨Nat.le_refl _, 0, rfl⟩
  · intro x hx
    simp only [Sh.ids, List.mem_cons] at hx
    rcases hx with hx | hx
    · subst hx; exact ⟨Nat.le_refl _, 0, rfl⟩
    · have := hsub x hx; exact ⟨by omega, this.2⟩
  · simp only
    split
    · next j _ h =>
      intro x hx
      simp only [Sh.ids, List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx; exact ⟨Nat.le_refl _, 0, rfl⟩
      · have hj := (mem_kids ns).mp (show j ∈ kids ns i by rw [h]; simp)
        obtain ⟨hle, m, hm⟩ := ids_anc hb j x hx
        refine ⟨by omega, m + 1, ?_⟩
        simp only [upN, hm, up]
        rw [if_neg (by omega)]; exact hj.2.2
    · intro x hx
      have : x = i := by simp [Sh.ids] at hx; omega
      subst this; exact ⟨Nat.le_refl _, 0, rfl⟩
  · intro x hx
    simp only [Sh.ids, List.mem_cons] at hx
    rcases hx with hx | hx
    · subst hx; exact ⟨Nat.le_refl _, 0, rfl⟩
    · have := hsub x hx; exact ⟨by omega, this.2⟩
termination_by ns.size - i
decreasing_by all_goals (simp_wf; omega)

/-- Subtrees of two different children of `i` share no slot index. -/
theorem kids_disjoint (hb : bfsOK ns) {i j1 j2 x : Nat} (h1 : j1 ∈ kids ns i)
    (h2 : j2 ∈ kids ns i) (hne : j1 ≠ j2) (hx1 : x ∈ (build ns j1).ids)
    (hx2 : x ∈ (build ns j2).ids) : False := by
  obtain ⟨_, a, ha⟩ := ids_anc ns hb j1 x hx1
  obtain ⟨_, b, hb'⟩ := ids_anc ns hb j2 x hx2
  have k1 := (mem_kids ns).mp h1
  have k2 := (mem_kids ns).mp h2
  -- the one higher up is an ancestor of the other, so at most `i`
  have key : ∀ (c1 c2 : Nat) (a b : Nat), upN ns a x = c1 → upN ns b x = c2 → a < b →
      i < c2 → up ns c1 = i → False := by
    intro c1 c2 a b ha hb2 hab hc2 hup
    have : upN ns b x = upN ns (b - a - 1) (up ns c1) := by
      rw [← ha, ← upN_succ', ← upN_add]; congr 1; omega
    rw [hup, hb2] at this
    have := upN_le ns hb (b - a - 1) i
    omega
  have up1 : up ns j1 = i := by simp only [up]; rw [if_neg (by omega)]; exact k1.2.2
  have up2 : up ns j2 = i := by simp only [up]; rw [if_neg (by omega)]; exact k2.2.2
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact key j1 j2 a b ha hb' hab k2.2.1 up1
  · subst hab; exact hne (ha.symm.trans hb')
  · exact key j2 j1 b a hb' ha hab k1.2.1 up2

theorem idsAll_map_nodup (hb : bfsOK ns) (i : Nat) :
    (ks : List Nat) → ks.Nodup → (∀ j ∈ ks, j ∈ kids ns i) →
    (∀ j ∈ ks, (build ns j).ids.Nodup) → (idsAll (ks.map (build ns))).Nodup
  | [], _, _, _ => by simp [idsAll]
  | j :: ks, hn, hk, hids => by
    simp only [List.map_cons, idsAll]
    rw [List.nodup_append]
    have hn' := List.nodup_cons.mp hn
    refine ⟨hids j (by simp),
      idsAll_map_nodup hb i ks hn'.2 (fun j hj => hk j (by simp [hj]))
        (fun j hj => hids j (by simp [hj])), ?_⟩
    intro x hx y hy hxy
    subst hxy
    -- `x` lies in the subtree of some other child `j'`
    have : ∀ ks' : List Nat, (∀ j' ∈ ks', j' ∈ kids ns i ∧ j' ≠ j) →
        x ∈ idsAll (ks'.map (build ns)) → False := by
      intro ks'
      induction ks' with
      | nil => simp [idsAll]
      | cons j' ks' ih =>
        intro hk' hx'
        simp only [List.map_cons, idsAll, List.mem_append] at hx'
        rcases hx' with hx' | hx'
        · have := hk' j' (by simp)
          exact kids_disjoint ns hb (hk j (by simp)) this.1 (Ne.symm this.2) hx hx'
        · exact ih (fun j'' hj'' => hk' j'' (by simp [hj''])) hx'
    exact this ks (fun j' hj' => ⟨hk j' (by simp [hj']), fun e => hn'.1 (e ▸ hj')⟩) hy

theorem build_nodup (hok : shapesOK ns) (i : Nat) (hi : i < ns.size) :
    (build ns i).ids.Nodup := by
  have hb := hok.2.1
  have hall : ∀ j ∈ kids ns i, (build ns j).ids.Nodup := by
    intro j hj
    have := (mem_kids ns).mp hj
    exact build_nodup hok j this.1
  have hsub : ∀ x ∈ idsAll ((kids ns i).map (build ns)), i < x := by
    intro x hx
    have : ∀ ks : List Nat, (∀ j ∈ ks, j ∈ kids ns i) →
        x ∈ idsAll (ks.map (build ns)) → i < x := by
      intro ks
      induction ks with
      | nil => simp [idsAll]
      | cons j ks ih =>
        intro hks hx
        simp only [List.map_cons, idsAll, List.mem_append] at hx
        rcases hx with hx | hx
        · have hj := (mem_kids ns).mp (hks j (by simp))
          have := (ids_anc ns hb j x hx).1; omega
        · exact ih (fun j hj => hks j (by simp [hj])) hx
    exact this (kids ns i) (fun j hj => hj) hx
  have hnd := idsAll_map_nodup ns hb i (kids ns i) (kids_nodup ns i) (fun j hj => hj) hall
  rw [build_eq]
  cases he : enc' ns i
  · simp [Sh.ids]
  · simp only [Sh.ids]
    exact List.nodup_cons.mpr ⟨fun h => by have := hsub i h; omega, hnd⟩
  · simp only
    split
    · next j _ h =>
      simp only [Sh.ids]
      have hj := (mem_kids ns).mp (show j ∈ kids ns i by rw [h]; simp)
      refine List.nodup_cons.mpr ⟨fun hm => ?_, hall j (by rw [h]; simp)⟩
      have := (ids_anc ns hb j i hm).1; omega
    · next h =>
      have hn := hok.2.2 i hi
      simp only [nodeOK, he, ne_eq, not_true_eq_false, false_or, reduceCtorEq, not_false_eq_true,
        true_or, true_and] at hn
      have := kids_length ns hb i
      rw [h] at this; simp at this; omega
  · simp only [Sh.ids]
    exact List.nodup_cons.mpr ⟨fun h => by have := hsub i h; omega, hnd⟩
termination_by ns.size - i
decreasing_by all_goals (simp_wf; omega)

/-- **Integrity ⇒ the decoder's hypotheses.** Every flat shape array
    `Integrity` accepts lays out a tree that is a `Buffer`, well-formed, and
    has distinct slot indices. -/
theorem integrity_wf (hok : shapesOK ns) :
    (build ns 0).isBuffer = true ∧ (build ns 0).WF ∧ (build ns 0).ids.Nodup := by
  have h0 : 0 < ns.size := by have := hok.1; omega
  have hn := hok.2.2 0 h0
  simp only [nodeOK, ite_true] at hn
  exact ⟨(isBuffer_build ns 0).mpr hn.2.2.2, build_wf ns hok 0 h0, build_nodup ns hok 0 h0⟩

end

end DecoderFaithfulness.Scan

/-! ## For every shape the contract accepts -/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

/-- **Strict reading, end to end.** For every flat shape array `Integrity`
    accepts, `AbiScanner.scan` accepts calldata if and only if it is the
    content of a value the shape describes (for a function call: the
    selector, then exactly the standard ABI encoding of the arguments). -/
theorem strict_reading (ns : Array FNode) (hok : shapesOK ns) (cd : Bytes)
    (hcd : cd.length < 2 ^ 200) :
    (scan cd (build ns 0)).1 = true ↔ ∃ v, Desc (build ns 0) v ∧ content v = cd := by
  obtain ⟨hb, hw, hn⟩ := integrity_wf ns hok
  exact scan_iff cd hcd _ hb hw hn

/-- **Faithful reading, end to end.** For every flat shape array `Integrity`
    accepts and every value it describes, on that value's calldata every
    location slot reads exactly the bytes the ABI spec assigns to its
    component. -/
theorem faithful_reading (ns : Array FNode) (hok : shapesOK ns) (cd : Bytes)
    (hcd : cd.length < 2 ^ 200) (v : Val) (hd : Desc (build ns 0) v) (hc : content v = cd) :
    (scan cd (build ns 0)).1 = true ∧ ReadsB cd (scan cd (build ns 0)).2 (build ns 0) v := by
  obtain ⟨hb, hw, hn⟩ := integrity_wf ns hok
  exact scan_reads cd hcd _ v hb hw hn hd hc

end DecoderFaithfulness.Scan
