import DecoderFaithfulness.Main

/-!
# `AbiScanner`: transcription, and the full scan it agrees with

Transcribed from `contracts/evaluator-next` (branch `contracts-v3-next`,
commit cad7518b): `AbiScanner.sol` → `scanCap` (`scan`), `walkD`
(`_walkDynamic`, with `_bytes`, `_tuple`, `_array`), `walkI`
(`_walkInline`), `bufferC` (`_buffer`), `clearC` (`_clear`), `scanElementC`
(`scanArrayElement`).

`cap j` says whether shape `j` carries the `IS_CAPTURED` flag; the model's
`Sh.anyCap` / `kidsCap` stand for `hasAnyCapture` / `hasInnerCapture`, so
they assume `HAS_CAPTURED_DESCENDANT` is what its name says.
`ConditionPacking` proves that of the flags `Packer` writes.

The contract records only captured shapes, does not walk a subtree without
captures if nothing in it can make the calldata invalid (inline fields,
variant branches), and reads words and slices without bounds checks.
`Scanner.lean`'s `scan` does none of that: it records every shape and reads
within its region. The theorems below prove the two the same where it
matters:

* `scanCap_accepts`: both accept the same calldata, for every `cap`;
* `scanCap_slot`: when they accept, a captured shape's slot is the same;
* `scanElementC_slot`: so it is after an element scan (`Some` / `Every`).

Each `wordAt` is modelled as the 32 bytes at its position, wherever the
region ends. Equality with the bounded read holds only inside the region, so
the proof covers that every word the contract loads unchecked is in bounds.
-/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

/-! ## Transcription -/

/-- `Shape.hasAnyCapture`. -/
def Sh.anyCap (cap : Nat → Bool) (s : Sh) : Bool := s.ids.any cap

/-- `hasInnerCapture` of a node with children `ks`. -/
def kidsCap (cap : Nat → Bool) (ks : List Sh) : Bool := (idsAll ks).any cap

/-- `if (shape.hasSelfCapture()) location.mstore(..)`. -/
def Loc.setC (T : Loc) (cap : Nat → Bool) (i : Nat) (s : Slot) : Loc :=
  if cap i then T.set i s else T

/-- `UncheckedCalldata.wordAt`, at an absolute position. -/
def wordAt (cd : Bytes) (p : Nat) : Nat := rd cd p 32

/-- `Shape.headSize`. -/
def Sh.headBytes (s : Sh) : Nat := s.headWords * 32

section
variable (cap : Nat → Bool)

mutual
  /-- `_walkInline`, on an inline shape of exactly `headBytes` at `off`. -/
  def walkI : Sh → (off : Nat) → Loc → Loc
    | .tuple i ks, off, T =>
      let T1 := T.setC cap i (.plain off (sumHead ks * 32))
      if kidsCap cap ks then fieldsI ks off 0 T1 else T1
    | s, off, T => T.setC cap s.id (.plain off s.headBytes)
  /-- The loop of `_walkInline`, from the field at `start`. -/
  def fieldsI : List Sh → (off start : Nat) → Loc → Loc
    | [], _, _, T => T
    | k :: ks, off, start, T =>
      fieldsI ks off (start + k.headBytes) (if k.anyCap cap then walkI k (off + start) T else T)
end

mutual
  /-- `_clear`. -/
  def clearC : Sh → Loc → Loc
    | .word i, T => T.setC cap i .unset
    | .buffer i _ ks, T | .tuple i ks, T =>
      if kidsCap cap ks then clearCAll ks (T.setC cap i .unset) else T.setC cap i .unset
    | .array i e, T =>
      if e.anyCap cap then clearC e (T.setC cap i .unset) else T.setC cap i .unset
  def clearCAll : List Sh → Loc → Loc
    | [], T => T
    | k :: ks, T => clearCAll ks (if k.anyCap cap then clearC k T else T)
end

mutual
  /-- `_walkDynamic`, with `_bytes`, `_tuple` and `_array` inlined. An
      inline `Word` never gets here. -/
  def walkD (cd : Bytes) : Sh → (off len : Nat) → Loc → Nat × Loc
    | .word _, _, _, T => (0, T)
    | .buffer i lead ks, off, len, T =>
      if len < 32 then (0, T) else
      let length := wordAt cd off
      let bodyOff := off + 32
      let bodyLen := len - 32
      if length > bodyLen then (0, T) else
      let padded := (length + 31) &&& notU31
      if padded > bodyLen || rd cd (bodyOff + length) (padded - length) != 0 then (0, T) else
      let r := bufferC cd (.buffer i lead ks) bodyOff length T
      (if r.1 then 32 + padded else 0, r.2)
    | .tuple i ks, off, len, T =>
      let tail := sumHead ks * 32
      if tail > len then (0, T) else
      match fieldsC cd ks off len 0 tail T with
      | (none, T1) => (0, T1)
      | (some t, T1) => (t, T1.setC cap i (.plain off t))
    | .array i e, off, len, T =>
      if len < 32 then (0, T) else
      let count := wordAt cd off
      let bodyOff := off + 32
      let bodyLen := len - 32
      let inlineSize := e.inlineSize
      let slotSize := if inlineSize > 0 then inlineSize else 32
      if count > bodyLen / slotSize then (0, T) else
      let r : Option Nat × Loc :=
        if inlineSize = 0 then elemsC cd e bodyOff bodyLen count 0 (count * slotSize) T
        else (some (count * slotSize), T)
      match r with
      | (none, T1) => (0, T1)
      | (some t, T1) => (32 + t, T1.setC cap i (.arr off (32 + t) count))
  termination_by s => (sizeOf s, 5)

  /-- The loop of `_tuple`, from the field whose head is at `head`. -/
  def fieldsC (cd : Bytes) : List Sh → (off len head tail : Nat) → Loc → Option Nat × Loc
    | [], _, _, _, tail, T => (some tail, T)
    | k :: ks, off, len, head, tail, T =>
      let inlineSize := k.inlineSize
      if inlineSize > 0 then
        fieldsC cd ks off len (head + inlineSize) tail
          (if k.anyCap cap then walkI cap k (off + head) T else T)
      else if wordAt cd (off + head) != tail then (none, T) else
        let r := walkD cd k (off + tail) (len - tail) T
        if r.1 = 0 then (none, r.2) else fieldsC cd ks off len (head + 32) (tail + r.1) r.2
  termination_by ks => (sizeOf ks, 3)

  /-- The dynamic-element loop of `_array`: `n` elements left, from `i`. -/
  def elemsC (cd : Bytes) (e : Sh) : (off len n i tail : Nat) → Loc → Option Nat × Loc
    | _, _, 0, _, t, T => (some t, T)
    | off, len, n + 1, i, t, T =>
      if wordAt cd (off + i * 32) != t then (none, T) else
      let r := walkD cd e (off + t) (len - t) T
      if r.1 = 0 then (none, r.2) else elemsC cd e off len n (i + 1) (t + r.1) r.2
  termination_by _ _ n => (sizeOf e, n + 7)

  /-- `_buffer`, on a `Buffer` node and its exact data `(off, len)`. -/
  def bufferC (cd : Bytes) : Sh → (off len : Nat) → Loc → Bool × Loc
    | .buffer i lead [k], off, len, T =>
      if lead ≥ len then (false, T) else
      let inlineSize := k.inlineSize
      if inlineSize > 0 then
        if len - lead != inlineSize then (false, T) else
        (true, (if k.anyCap cap then walkI cap k (off + lead) T else T).setC cap i (.plain off len))
      else
        let r := walkD cd k (off + lead) (len - lead) T
        if r.1 != len - lead then (false, r.2) else (true, r.2.setC cap i (.plain off len))
    | .buffer i _ ks, off, len, T =>
      (true, (variantsC cd ks off len T).setC cap i (.plain off len))
    | _, _, _, T => (false, T)
  termination_by s => (sizeOf s, 4)

  /-- The variant loop of `_buffer`. -/
  def variantsC (cd : Bytes) : List Sh → (off len : Nat) → Loc → Loc
    | [], _, _, T => T
    | k :: ks, off, len, T =>
      variantsC cd ks off len
        (if k.anyCap cap then
          let r := bufferC cd k off len T
          if r.1 then r.2 else clearC cap k r.2
        else T)
  termination_by ks => (sizeOf ks, 3)
end

/-- `AbiScanner.scan`. -/
def scanCap (cd : Bytes) (root : Sh) : Bool × Loc := bufferC cap cd root 0 cd.length Loc.empty

/-- `AbiScanner.scanArrayElement`, for an `Array` whose slot has the region
    `(off, len)` and the active range from `start`. -/
def scanElementC (cd : Bytes) (e : Sh) (off len start idx : Nat) (T : Loc) : Loc :=
  if e.anyCap cap then
    let index := start + idx
    let bodyOff := off + 32
    let bodyLen := len - 32
    let inlineSize := e.inlineSize
    if inlineSize > 0 then walkI cap e (bodyOff + index * inlineSize) T
    else
      let s := wordAt cd (bodyOff + index * 32)
      (walkD cap cd e (bodyOff + s) (bodyLen - s) T).2
  else T

end

/-! ## Frames -/

theorem setC_frame (cap : Nat → Bool) (T : Loc) (i : Nat) (s : Slot) (ids : List Nat) :
    Out (i :: ids) T (T.setC cap i s) := by
  intro j hj; unfold Loc.setC; split
  · simp only [List.mem_cons, not_or] at hj; simp [hj.1]
  · rfl

section
variable (cap : Nat → Bool)

mutual
  theorem walkI_frame : (s : Sh) → (off : Nat) → (T : Loc) → Out s.ids T (walkI cap s off T)
    | .word i, off, T => by unfold walkI; exact setC_frame cap T i _ []
    | .buffer i _ ks, off, T => by unfold walkI; exact setC_frame cap T i _ _
    | .array i e, off, T => by unfold walkI; exact setC_frame cap T i _ _
    | .tuple i ks, off, T => by
      unfold walkI
      simp only [Sh.ids]
      split
      · exact (setC_frame cap T i _ _).trans
          ((fieldsI_frame ks off 0 _).mono (fun j h => List.mem_cons_of_mem _ h))
      · exact setC_frame cap T i _ _
  theorem fieldsI_frame : (ks : List Sh) → (off start : Nat) → (T : Loc) →
      Out (idsAll ks) T (fieldsI cap ks off start T)
    | [], _, _, T => Out.refl _ _
    | k :: ks, off, start, T => by
      unfold fieldsI
      simp only [idsAll]
      refine Out.trans ?_ ((fieldsI_frame ks _ _ _).mono (fun j h => List.mem_append_right _ h))
      split
      · exact (walkI_frame k _ T).mono (fun j h => List.mem_append_left _ h)
      · exact Out.refl _ _
end

mutual
  /-- `_clear` unsets exactly the captured slots of the subtree. -/
  theorem clearC_apply : (s : Sh) → (T : Loc) → (j : Nat) →
      clearC cap s T j = if j ∈ s.ids ∧ cap j = true then .unset else T j
    | .word i, T, j => by
      simp only [clearC, Sh.ids, Loc.setC, List.mem_singleton]
      by_cases h : j = i
      · subst h; cases cap j <;> simp
      · cases cap i <;> simp [h]
    | .buffer i _ ks, T, j | .tuple i ks, T, j => by
      have hs : ∀ x, (T.setC cap i .unset) x = if x = i ∧ cap x = true then .unset else T x := by
        intro x; unfold Loc.setC
        by_cases h : x = i
        · subst h; cases cap x <;> simp
        · cases cap i <;> simp [h]
      simp only [clearC, Sh.ids, List.mem_cons]
      split
      · rw [clearCAll_apply ks, hs]
        by_cases h1 : j ∈ idsAll ks <;> by_cases h2 : j = i <;> cases hc : cap j <;> simp_all
      · rename_i hk
        have hk : ∀ x ∈ idsAll ks, cap x = false := by simpa [kidsCap] using hk
        rw [hs]
        by_cases h1 : j ∈ idsAll ks
        · simp [hk j h1]
        · simp [h1]
    | .array i e, T, j => by
      have hs : ∀ x, (T.setC cap i .unset) x = if x = i ∧ cap x = true then .unset else T x := by
        intro x; unfold Loc.setC
        by_cases h : x = i
        · subst h; cases cap x <;> simp
        · cases cap i <;> simp [h]
      simp only [clearC, Sh.ids, List.mem_cons]
      split
      · rw [clearC_apply e, hs]
        by_cases h1 : j ∈ e.ids <;> by_cases h2 : j = i <;> cases hc : cap j <;> simp_all
      · rename_i hk
        have hk : ∀ x ∈ e.ids, cap x = false := by simpa [Sh.anyCap] using hk
        rw [hs]
        by_cases h1 : j ∈ e.ids
        · simp [hk j h1]
        · simp [h1]
  theorem clearCAll_apply : (ks : List Sh) → (T : Loc) → (j : Nat) →
      clearCAll cap ks T j = if j ∈ idsAll ks ∧ cap j = true then .unset else T j
    | [], T, j => by simp [clearCAll, idsAll]
    | k :: ks, T, j => by
      simp only [clearCAll, idsAll, List.mem_append]
      rw [clearCAll_apply ks]
      split
      · rename_i h; simp [h]
      · rename_i h
        split
        · rw [clearC_apply k]
          by_cases h1 : j ∈ k.ids <;> cases hc : cap j <;> simp_all
        · rename_i hk
          have hk : ∀ x ∈ k.ids, cap x = false := by simpa [Sh.anyCap] using hk
          by_cases h1 : j ∈ k.ids
          · simp [hk j h1]
          · cases hc : cap j <;> simp_all
end

theorem clearC_frame (s : Sh) (T : Loc) : Out s.ids T (clearC cap s T) := by
  intro j hj; rw [clearC_apply]; simp [hj]

mutual
  theorem walkD_frame (cd : Bytes) : (s : Sh) → (off len : Nat) → (T : Loc) →
      Out s.ids T (walkD cap cd s off len T).2
    | .word i, off, len, T => by unfold walkD; exact Out.refl _ _
    | .buffer i lead ks, off, len, T => by
      unfold walkD
      simp only
      split
      · exact Out.refl _ _
      split
      · exact Out.refl _ _
      split
      · exact Out.refl _ _
      exact bufferC_frame cd (.buffer i lead ks) _ _ T
    | .tuple i ks, off, len, T => by
      unfold walkD
      simp only
      split
      · exact Out.refl _ _
      have h := fieldsC_frame cd ks off len 0 (sumHead ks * 32) T
      generalize fieldsC cap cd ks off len 0 (sumHead ks * 32) T = r at h ⊢
      have h' : Out (Sh.tuple i ks).ids T r.2 := h.mono (fun j h => List.mem_cons_of_mem _ h)
      obtain ⟨_ | t, T1⟩ := r
      · exact h'
      · exact h'.trans (setC_frame cap T1 i _ _)
    | .array i e, off, len, T => by
      unfold walkD
      simp only
      split
      · exact Out.refl _ _
      by_cases hz : e.inlineSize = 0
      · simp only [hz, ite_true, Nat.lt_irrefl, gt_iff_lt, ite_false]
        split
        · exact Out.refl _ _
        have h := elemsC_frame cd e (off + 32) (len - 32) (wordAt cd off) 0 (wordAt cd off * 32) T
        generalize elemsC cap cd e (off + 32) (len - 32) (wordAt cd off) 0
          (wordAt cd off * 32) T = r at h ⊢
        have h' : Out (Sh.array i e).ids T r.2 := h.mono (fun j h => List.mem_cons_of_mem _ h)
        obtain ⟨_ | t, T1⟩ := r
        · exact h'
        · exact h'.trans (setC_frame cap T1 i _ _)
      · simp only [hz, ite_false]
        generalize (if e.inlineSize > 0 then e.inlineSize else 32) = st
        split
        · exact Out.refl _ _
        · exact setC_frame cap T i _ _
  termination_by s => (sizeOf s, 5)

  theorem fieldsC_frame (cd : Bytes) : (ks : List Sh) → (off len head tail : Nat) →
      (T : Loc) → Out (idsAll ks) T (fieldsC cap cd ks off len head tail T).2
    | [], off, len, head, tail, T => by unfold fieldsC; exact Out.refl _ _
    | k :: ks, off, len, head, tail, T => by
      unfold fieldsC
      simp only [idsAll]
      have hr : ∀ a b T', Out (k.ids ++ idsAll ks) T' (fieldsC cap cd ks off len a b T').2 :=
        fun a b T' => (fieldsC_frame cd ks off len a b T').mono (fun j h => List.mem_append_right _ h)
      split
      · refine Out.trans ?_ (hr _ _ _)
        split
        · exact (walkI_frame cap k _ T).mono (fun j h => List.mem_append_left _ h)
        · exact Out.refl _ _
      · split
        · exact Out.refl _ _
        · have hw : Out (k.ids ++ idsAll ks) T _ :=
            (walkD_frame cd k (off + tail) (len - tail) T).mono (fun j h => List.mem_append_left _ h)
          split
          · exact hw
          · exact hw.trans (hr _ _ _)
  termination_by ks => (sizeOf ks, 3)

  theorem elemsC_frame (cd : Bytes) (e : Sh) : (off len n i t : Nat) → (T : Loc) →
      Out e.ids T (elemsC cap cd e off len n i t T).2
    | _, _, 0, _, _, T => by unfold elemsC; exact Out.refl _ _
    | off, len, n + 1, i, t, T => by
      unfold elemsC
      simp only
      split
      · exact Out.refl _ _
      · have hw := walkD_frame cd e (off + t) (len - t) T
        split
        · exact hw
        · exact hw.trans (elemsC_frame cd e off len n _ _ _)
  termination_by _ _ n => (sizeOf e, n + 7)

  theorem bufferC_frame (cd : Bytes) : (s : Sh) → (off len : Nat) → (T : Loc) →
      Out s.ids T (bufferC cap cd s off len T).2
    | .buffer i lead [k], off, len, T => by
      unfold bufferC
      simp only
      have hm : ∀ {T' : Loc}, Out k.ids T T' → Out (Sh.buffer i lead [k]).ids T T' :=
        fun h => h.mono (fun j h => by simp [Sh.ids, idsAll, h])
      split
      · exact Out.refl _ _
      split
      · split
        · exact Out.refl _ _
        · refine Out.trans ?_ (setC_frame cap _ i _ _)
          split
          · exact hm (walkI_frame cap k _ T)
          · exact Out.refl _ _
      · have hw := hm (walkD_frame cd k (off + lead) (len - lead) T)
        split
        · exact hw
        · exact hw.trans (setC_frame cap _ i _ _)
    | .buffer i lead [], off, len, T => by
      unfold bufferC variantsC; exact setC_frame cap T i _ _
    | .buffer i lead (k :: k' :: ks), off, len, T => by
      unfold bufferC
      exact ((variantsC_frame cd (k :: k' :: ks) off len T).mono
        (fun j h => List.mem_cons_of_mem _ h)).trans (setC_frame cap _ i _ _)
    | .word _, _, _, T | .tuple _ _, _, _, T | .array _ _, _, _, T => by
      unfold bufferC; exact Out.refl _ _
  termination_by s => (sizeOf s, 4)

  theorem variantsC_frame (cd : Bytes) : (ks : List Sh) → (off len : Nat) → (T : Loc) →
      Out (idsAll ks) T (variantsC cap cd ks off len T)
    | [], off, len, T => by unfold variantsC; exact Out.refl _ _
    | k :: ks, off, len, T => by
      unfold variantsC
      simp only [idsAll]
      refine Out.trans ?_ ((variantsC_frame cd ks off len _).mono (fun j h => List.mem_append_right _ h))
      split
      · have h1 := (bufferC_frame cd k off len T).mono
          (fun j (h : j ∈ k.ids) => List.mem_append_left (idsAll ks) h)
        split
        · exact h1
        · exact h1.trans ((clearC_frame cap k _).mono (fun j h => List.mem_append_left _ h))
      · exact Out.refl _ _
  termination_by ks => (sizeOf ks, 3)
end

end

/-! ## Agreement with the full scan -/

/-- The two tables hold the same slot at every index in `P` (captured
    shapes: `P j → cap j`). -/
def Agr (P : Nat → Prop) (T L : Loc) : Prop := ∀ j, P j → T j = L j

theorem Agr.refl (P : Nat → Prop) (T : Loc) : Agr P T T := fun _ _ => rfl

/-! ### The full walk stays in its region

So every slice the contract takes unchecked (`region.slice(tail)` after
`tail += size`) is in bounds. -/

mutual
  theorem walk_le (cd : Bytes) : (s : Sh) → (off len : Nat) → (L : Loc) →
      (walk cd s off len L).1 ≤ len
    | .word i, off, len, L => by unfold walk; split <;> simp; omega
    | .buffer i lead ks, off, len, L => by
      unfold walk
      simp only
      split
      · simp
      split
      · simp
      split
      · simp
      · rename_i h1 _ h3
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h3
        simp only
        split
        · omega
        · omega
    | .tuple i ks, off, len, L => by
      unfold walk
      simp only
      split
      · simp
      · have h := fields_le cd ks off len 0 (headSize ks) L (by omega)
        generalize fields cd ks off len 0 (headSize ks) L = r at h ⊢
        obtain ⟨_ | c, L1⟩ := r
        · simp
        · exact (h c rfl).2
    | .array i e, off, len, L => by
      unfold walk
      simp only
      split
      · simp
      rename_i hl
      generalize hst : (if e.inlineSize > 0 then e.inlineSize else 32) = st
      split
      · simp
      rename_i hc
      have hc : rd cd off len * st ≤ len - 32 :=
        Nat.le_trans (Nat.mul_le_mul_right st (Nat.le_of_not_lt hc)) (Nat.div_mul_le_self _ _)
      split
      · rename_i hr
        simp
      · rename_i en L1 hr
        simp only
        split at hr
        · have h := elems_le cd e (off + 32) (len - 32) (rd cd off len) 0 (rd cd off len * st) L hc
          have := (h en (by rw [hr])).2
          omega
        · simp only [Prod.mk.injEq, Option.some.injEq] at hr
          omega
  termination_by s => (sizeOf s, 5)
  theorem fields_le (cd : Bytes) : (ks : List Sh) → (off len head cursor : Nat) → (L : Loc) →
      cursor ≤ len → ∀ c, (fields cd ks off len head cursor L).1 = some c → cursor ≤ c ∧ c ≤ len
    | [], off, len, head, cursor, L, hc, c, h => by
      unfold fields at h; simp only [Option.some.injEq] at h; omega
    | k :: ks, off, len, head, cursor, L, hc, c, h => by
      unfold fields at h
      simp only at h
      split at h
      · split at h
        · simp at h
        · exact fields_le cd ks off len _ _ _ hc c h
      · have ht := tail_le cd k off len head cursor L hc
        split at h
        · simp at h
        · rename_i h0
          have ht := ht h0
          have := fields_le cd ks off len _ _ _ ht.2 c h
          omega
  termination_by ks => (sizeOf ks, 3)
  theorem elems_le (cd : Bytes) (e : Sh) : (off len n i cursor : Nat) → (L : Loc) →
      cursor ≤ len → ∀ c, (elems cd e off len n i cursor L).1 = some c → cursor ≤ c ∧ c ≤ len
    | off, len, 0, i, cursor, L, hc, c, h => by
      unfold elems at h; simp only [Option.some.injEq] at h; omega
    | off, len, n + 1, i, cursor, L, hc, c, h => by
      unfold elems at h
      simp only at h
      have ht := tail_le cd e off len (i * 32) cursor L hc
      split at h
      · simp at h
      · rename_i h0
        have ht := ht h0
        have := elems_le cd e off len n _ _ _ ht.2 c h
        omega
  termination_by _ _ n => (sizeOf e, n + 7)
  theorem tail_le (cd : Bytes) (s : Sh) (off len head cursor : Nat) (L : Loc) (hc : cursor ≤ len)
      (h : (tail cd s off len head cursor L).1 ≠ 0) :
      cursor ≤ (tail cd s off len head cursor L).1 ∧ (tail cd s off len head cursor L).1 ≤ len := by
    unfold tail at h ⊢
    split
    · rename_i hr; simp [hr] at h
    · have := walk_le cd s (off + cursor) (len - cursor) L
      simp only
      split
      · rename_i hr hz; simp [hr, hz] at h
      · omega
  termination_by (sizeOf s, 6)
end

/-- Inside its region, a bounded read is the 32-byte word there. -/
theorem rd_word {cd : Bytes} {off n : Nat} (h : 32 ≤ n) : rd cd off n = wordAt cd off := by
  unfold wordAt rd
  congr 1
  rw [List.take_append, List.take_append, List.take_take, List.take_take,
    Nat.min_eq_left h, Nat.min_self]
  congr 2
  simp only [List.length_take]
  omega

theorem inlineSize_dyn {s : Sh} (h : s.dyn = true) : s.inlineSize = 0 := by
  simp [Sh.inlineSize, h]
theorem inlineSize_inl {s : Sh} (h : s.dyn = false) : s.inlineSize = s.headBytes := by
  simp [Sh.inlineSize, Sh.headBytes, h]

/-- `_tuple`'s head: `headSize` is the sum of the fields' slots. -/
theorem headSize_words : (ks : List Sh) → WFAll ks → headSize ks = sumHead ks * 32
  | [], _ => by simp [headSize, sumHead]
  | k :: ks, h => by
    simp only [WFAll] at h
    simp only [headSize, sumHead, headSize_words ks h.2]
    cases hd : k.dyn
    · have hp := inlineSize_pos h.1 hd
      rw [ite_eq_left hp, inlineSize_inl hd]
      simp [Sh.headBytes, Nat.add_mul]
    · simp [inlineSize_dyn hd, Nat.add_mul]

section
variable {cap : Nat → Bool}

theorem Agr.setC {P : Nat → Prop} (hP : ∀ j, P j → cap j = true) {T L : Loc} (h : Agr P T L)
    (i : Nat) (s : Slot) : Agr P (T.setC cap i s) (L.set i s) := by
  intro j hj; unfold Loc.setC
  by_cases hji : j = i
  · subst hji; simp [hP j hj]
  · split <;> simp [hji, h j hj]

/-- Writes of the full scan to a subtree without captures do not matter. -/
theorem Agr.skip {P : Nat → Prop} (hP : ∀ j, P j → cap j = true) {T L L' : Loc} (h : Agr P T L)
    {ids : List Nat} (hs : ids.any cap = false) (hf : Out ids L L') : Agr P T L' := by
  intro j hj
  rw [hf j (fun hm => by
    have : ∀ x ∈ ids, cap x = false := by simpa using hs
    have h2 := this j hm; rw [hP j hj] at h2; simp at h2)]
  exact h j hj

variable (cd : Bytes)

mutual
  /-- An inline subtree: the full walk accepts it whenever it fits, with the
      size the parent already knows, and records the same captured slots. -/
  theorem walkI_agree : (s : Sh) → s.WF → s.ids.Nodup → s.dyn = false → (off len : Nat) →
      s.headBytes ≤ len → (P : Nat → Prop) → (∀ j, P j → cap j = true) → (T L : Loc) → Agr P T L →
      (walk cd s off len L).1 = s.headBytes ∧ Agr P (walkI cap s off T) (walk cd s off len L).2
    | .word i, _, _, _, off, len, hl, P, hP, T, L, h => by
      have hl : ¬ len < 32 := by simp [Sh.headBytes, Sh.headWords] at hl; omega
      unfold walk walkI
      simp only [hl, ite_false]
      exact ⟨by simp [Sh.headBytes, Sh.headWords], h.setC hP i _⟩
    | .tuple i ks, hw, hn, hd, off, len, hl, P, hP, T, L, h => by
      simp only [Sh.WF] at hw
      simp only [Sh.dyn] at hd
      simp only [Sh.ids, List.nodup_cons] at hn
      simp only [Sh.headBytes, Sh.headWords] at hl ⊢
      unfold walk walkI
      simp only [headSize_words ks hw.2]
      rw [ite_eq_right (by omega)]
      -- off the tuple's own slot, which the contract writes first
      have hA : Agr (fun j => P j ∧ j ≠ i) (T.setC cap i (.plain off (sumHead ks * 32))) L := by
        intro j hj
        rw [show (T.setC cap i (.plain off (sumHead ks * 32))) j = T j by
          unfold Loc.setC; split <;> simp [hj.2]]
        exact h j hj.1
      obtain ⟨h1, h2⟩ := fieldsI_agree ks hw.2 hn.2 hd off len 0 (sumHead ks * 32) (by omega)
        _ (fun j hj => hP j hj.1) _ L hA
      have h3 := fields_frame cd ks off len 0 (sumHead ks * 32) L
      generalize fields cd ks off len 0 (sumHead ks * 32) L = r at h1 h2 h3 ⊢
      obtain ⟨o, L1⟩ := r
      simp only at h1 h2 h3
      subst h1
      refine ⟨rfl, ?_⟩
      simp only
      split
      · intro j hj
        by_cases hji : j = i
        · subst hji
          rw [fieldsI_frame cap ks off 0 _ j hn.1]
          simp [Loc.setC, hP j hj]
        · rw [h2 j ⟨hj, hji⟩]; simp [hji]
      · rename_i hk
        exact (h.skip hP (by simpa [kidsCap] using hk) h3).setC hP i _
    | .buffer .., _, _, hd, _, _, _, _, _, _, _, _
    | .array .., _, _, hd, _, _, _, _, _, _, _, _ => by simp [Sh.dyn] at hd
  theorem fieldsI_agree : (ks : List Sh) → WFAll ks → (idsAll ks).Nodup → anyDyn ks = false →
      (off len head cursor : Nat) → head + sumHead ks * 32 ≤ len → (P : Nat → Prop) →
      (∀ j, P j → cap j = true) → (T L : Loc) → Agr P T L →
      (fields cd ks off len head cursor L).1 = some cursor ∧
        Agr P (fieldsI cap ks off head T) (fields cd ks off len head cursor L).2
    | [], _, _, _, off, len, head, cursor, _, _, _, T, L, h => by
      unfold fields fieldsI; exact ⟨rfl, h⟩
    | k :: ks, hw, hn, hd, off, len, head, cursor, hl, P, hP, T, L, h => by
      simp only [WFAll] at hw
      simp only [idsAll] at hn
      have hn := List.nodup_append.mp hn
      simp only [anyDyn, Bool.or_eq_false_iff] at hd
      simp only [sumHead, hd.1, Bool.false_eq_true, ite_false, Nat.add_mul] at hl
      have hp := inlineSize_pos hw.1 hd.1
      have hs := inlineSize_inl hd.1
      unfold fields fieldsI
      simp only [hp, ite_true, gt_iff_lt]
      obtain ⟨h1, h2⟩ := walkI_agree k hw.1 hn.1 hd.1 (off + head) k.inlineSize (by omega) P hP T L h
      rw [ite_eq_right (by omega), hs]
      rw [hs] at h2
      refine fieldsI_agree ks hw.2 hn.2.1 hd.2 off len _ cursor (by simp [Sh.headBytes] at *; omega)
        P hP _ _ ?_
      split
      · exact h2
      · rename_i hk
        exact h.skip hP (by simpa [Sh.anyCap] using hk) (walk_frame cd k _ _ L)
end

/-- An inline shape that does not fit is refused by the full walk. -/
theorem walk_short {s : Sh} (hw : s.WF) (hd : s.dyn = false) {off len : Nat} (h : len < s.headBytes)
    (L : Loc) : (walk cd s off len L).1 = 0 := by
  cases s with
  | word i =>
    simp [Sh.headBytes, Sh.headWords] at h
    unfold walk; rw [ite_eq_left h]
  | tuple i ks =>
    simp only [Sh.WF] at hw
    simp only [Sh.headBytes, Sh.headWords] at h
    unfold walk; simp only [headSize_words ks hw.2]; rw [ite_eq_left (by omega)]
  | _ => simp [Sh.dyn] at hd

mutual
  /-- A dynamic subtree: same result, and on success the same captured
      slots. -/
  theorem walkD_agree : (s : Sh) → s.WF → s.ids.Nodup → s.dyn = true → (off len : Nat) →
      (P : Nat → Prop) → (∀ j, P j → cap j = true) → (T L : Loc) → Agr P T L →
      (walkD cap cd s off len T).1 = (walk cd s off len L).1 ∧
        ((walk cd s off len L).1 ≠ 0 →
          Agr P (walkD cap cd s off len T).2 (walk cd s off len L).2)
    | .word _, _, _, hd, _, _, _, _, _, _, _ => by simp [Sh.dyn] at hd
    | .buffer i lead ks, hw, hn, _, off, len, P, hP, T, L, h => by
      unfold walk walkD
      simp only
      split
      · simp
      rename_i hl
      rw [rd_word (off := off) (n := len) (by omega)]
      split
      · simp
      split
      · simp
      obtain ⟨h1, h2⟩ := bufferC_agree (.buffer i lead ks) hw hn (off + 32) (wordAt cd off) P hP T L h
      rw [h1]
      refine ⟨rfl, fun h0 => h2 ?_⟩
      cases hb : (buffer cd (.buffer i lead ks) (off + 32) (wordAt cd off) L).1
      · rw [hb] at h0; simp at h0
      · rfl
    | .tuple i ks, hw, hn, _, off, len, P, hP, T, L, h => by
      simp only [Sh.WF] at hw
      simp only [Sh.ids, List.nodup_cons] at hn
      unfold walk walkD
      simp only [headSize_words ks hw.2]
      split
      · simp
      obtain ⟨h1, h2⟩ := fieldsC_agree ks hw.2 hn.2 off len 0 (sumHead ks * 32) (by omega)
        (by omega) P hP T L h
      generalize fields cd ks off len 0 (sumHead ks * 32) L = r at h1 h2 ⊢
      generalize fieldsC cap cd ks off len 0 (sumHead ks * 32) T = q at h1 h2 ⊢
      obtain ⟨_ | c, L1⟩ := r <;> obtain ⟨_ | c', T1⟩ := q <;> simp only [Option.some.injEq, reduceCtorEq] at h1
      · simp
      · subst h1
        exact ⟨rfl, fun _ => (h2 (by simp)).setC hP i _⟩
    | .array i e, hw, hn, _, off, len, P, hP, T, L, h => by
      simp only [Sh.WF] at hw
      simp only [Sh.ids, List.nodup_cons] at hn
      unfold walk walkD
      simp only
      split
      · simp
      rename_i hl
      rw [rd_word (off := off) (n := len) (by omega)]
      by_cases hz : e.inlineSize = 0
      · simp only [hz, ite_true, gt_iff_lt, Nat.lt_irrefl, ite_false]
        split
        · simp
        rename_i hc
        have hc : wordAt cd off * 32 ≤ len - 32 := by
          have := Nat.div_mul_le_self (len - 32) 32
          have := Nat.mul_le_mul_right 32 (Nat.le_of_not_lt hc); omega
        obtain ⟨h1, h2⟩ := elemsC_agree e hw hn.2 (inlineSize_zero hw hz) (off + 32) (len - 32)
          (wordAt cd off) 0 (wordAt cd off * 32) (by omega) P hP T L h
        generalize elems cd e (off + 32) (len - 32) (wordAt cd off) 0 (wordAt cd off * 32) L = r
          at h1 h2 ⊢
        generalize elemsC cap cd e (off + 32) (len - 32) (wordAt cd off) 0 (wordAt cd off * 32) T = q
          at h1 h2 ⊢
        obtain ⟨_ | c, L1⟩ := r <;> obtain ⟨_ | c', T1⟩ := q <;> simp only [Option.some.injEq, reduceCtorEq] at h1
        · simp
        · subst h1
          exact ⟨rfl, fun _ => (h2 (by simp)).setC hP i _⟩
      · simp only [hz, ite_false]
        generalize (if e.inlineSize > 0 then e.inlineSize else 32) = st
        split
        · simp
        · exact ⟨rfl, fun _ => h.setC hP i _⟩
  termination_by s => (sizeOf s, 5)

  theorem fieldsC_agree : (ks : List Sh) → WFAll ks → (idsAll ks).Nodup →
      (off len head tail : Nat) → head + sumHead ks * 32 ≤ tail → tail ≤ len → (P : Nat → Prop) →
      (∀ j, P j → cap j = true) → (T L : Loc) → Agr P T L →
      (fieldsC cap cd ks off len head tail T).1 = (fields cd ks off len head tail L).1 ∧
        ((fields cd ks off len head tail L).1 ≠ none →
          Agr P (fieldsC cap cd ks off len head tail T).2 (fields cd ks off len head tail L).2)
    | [], _, _, off, len, head, t, _, _, _, _, T, L, h => by
      unfold fields fieldsC; exact ⟨rfl, fun _ => h⟩
    | k :: ks, hw, hn, off, len, head, t, hh, ht, P, hP, T, L, h => by
      simp only [WFAll] at hw
      simp only [idsAll] at hn
      have hn := List.nodup_append.mp hn
      simp only [sumHead, Nat.add_mul] at hh
      unfold fields fieldsC
      cases hd : k.dyn
      · have hp := inlineSize_pos hw.1 hd
        have hs := inlineSize_inl hd
        simp only [hd, Bool.false_eq_true, ite_false] at hh
        simp only [hp, ite_true, gt_iff_lt]
        obtain ⟨h1, h2⟩ := walkI_agree (cap := cap) cd k hw.1 hn.1 hd (off + head) k.inlineSize
          (by omega) P hP T L h
        have h0 : ¬ (walk cd k (off + head) k.inlineSize L).1 = 0 := by omega
        simp only [h0, ite_false]
        refine fieldsC_agree ks hw.2 hn.2.1 off len (head + k.inlineSize) t
          (by rw [hs]; unfold Sh.headBytes; omega) ht P hP _ _ ?_
        split
        · exact h2
        · rename_i hk
          exact h.skip hP (by simpa [Sh.anyCap] using hk) (walk_frame cd k _ _ L)
      · simp only [hd, ite_true] at hh
        simp only [inlineSize_dyn hd, gt_iff_lt, Nat.lt_irrefl, ite_false]
        unfold tail
        rw [rd_word (off := off + head) (n := len - head) (by omega)]
        split
        · simp
        · obtain ⟨h1, h2⟩ := walkD_agree k hw.1 hn.1 hd (off + t) (len - t) P hP T L h
          rw [h1]
          by_cases h0 : (walk cd k (off + t) (len - t) L).1 = 0
          · simp [h0]
          · have hle := walk_le cd k (off + t) (len - t) L
            simp only [h0, ite_false]
            rw [ite_eq_right (by omega)]
            exact fieldsC_agree ks hw.2 hn.2.1 off len _ _ (by omega) (by omega) P hP _ _ (h2 h0)
  termination_by ks => (sizeOf ks, 3)

  theorem elemsC_agree : (e : Sh) → e.WF → e.ids.Nodup → e.dyn = true →
      (off len n i tail : Nat) → (i + n) * 32 ≤ tail ∧ tail ≤ len → (P : Nat → Prop) →
      (∀ j, P j → cap j = true) → (T L : Loc) → Agr P T L →
      (elemsC cap cd e off len n i tail T).1 = (elems cd e off len n i tail L).1 ∧
        ((elems cd e off len n i tail L).1 ≠ none →
          Agr P (elemsC cap cd e off len n i tail T).2 (elems cd e off len n i tail L).2)
    | e, _, _, _, off, len, 0, i, t, _, _, _, T, L, h => by
      unfold elems elemsC; exact ⟨rfl, fun _ => h⟩
    | e, hw, hn, hd, off, len, n + 1, i, t, ht, P, hP, T, L, h => by
      unfold elems elemsC tail
      simp only
      rw [rd_word (off := off + i * 32) (n := len - i * 32) (by omega)]
      split
      · simp
      · obtain ⟨h1, h2⟩ := walkD_agree e hw hn hd (off + t) (len - t) P hP T L h
        rw [h1]
        by_cases h0 : (walk cd e (off + t) (len - t) L).1 = 0
        · simp [h0]
        · have hle := walk_le cd e (off + t) (len - t) L
          simp only [h0, ite_false]
          rw [ite_eq_right (by omega)]
          exact elemsC_agree e hw hn hd off len n _ _ (by omega) P hP _ _ (h2 h0)
  termination_by e _ _ _ _ _ n => (sizeOf e, n + 7)

  theorem bufferC_agree : (s : Sh) → s.WF → s.ids.Nodup → (off len : Nat) →
      (P : Nat → Prop) → (∀ j, P j → cap j = true) → (T L : Loc) → Agr P T L →
      (bufferC cap cd s off len T).1 = (buffer cd s off len L).1 ∧
        ((buffer cd s off len L).1 = true →
          Agr P (bufferC cap cd s off len T).2 (buffer cd s off len L).2)
    | .buffer i lead [k], hw, hn, off, len, P, hP, T, L, h => by
      simp only [Sh.WF] at hw
      simp only [Sh.ids, idsAll, List.append_nil, List.nodup_cons] at hn
      unfold buffer bufferC
      simp only
      split
      · simp
      rename_i hlead
      cases hd : k.dyn
      · have hp := inlineSize_pos hw.2 hd
        have hs := inlineSize_inl hd
        simp only [hp, ite_true, gt_iff_lt]
        by_cases hlt : len - lead < k.headBytes
        · rw [walk_short cd hw.2 hd hlt L]
          have e1 : (len - lead != k.inlineSize) = true := by simp; omega
          have e2 : ((0 : Nat) != len - lead) = true := by simp; omega
          simp [e1, e2]
        · obtain ⟨h1, h2⟩ := walkI_agree (cap := cap) cd k hw.2 hn.2 hd (off + lead) (len - lead)
            (by omega) P hP T L h
          rw [h1, hs]
          by_cases he : len - lead = k.headBytes
          · simp only [he, bne_self_eq_false, Bool.false_eq_true, ite_false, true_and, forall_const]
            rw [he] at h2
            refine Agr.setC hP ?_ i _
            split
            · exact h2
            · rename_i hk
              exact h.skip hP (by simpa [Sh.anyCap] using hk) (walk_frame cd k _ _ L)
          · have e1 : (len - lead != k.headBytes) = true := by simpa using he
            have e2 : (k.headBytes != len - lead) = true := by simp; omega
            simp [e1, e2]
      · simp only [inlineSize_dyn hd, gt_iff_lt, Nat.lt_irrefl, ite_false]
        obtain ⟨h1, h2⟩ := walkD_agree k hw.2 hn.2 hd (off + lead) (len - lead) P hP T L h
        rw [h1]
        split
        · simp
        · rename_i hr
          simp only [bne_iff_ne, ne_eq, Classical.not_not] at hr
          exact ⟨rfl, fun _ => (h2 (by omega)).setC hP i _⟩
    | .buffer i lead [], _, _, off, len, P, hP, T, L, h => by
      unfold buffer bufferC variants variantsC
      exact ⟨rfl, fun _ => h.setC hP i _⟩
    | .buffer i lead (k :: k' :: ks), hw, hn, off, len, P, hP, T, L, h => by
      simp only [Sh.WF] at hw
      simp only [Sh.ids, List.nodup_cons] at hn
      unfold buffer bufferC
      exact ⟨rfl, fun _ => (variantsC_agree (k :: k' :: ks) hw.2 hn.2 off len P hP T L h).setC hP i _⟩
    | .word _, _, _, _, _, _, _, _, _, _ | .tuple _ _, _, _, _, _, _, _, _, _, _
    | .array _ _, _, _, _, _, _, _, _, _, _ => by unfold buffer bufferC; simp
  termination_by s => (sizeOf s, 4)

  theorem variantsC_agree : (ks : List Sh) → WFAll ks → (idsAll ks).Nodup → (off len : Nat) →
      (P : Nat → Prop) → (∀ j, P j → cap j = true) → (T L : Loc) → Agr P T L →
      Agr P (variantsC cap cd ks off len T) (variants cd ks off len L)
    | [], _, _, off, len, _, _, T, L, h => by unfold variants variantsC; exact h
    | k :: ks, hw, hn, off, len, P, hP, T, L, h => by
      simp only [WFAll] at hw
      simp only [idsAll] at hn
      have hn := List.nodup_append.mp hn
      unfold variants variantsC
      refine variantsC_agree ks hw.2 hn.2.1 off len P hP _ _ ?_
      have hfL : Out k.ids L (buffer cd k off len L).2 := buffer_frame cd k off len L
      have hfT := bufferC_frame cap cd k off len T
      by_cases hk : k.anyCap cap
      · simp only [hk, ite_true]
        obtain ⟨h1, h2⟩ := bufferC_agree k hw.1 hn.1 off len P hP T L h
        rw [h1]
        cases hb : (buffer cd k off len L).1
        · -- both clear the branch
          simp only [Bool.false_eq_true, ite_false]
          intro j hj
          rw [clearC_apply, clear_apply]
          by_cases hm : j ∈ k.ids
          · simp [hm, hP j hj]
          · simp only [hm, false_and, ite_false]
            rw [hfT j hm, hfL j hm]; exact h j hj
        · simp only [ite_true]; exact h2 hb
      · simp only [hk, Bool.false_eq_true, ite_false]
        refine h.skip hP (ids := k.ids) (by simpa [Sh.anyCap] using hk) ?_
        split
        · exact hfL
        · exact hfL.trans (fun j hj => clear_frame hj)
  termination_by ks => (sizeOf ks, 3)
end

/-! ## Main statements -/

/-- **Same calldata accepted.** -/
theorem scanCap_accepts (cap : Nat → Bool) (root : Sh) (hw : root.WF) (hn : root.ids.Nodup) :
    (scanCap cap cd root).1 = (scan cd root).1 :=
  (bufferC_agree (cap := cap) cd root hw hn 0 cd.length (fun j => cap j = true) (fun _ h => h)
    _ _ (Agr.refl _ _)).1

/-- **Same locations recorded**, for every captured shape. -/
theorem scanCap_slot (cap : Nat → Bool) (root : Sh) (hw : root.WF) (hn : root.ids.Nodup)
    (hok : (scan cd root).1 = true) {j : Nat} (hj : cap j = true) :
    (scanCap cap cd root).2 j = (scan cd root).2 j :=
  (bufferC_agree (cap := cap) cd root hw hn 0 cd.length (fun j => cap j = true) (fun _ h => h)
    _ _ (Agr.refl _ _)).2 hok j hj

/-- **Same element.** On an array whose slot `scan` recorded (or `Slice`
    narrowed to start at `start`), scanning element `k` of the range records
    the same slots for every captured shape of the element, and leaves every
    other slot alone in both. -/
theorem scanElementC_slot (cap : Nat → Bool) (hcd : cd.length < 2 ^ 200) (e : Sh) (vs : List Val)
    (off start k : Nat) (T : Loc) (hw : e.WF) (hn : e.ids.Nodup) (hd : DescAll e vs)
    (hat : At cd off (enc (.array vs))) (hk : start + k < vs.length) {j : Nat} (hj : cap j = true) :
    scanElementC cap cd e off (enc (.array vs)).length start k T j =
      scanElement cd e off (enc (.array vs)).length start k T j := by
  obtain ⟨s, len, hs, hlen, he, -, hpos, h1, -, -⟩ :=
    scanElement_run cd hcd e vs off start k T hw hn hd hat hk
  rw [he]
  unfold scanElementC
  split
  · simp only
    split
    · rename_i hi
      rw [if_pos hi] at hs
      have hed : e.dyn = false := by
        cases h : e.dyn
        · rfl
        · simp [Sh.inlineSize, h] at hi
      have hfit : e.headBytes ≤ len := Nat.le_of_not_lt fun h => by
        have := walk_short cd hw hed (off := off + 32 + s) h T; omega
      rw [hs]
      exact (walkI_agree (cap := cap) cd e hw hn hed _ len hfit (fun j => cap j = true)
        (fun _ h => h) T T (Agr.refl _ _)).2 j hj
    · rename_i hi
      rw [if_neg hi] at hs
      rw [show wordAt cd (off + 32 + (start + k) * 32) = s from hs, hlen]
      exact (walkD_agree (cap := cap) cd e hw hn (inlineSize_zero hw (by omega)) _ len
        (fun j => cap j = true) (fun _ h => h) T T (Agr.refl _ _)).2 (by omega) j hj
  · rename_i hc
    exact (walk_frame cd e _ _ T j (fun hm => by
      have : ∀ x ∈ e.ids, cap x = false := by simpa [Sh.anyCap] using hc
      rw [this j hm] at hj; simp at hj)).symm

theorem scanElementC_frame (cap : Nat → Bool) (e : Sh) (off len start idx : Nat) (T : Loc) :
    Out e.ids T (scanElementC cap cd e off len start idx T) := by
  unfold scanElementC
  split
  · simp only
    split
    · exact walkI_frame cap e _ T
    · exact walkD_frame cap cd e _ _ T
  · exact Out.refl _ _

end

end DecoderFaithfulness.Scan
