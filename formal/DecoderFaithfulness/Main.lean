import DecoderFaithfulness.Complete

/-!
# Decoder faithfulness and strictness: main theorems

For a shape tree accepted by `Integrity` (`WF`, distinct slot indices) and
calldata shorter than `2^200` bytes:

* `scan_iff` — `AbiScanner.scan` accepts the calldata **if and only if** it
  is the content of a value the root shape describes. For a function call
  (root: leading bytes, then a `Tuple`) that is
  `cd = selector ++ enc(args)` exactly (`scan_call_iff`): no trailing bytes,
  every offset where the spec puts it, every tail where the spec puts it, no
  gaps, zero padding, and every nested calldata buffer itself exact.
  Non-standard encodings are rejected.
* `scan_locations` — when it accepts, every location slot holds where the
  ABI spec puts the component its node stands for (`GoodB`); a variant
  branch is set if and only if its bytes are a standard encoding for it,
  and cleared otherwise.
* `scanElement_good` — what `Some` / `Every` read: after
  `scanArrayElement` on element `k` of the active range, the element's
  slots hold where the spec puts element `start + k`.
-/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

theorem buffer_iff (cd : Bytes) (hcd : cd.length < 2 ^ 200) (root : Sh)
    (hb : root.isBuffer = true) (hw : root.WF) (hn : root.ids.Nodup) :
    (scan cd root).1 = true ↔ ∃ v, Desc root v ∧ content v = cd := by
  constructor
  · intro h
    obtain ⟨v, hd, hat, hl⟩ := buffer_sound cd hcd root 0 cd.length Loc.empty hw (by omega) h
    refine ⟨v, hd, ?_⟩
    have := hat.1; rw [hl] at this; simpa using this.symm
  · rintro ⟨v, hd, hc⟩
    exact (buffer_complete cd hcd root v 0 cd.length Loc.empty hb hw hn (by omega) hd
      (by rw [hc]; simpa using At_take cd 0 cd.length (by omega)) (by rw [hc])).1

/-- **Strictness.** The scan accepts exactly the contents of values the root
    describes. -/
theorem scan_iff (cd : Bytes) (hcd : cd.length < 2 ^ 200) (root : Sh)
    (hb : root.isBuffer = true) (hw : root.WF) (hn : root.ids.Nodup) :
    (scan cd root).1 = true ↔ ∃ v, Desc root v ∧ content v = cd :=
  buffer_iff cd hcd root hb hw hn

/-- **Locations.** For any value the calldata encodes, the slots are where
    the spec puts its components. -/
theorem scan_locations (cd : Bytes) (hcd : cd.length < 2 ^ 200) (root : Sh) (v : Val)
    (hb : root.isBuffer = true) (hw : root.WF) (hn : root.ids.Nodup)
    (hd : Desc root v) (hc : content v = cd) :
    (scan cd root).1 = true ∧ GoodB (scan cd root).2 root v 0 :=
  buffer_complete cd hcd root v 0 cd.length Loc.empty hb hw hn (by omega) hd
    (by rw [hc]; simpa using At_take cd 0 cd.length (by omega)) (by rw [hc])

/-- **Strictness, for a function call.** With a root of `lead` leading bytes
    (the selector) and a `Tuple` of parameters, the scan accepts `cd` if and
    only if `cd` is those leading bytes followed by exactly the standard ABI
    encoding of arguments the parameters describe. -/
theorem scan_call_iff (cd : Bytes) (hcd : cd.length < 2 ^ 200) (i lead j : Nat) (ks : List Sh)
    (hw : (Sh.buffer i lead [.tuple j ks]).WF) (hn : (Sh.buffer i lead [.tuple j ks]).ids.Nodup) :
    (scan cd (.buffer i lead [.tuple j ks])).1 = true ↔
      ∃ pre args, pre.length = lead ∧ DescL ks args ∧ cd = pre ++ encTuple args := by
  rw [scan_iff cd hcd _ rfl hw hn]
  simp only [Sh.WF] at hw
  constructor
  · rintro ⟨v, hd, hc⟩
    cases v with
    | call pre args =>
      rw [Desc] at hd
      exact ⟨pre, args, hd.1, hd.2.2, by rw [← hc]; rfl⟩
    | _ => simp [Desc] at hd
  · rintro ⟨pre, args, hl, hd, hc⟩
    refine ⟨.call pre args, ?_, by rw [hc]; rfl⟩
    rw [Desc]
    exact ⟨hl, hw.2.1, hd⟩

/-! ## Array elements (`Some`, `Every`) -/

/-- Where the spec puts component `k` of a tuple (or array body), relative to
    its start, given heads from `h` and tails from `c` (`encParts`). -/
def compPos : List Val → (h c k : Nat) → Nat
  | [], _, _, _ => 0
  | v :: _, h, c, 0 => if v.isStatic then h else c
  | v :: vs, h, c, k + 1 =>
    if v.isStatic then compPos vs (h + (enc v).length) c k
    else compPos vs (h + 32) (c + (enc v).length) k

/-- Where the head of component `k` sits. -/
def headPos : List Val → (h k : Nat) → Nat
  | _, h, 0 => h
  | [], h, _ + 1 => h
  | v :: vs, h, k + 1 => headPos vs (h + if v.isStatic then (enc v).length else 32) k

theorem comp_at (cd : Bytes) (b : Nat) :
    (vs : List Val) → (h c k : Nat) → (hk : k < vs.length) →
    At cd (b + h) (encParts vs c).1 → At cd (b + c) (encParts vs c).2 →
    At cd (b + compPos vs h c k) (enc vs[k]) ∧
      (vs[k].isStatic = false → At cd (b + headPos vs h k) (word (compPos vs h c k)))
  | [], _, _, _, hk, _, _ => absurd hk (by simp)
  | v :: vs, h, c, 0, _, hh, ht => by
    cases hs : v.isStatic
    · rw [encParts_cons_dyn hs, At_append] at hh ht
      simp [compPos, headPos, hs]
      exact ⟨ht.1, hh.1⟩
    · rw [encParts_cons_static hs, At_append] at hh
      simp [compPos, hs]
      exact hh.1
  | v :: vs, h, c, k + 1, hk, hh, ht => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    cases hs : v.isStatic
    · rw [encParts_cons_dyn hs, At_append] at hh ht
      simp only [length_word] at hh
      have := comp_at cd b vs (h + 32) (c + (enc v).length) k hk
        (by rw [← Nat.add_assoc]; exact hh.2) (by rw [← Nat.add_assoc]; exact ht.2)
      simpa [compPos, headPos, hs] using this
    · rw [encParts_cons_static hs] at hh ht
      rw [At_append] at hh
      have := comp_at cd b vs (h + (enc v).length) c k hk
        (by rw [← Nat.add_assoc]; exact hh.2) ht
      simpa [compPos, headPos, hs] using this

/-- Each component lies inside the encoding. -/
theorem comp_le : (vs : List Val) → (h c k : Nat) → (hk : k < vs.length) → h + headLen vs ≤ c →
    compPos vs h c k + (enc vs[k]).length ≤ c + (encParts vs c).2.length
  | [], _, _, _, hk, _ => absurd hk (by simp)
  | v :: vs, h, c, 0, _, hc => by
    cases hs : v.isStatic
    · rw [encParts_cons_dyn hs]; simp [compPos, hs]
    · rw [encParts_cons_static hs]; simp [compPos, hs, headLen] at hc ⊢; omega
  | v :: vs, h, c, k + 1, hk, hc => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    cases hs : v.isStatic
    · rw [encParts_cons_dyn hs]
      simp only [headLen, hs, Bool.false_eq_true, ite_false] at hc
      have := comp_le vs (h + 32) (c + (enc v).length) k hk (by omega)
      simp only [compPos, hs, Bool.false_eq_true, ite_false, List.getElem_cons_succ,
        List.length_append]
      omega
    · rw [encParts_cons_static hs]
      simp only [headLen, hs, ite_true] at hc
      have := comp_le vs (h + (enc v).length) c k hk (by omega)
      simp only [compPos, hs, ite_true, List.getElem_cons_succ]
      omega

theorem desc_get (e : Sh) : (vs : List Val) → DescAll e vs → (k : Nat) → (hk : k < vs.length) →
    Desc e vs[k]
  | v :: _, h, 0, _ => by rw [DescAll] at h; exact h.1
  | _ :: vs, h, k + 1, hk => by
    rw [DescAll] at h; exact desc_get e vs h.2 k (by simpa using hk)

/-- Static elements of one shape: element `k` at `k * inlineSize`. -/
theorem compPos_static (e : Sh) (hd : e.dyn = false) :
    (vs : List Val) → DescAll e vs → (h c k : Nat) → k < vs.length →
    compPos vs h c k = h + k * e.inlineSize
  | v :: vs, hv, h, c, 0, _ => by
    rw [DescAll] at hv
    have hs : v.isStatic = true := by
      have := dyn_of_desc e v hv.1; rw [hd] at this; simpa using this.symm
    simp [compPos, hs]
  | v :: vs, hv, h, c, k + 1, hk => by
    rw [DescAll] at hv
    have hs : v.isStatic = true := by
      have := dyn_of_desc e v hv.1; rw [hd] at this; simpa using this.symm
    have hsz : e.inlineSize = (enc v).length := by
      have := inlineSize_of_desc hv.1; simp [hs] at this; exact this
    simp only [compPos, hs, ite_true]
    rw [compPos_static e hd vs hv.2 _ c k (by simpa using hk), Nat.succ_mul, hsz]; omega

/-- Dynamic elements: the head of element `k` at `32 k`. -/
theorem headPos_dyn (e : Sh) (hd : e.dyn = true) :
    (vs : List Val) → DescAll e vs → (h k : Nat) → k ≤ vs.length → headPos vs h k = h + 32 * k
  | _, _, h, 0, _ => by simp [headPos]
  | v :: vs, hv, h, k + 1, hk => by
    rw [DescAll] at hv
    have hs := desc_dyn hd hv.1
    simp only [headPos, hs, Bool.false_eq_true, ite_false]
    rw [headPos_dyn e hd vs hv.2 _ k (by simpa using hk)]; omega
  | [], _, _, _ + 1, hk => by simp at hk

/-- The walk `scanArrayElement` starts at index `k`: at the position the spec
    gives element `start + k`, where it succeeds. -/
theorem scanElement_run (cd : Bytes) (hcd : cd.length < 2 ^ 200) (e : Sh) (vs : List Val)
    (off start k : Nat) (L : Loc) (hw : e.WF) (hn : e.ids.Nodup) (hd : DescAll e vs)
    (hat : At cd off (enc (.array vs))) (hk : start + k < vs.length) :
    ∃ s len, (if e.inlineSize > 0 then (start + k) * e.inlineSize
        else rd cd (off + 32 + (start + k) * 32) 32) = s ∧
      (enc (.array vs)).length - 32 - s = len ∧
      scanElement cd e off (enc (.array vs)).length start k L = (walk cd e (off + 32 + s) len L).2 ∧
      s = compPos vs 0 (headLen vs) (start + k) ∧ 0 < (enc vs[start + k]).length ∧
      (walk cd e (off + 32 + s) len L).1 = (enc vs[start + k]).length ∧
      Good (walk cd e (off + 32 + s) len L).2 e vs[start + k] (off + 32 + s) ∧
      At cd (off + 32 + s) (enc vs[start + k]) := by
  have hencA : enc (.array vs) = word vs.length ++
      ((encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2) := by rw [enc_array]; rfl
  have hlenA : (enc (.array vs)).length =
      32 + (headLen vs + (encParts vs (headLen vs)).2.length) := by
    rw [hencA]; simp only [List.length_append, length_word, encParts_fst_length]
  have hat' := hat
  rw [hencA, At_append, At_append, encParts_fst_length] at hat'
  simp only [length_word] at hat'
  obtain ⟨_, hh0, ht0⟩ := hat'
  have hbound := hat.2
  rw [hlenA] at hbound
  obtain ⟨hpos, hhead⟩ := comp_at cd (off + 32) vs 0 (headLen vs) (start + k) hk
    (by simpa using hh0) ht0
  have hdk := desc_get e vs hd (start + k) hk
  have hge := enc_ge32 e _ hdk
  have hge' := headLen_ge e vs hd
  -- the element lies inside the array body
  have hcomp := comp_le vs 0 (headLen vs) (start + k) hk (by omega)
  unfold scanElement
  simp only [hlenA, show k + start = start + k by omega]
  by_cases h3 : e.inlineSize = 0
  · have hed := inlineSize_zero hw h3
    have hs := desc_dyn hed hdk
    have hhp := headPos_dyn e hed vs hd 0 (start + k) (by omega)
    have hw' := hhead hs
    rw [hhp, Nat.zero_add] at hw'
    have hrd : rd cd (off + 32 + (start + k) * 32)
        (32 + (headLen vs + (encParts vs (headLen vs)).2.length) - 32 - (start + k) * 32) =
        compPos vs 0 (headLen vs) (start + k) :=
      rd_of_At (by rw [show (start + k) * 32 = 32 * (start + k) by omega]; exact hw')
        (by have := headLen_dyn e hed vs hd; omega) (by have := hpos.2; omega)
    have hrd32 : rd cd (off + 32 + (start + k) * 32) 32 = compPos vs 0 (headLen vs) (start + k) :=
      rd_of_At (by rw [show (start + k) * 32 = 32 * (start + k) by omega]; exact hw')
        (by omega) (by have := hpos.2; omega)
    simp only [h3, gt_iff_lt, Nat.lt_irrefl, ite_false, hrd, hrd32]
    have hc := walk_complete cd hcd e vs[start + k] _
      (32 + (headLen vs + (encParts vs (headLen vs)).2.length) - 32 -
        compPos vs 0 (headLen vs) (start + k)) L hw hn (by omega) hdk hpos (by
      have := hpos.2; have := hcomp; omega)
    exact ⟨_, _, rfl, rfl, rfl, rfl, by omega, hc.1, hc.2, hpos⟩
  · have hed : e.dyn = false := by
      cases h : e.dyn
      · rfl
      · simp [Sh.inlineSize, h] at h3
    have hp : e.inlineSize > 0 := by omega
    have hcp := compPos_static e hed vs hd 0 (headLen vs) (start + k) hk
    rw [Nat.zero_add] at hcp
    simp only [hp, ite_true]
    rw [hcp] at hpos
    have hsz : e.inlineSize = (enc vs[start + k]).length := by
      have := inlineSize_of_desc hdk
      have hs : (vs[start + k]).isStatic = true := by
        have := dyn_of_desc e _ hdk; rw [hed] at this; simpa using this.symm
      simp [hs] at this; exact this
    have hc := walk_complete cd hcd e vs[start + k] _
      (32 + (headLen vs + (encParts vs (headLen vs)).2.length) - 32 - (start + k) * e.inlineSize)
      L hw hn (by omega) hdk hpos (by have := hpos.2; omega)
    exact ⟨_, _, rfl, rfl, rfl, hcp.symm, by omega, hc.1, hc.2, hpos⟩

/-- **Elements.** Given the array's slot as `scan` records it (or narrowed by
    `Slice` to start at `start`), `scanArrayElement` at index `k` records the
    locations of element `start + k`, at the position the spec gives it. -/
theorem scanElement_good (cd : Bytes) (hcd : cd.length < 2 ^ 200) (e : Sh) (vs : List Val)
    (off start k : Nat) (L : Loc) (hw : e.WF) (hn : e.ids.Nodup) (hd : DescAll e vs)
    (hat : At cd off (enc (.array vs))) (hk : start + k < vs.length) :
    Good (scanElement cd e off (enc (.array vs)).length start k L) e vs[start + k]
      (off + 32 + compPos vs 0 (headLen vs) (start + k)) ∧
    At cd (off + 32 + compPos vs 0 (headLen vs) (start + k)) (enc vs[start + k]) := by
  obtain ⟨s, len, -, -, he, rfl, -, -, hg, hp⟩ := scanElement_run cd hcd e vs off start k L hw hn hd hat hk
  rw [he]; exact ⟨hg, hp⟩

end DecoderFaithfulness.Scan

/-! ## What conditions read

A `Calldata` operand reads its slot as `data[off : off + len]`
(`LocationLib.asCalldata`). `readSlot` is that read. `Reads` says every
slot of the subtree reads exactly the bytes the spec assigns to the
component its node stands for: `enc` of a word, tuple or array value, the
content of a `bytes` value (nested calldata included). -/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

def readSlot (cd : Bytes) : Slot → Option Bytes
  | .unset => none
  | .set off len _ _ false => some ((cd.drop off).take len)
  | .set off _ start stop true => some ((cd.drop (off + start)).take (stop - start))

mutual
  def Reads (cd : Bytes) (L : Loc) : Sh → Val → Prop
    | .word i, v => readSlot cd (L i) = some (enc v)
    | .tuple i ks, .tuple vs => readSlot cd (L i) = some (enc (.tuple vs)) ∧ ReadsL cd L ks vs
    | .array i _, .array vs => readSlot cd (L i) = some (enc (.array vs))
    | .buffer i lead ks, v => ReadsB cd L (.buffer i lead ks) v
    | _, _ => False
  termination_by s v => (sizeOf s, 2, sizeOf v)

  def ReadsB (cd : Bytes) (L : Loc) : Sh → Val → Prop
    | .buffer i _ [k], .call pre args =>
      readSlot cd (L i) = some (content (.call pre args)) ∧ Reads cd L k (paramsVal k args)
    | .buffer _ _ [_], _ => False
    | .buffer i _ ks, v => readSlot cd (L i) = some (content v) ∧ ReadsV cd L ks (content v)
    | _, _ => False
  termination_by s v => (sizeOf s, 1, sizeOf v)

  def ReadsL (cd : Bytes) (L : Loc) : List Sh → List Val → Prop
    | [], [] => True
    | k :: ks, v :: vs => Reads cd L k v ∧ ReadsL cd L ks vs
    | _, _ => False
  termination_by ks vs => (sizeOf ks, 0, sizeOf vs)

  /-- A variant branch either fits and reads its value, or is cleared (a
      read of it fails as `Malformed`). -/
  def ReadsV (cd : Bytes) (L : Loc) : List Sh → Bytes → Prop
    | [], _ => True
    | k :: ks, b =>
      ((∃ v, Desc k v ∧ content v = b ∧ ReadsB cd L k v) ∨ Cleared L k) ∧ ReadsV cd L ks b
  termination_by ks => (sizeOf ks, 0, 0)
end

theorem readSlot_plain {cd : Bytes} {off : Nat} {bs : Bytes} (h : At cd off bs) :
    readSlot cd (.plain off bs.length) = some bs := by
  simp [readSlot, h.1]

mutual
  theorem good_reads (cd : Bytes) : (s : Sh) → (v : Val) → (off : Nat) → (L : Loc) →
      Good L s v off → Desc s v → At cd off (enc v) → Reads cd L s v
    | .word i, .word w, off, L, hg, hd, hat => by
      simp [Desc] at hd
      simp only [Good] at hg
      simp only [Reads, hg]
      have := readSlot_plain hat; simpa [enc, hd] using this
    | .tuple i ks, .tuple vs, off, L, hg, hd, hat => by
      simp only [Good] at hg
      rw [Desc] at hd
      simp only [Reads]
      refine ⟨by rw [hg.1, ← enc_tuple]; exact readSlot_plain hat, ?_⟩
      have hat' := hat
      rw [enc_tuple, show encTuple vs = (encParts vs (headLen vs)).1 ++ (encParts vs (headLen vs)).2
        from rfl, At_append, encParts_fst_length] at hat'
      exact goodFields_reads cd ks vs off 0 (headLen vs) L hg.2 hd.2 (by simpa using hat'.1) hat'.2
    | .array i _, .array vs, off, L, hg, _, hat => by
      simp only [Good] at hg
      simp only [Reads, hg, readSlot]
      rw [hat.1]
    | .buffer i lead ks, v, off, L, hg, hd, hat => by
      simp only [Good] at hg
      simp only [Reads]
      rw [enc_buffer hd] at hat
      unfold encBytes at hat
      rw [At_append, At_append] at hat
      simp only [length_word] at hat
      exact goodB_reads cd _ v (off + 32) L hg hd hat.1.2
    | .word _, .tuple _, _, _, _, hd, _ | .word _, .array _, _, _, _, hd, _
    | .word _, .bytes _, _, _, _, hd, _ | .word _, .call _ _, _, _, _, hd, _
    | .tuple _ _, .word _, _, _, _, hd, _ | .tuple _ _, .array _, _, _, _, hd, _
    | .tuple _ _, .bytes _, _, _, _, hd, _ | .tuple _ _, .call _ _, _, _, _, hd, _
    | .array _ _, .word _, _, _, _, hd, _ | .array _ _, .tuple _, _, _, _, hd, _
    | .array _ _, .bytes _, _, _, _, hd, _ | .array _ _, .call _ _, _, _, _, hd, _ => by
      simp [Desc] at hd
  termination_by s v => (sizeOf s, 2, sizeOf v)

  theorem goodB_reads (cd : Bytes) : (s : Sh) → (v : Val) → (off : Nat) → (L : Loc) →
      GoodB L s v off → Desc s v → At cd off (content v) → ReadsB cd L s v
    | .buffer i lead [k], .call pre args, off, L, hg, hd, hat => by
      simp only [GoodB] at hg
      simp only [ReadsB]
      refine ⟨by rw [hg.1]; exact readSlot_plain hat, ?_⟩
      simp only [content] at hat
      rw [At_append] at hat
      cases k with
      | word j =>
        rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
        · simp [Desc] at hd
        · cases a with
          | word w =>
            simp [Desc] at hd
            have h2 := hat.2
            rw [hd.1, encTuple_word] at h2
            exact good_reads cd (.word j) (.word w) _ L hg.2 (by simp [Desc]; exact hd.2)
              (by simpa [enc] using h2)
          | _ => simp [Desc] at hd
        · simp [Desc] at hd
      | tuple j ks =>
        rw [Desc] at hd
        have h2 := hat.2
        rw [hd.1] at h2
        exact good_reads cd (.tuple j ks) (.tuple args) _ L hg.2 (by rw [Desc]; exact hd.2)
          (by rw [enc_tuple]; exact h2)
      | _ => simp [Desc] at hd
    | .buffer _ _ [_], .word _, _, _, _, hd, _ | .buffer _ _ [_], .tuple _, _, _, _, hd, _
    | .buffer _ _ [_], .array _, _, _, _, hd, _ | .buffer _ _ [_], .bytes _, _, _, _, hd, _ => by
      simp [GoodB] at *
    | .buffer i lead [], v, off, L, hg, _, hat => by
      simp only [GoodB] at hg
      simp only [ReadsB]
      exact ⟨by rw [hg.1]; exact readSlot_plain hat, by simp [ReadsV]⟩
    | .buffer i lead (k1 :: k2 :: ks), v, off, L, hg, _, hat => by
      simp only [GoodB] at hg
      simp only [ReadsB]
      exact ⟨by rw [hg.1]; exact readSlot_plain hat, goodVariants_reads cd _ _ off L hg.2 hat⟩
    | .word _, _, _, _, hg, _, _ | .tuple _ _, _, _, _, hg, _, _ | .array _ _, _, _, _, hg, _, _ => by
      simp [GoodB] at hg
  termination_by s v => (sizeOf s, 1, sizeOf v)

  theorem goodFields_reads (cd : Bytes) : (ks : List Sh) → (vs : List Val) →
      (off head cursor : Nat) → (L : Loc) → GoodFields L ks vs off head cursor → DescL ks vs →
      At cd (off + head) (encParts vs cursor).1 → At cd (off + cursor) (encParts vs cursor).2 →
      ReadsL cd L ks vs
    | [], [], _, _, _, _, _, _, _, _ => by simp [ReadsL]
    | k :: ks, v :: vs, off, head, cursor, L, hg, hd, hh, ht => by
      rw [DescL] at hd
      simp only [GoodFields] at hg
      simp only [ReadsL]
      cases hs : v.isStatic
      · simp only [hs, Bool.false_eq_true, ite_false] at hg
        rw [encParts_cons_dyn hs, At_append] at hh ht
        simp only [length_word] at hh
        exact ⟨good_reads cd k v _ L hg.1 hd.1 ht.1,
          goodFields_reads cd ks vs off (head + 32) _ L hg.2 hd.2
            (by rw [← Nat.add_assoc]; exact hh.2) (by rw [← Nat.add_assoc]; exact ht.2)⟩
      · simp only [hs, ite_true] at hg
        rw [encParts_cons_static hs] at hh ht
        rw [At_append] at hh
        exact ⟨good_reads cd k v _ L hg.1 hd.1 hh.1,
          goodFields_reads cd ks vs off (head + (enc v).length) cursor L hg.2 hd.2
            (by rw [← Nat.add_assoc]; exact hh.2) ht⟩
    | [], _ :: _, _, _, _, _, _, hd, _, _ | _ :: _, [], _, _, _, _, _, hd, _, _ => by
      simp [DescL] at hd
  termination_by ks vs => (sizeOf ks, 0, sizeOf vs)

  theorem goodVariants_reads (cd : Bytes) : (ks : List Sh) → (b : Bytes) → (off : Nat) →
      (L : Loc) → GoodVariants L ks b off → At cd off b → ReadsV cd L ks b
    | [], _, _, _, _, _ => by simp [ReadsV]
    | k :: ks, b, off, L, hg, hat => by
      simp only [GoodVariants] at hg
      simp only [ReadsV]
      refine ⟨?_, goodVariants_reads cd ks b off L hg.2 hat⟩
      rcases hg.1 with ⟨v, hd, hc, hgb⟩ | ⟨_, hcl⟩
      · exact Or.inl ⟨v, hd, hc, goodB_reads cd k v off L hgb hd (by rw [hc]; exact hat)⟩
      · exact Or.inr hcl
  termination_by ks => (sizeOf ks, 0, 0)
end

/-- **Decoder faithfulness.** On calldata that is the content of a value the
    root describes, after the scan every slot reads exactly the bytes the
    ABI spec assigns to its component, and every variant branch that does
    not fit is cleared. -/
theorem scan_reads (cd : Bytes) (hcd : cd.length < 2 ^ 200) (root : Sh) (v : Val)
    (hb : root.isBuffer = true) (hw : root.WF) (hn : root.ids.Nodup)
    (hd : Desc root v) (hc : content v = cd) :
    (scan cd root).1 = true ∧ ReadsB cd (scan cd root).2 root v := by
  obtain ⟨hok, hg⟩ := scan_locations cd hcd root v hb hw hn hd hc
  exact ⟨hok, goodB_reads cd root v 0 _ hg hd
    (by rw [hc]; simpa using At_take cd 0 cd.length (by omega))⟩

end DecoderFaithfulness.Scan
