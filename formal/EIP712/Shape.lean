import EIP712.Digest
import DecoderFaithfulness.Main

/-!
# Shapes of the evaluator against type trees of the encoder

The evaluator (`evaluator-next`) describes calldata by a shape tree
(`DecoderFaithfulness.Scan.Sh`); the encoder walks a type tree (`TN`, built
by `_toTree` from the call's `types`). `ShapeOf t s`: the shape `s`
follows the type tree `t`, member by member: an atomic member is a `Word`,
`bytes` / `string` an opaque `Buffer`, a struct or `T[k]` a `Tuple` of its
members, `T[]` an `Array` of its element.

`readV_desc`: on the ABI encoding of any value `u` the shape describes
(`Desc s u`), the encoder's walk of `t` reads `toV u`: the same value, as
the encoder sees it (words, `bytes` contents, lists of members). So the
value the evaluator's slots read (`faithful_reading`) and the value the
encoder hashes are one and the same.
-/

namespace EIP712
open DecoderFaithfulness
open DecoderFaithfulness.Scan (Sh Desc DescL DescAll content)

mutual
  /-- The shape follows the type tree. -/
  inductive ShapeOf : TN → Sh → Prop
    | word {th i} : ShapeOf ⟨.Word, [], th⟩ (.word i)
    | bytes {th i lead} : ShapeOf ⟨.Buffer, [], th⟩ (.buffer i lead [])
    | tuple {cs th i ks} : cs ≠ [] → ShapeOfL cs ks → ShapeOf ⟨.Tuple, cs, th⟩ (.tuple i ks)
    | array {l th i e} : th = zeros 32 → ShapeOf l e → ShapeOf ⟨.Array, [l], th⟩ (.array i e)

  inductive ShapeOfL : List TN → List Sh → Prop
    | nil : ShapeOfL [] []
    | cons {t ts s ss} : ShapeOf t s → ShapeOfL ts ss → ShapeOfL (t :: ts) (s :: ss)
end

mutual
  /-- An ABI value as the encoder reads it. -/
  def toV : Val → V
    | .word w => .atom w
    | .bytes b => .dyn b
    | .tuple vs => .list (toVL vs)
    | .array vs => .list (toVL vs)
    | .call pre args => .dyn (pre ++ encTuple args)
  def toVL : List Val → List V
    | [] => []
    | v :: vs => toV v :: toVL vs
end

theorem toVL_length : ∀ vs : List Val, (toVL vs).length = vs.length
  | [] => rfl
  | _ :: vs => by simp [toVL, toVL_length vs]

theorem toVL_get : ∀ (vs : List Val) (k : Nat) (h : k < (toVL vs).length),
    (toVL vs)[k] = toV (vs[k]'(by rw [toVL_length] at h; exact h))
  | [], _, h => by simp [toVL] at h
  | v :: vs, 0, _ => by simp [toVL]
  | v :: vs, k + 1, h => by
    simp only [toVL, List.getElem_cons_succ]
    exact toVL_get vs k _

theorem ShapeOfL.length : ∀ {ts ss}, ShapeOfL ts ss → ts.length = ss.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [ShapeOfL.length h]

theorem ShapeOfL.get : ∀ {ts ss}, ShapeOfL ts ss → ∀ k (h1 : k < ts.length) (h2 : k < ss.length),
    ShapeOf ts[k] ss[k]
  | _, _, .nil, _, h, _ => by simp at h
  | _, _, .cons h _, 0, _, _ => by simpa using h
  | _, _, .cons _ hs, k + 1, h1, h2 => by
    simpa using ShapeOfL.get hs k (by simp at h1; omega) (by simp at h2; omega)

theorem descL_length : ∀ {ks : List Sh} {vs : List Val}, DescL ks vs → ks.length = vs.length
  | [], [], _ => rfl
  | _ :: ks, _ :: vs, h => by
    rw [Scan.DescL] at h; simp [descL_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Scan.DescL] at h

theorem descL_get : ∀ {ks : List Sh} {vs : List Val}, DescL ks vs →
    ∀ k (h1 : k < ks.length) (h2 : k < vs.length), Desc ks[k] vs[k]
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, h, 0, _, _ => by rw [Scan.DescL] at h; simpa using h.1
  | _ :: ks, _ :: vs, h, k + 1, h1, h2 => by
    rw [Scan.DescL] at h
    simpa using descL_get h.2 k (by simp at h1; omega) (by simp at h2; omega)
  | _ :: _, [], h, _, _, _ => by simp [Scan.DescL] at h

theorem descAll_get (e : Sh) : ∀ {vs : List Val}, DescAll e vs →
    ∀ k (h : k < vs.length), Desc e vs[k]
  | [], _, _, h => by simp at h
  | _ :: _, h, 0, _ => by rw [Scan.DescAll] at h; simpa using h.1
  | _ :: vs, h, k + 1, hk => by
    rw [Scan.DescAll] at h; simpa using descAll_get e h.2 k (by simp at hk; omega)

theorem sizeOf_getElem_lt' (vs : List Val) (k : Nat) (hk : k < vs.length) :
    sizeOf vs[k] < 1 + sizeOf vs := by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  omega

/-- The value a shape describes takes the encoder's inline slot. -/
theorem inlineSize_shape :
    ∀ (n : Nat) {t : TN} {s : Sh} {u : Val}, sizeOf u < n → ShapeOf t s → Desc s u →
    inlineSize t = some (sz u) ∧ 32 ≤ (enc u).length
  | 0, _, _, _, h, _, _ => by omega
  | n + 1, t, s, u, hn, hs, hd => by
    refine ⟨?_, Scan.enc_ge32 s u hd⟩
    cases hs with
    | word =>
      cases u with
      | word w =>
        simp [Scan.Desc] at hd
        simp [inlineSize, sz, Val.isStatic, enc, hd]
      | _ => simp [Scan.Desc] at hd
    | bytes =>
      cases u with
      | bytes b => simp [inlineSize, sz, Val.isStatic]
      | _ => simp [Scan.Desc] at hd
    | array =>
      cases u with
      | array vs => simp [inlineSize, sz, Val.isStatic]
      | _ => simp [Scan.Desc] at hd
    | @tuple cs th i ks hne hks =>
      cases u with
      | tuple vs =>
        rw [Scan.Desc] at hd
        obtain ⟨_, hdl⟩ := hd
        have hl1 := ShapeOfL.length hks
        have hl2 := descL_length hdl
        have hk : ∀ k (h1 : k < cs.length) (h2 : k < vs.length),
            inlineSize cs[k] = some (sz vs[k]) ∧ 32 ≤ (enc vs[k]).length := fun k h1 h2 =>
          inlineSize_shape n (by
              have := sizeOf_getElem_lt' vs k h2
              simp only [Val.tuple.sizeOf_spec] at hn; omega)
            (ShapeOfL.get hks k h1 (by omega)) (descL_get hdl k (by omega) h2)
        have hsz := inlineSizeL_eq cs vs (by omega) hk 0
        have hvne : vs ≠ [] := by
          intro e; subst e; simp at hl2; rw [hl2] at hl1; simp at hl1; exact hne (by
            cases cs <;> simp_all)
        obtain ⟨hs1, _⟩ := tuple_slot vs hvne (fun u hu => by
          obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hu
          exact (hk k (by omega) hk').2)
        simp only [inlineSize, show (Encoding.Tuple = Encoding.Buffer) = False by simp,
          show (Encoding.Tuple = Encoding.Array) = False by simp,
          show (Encoding.Tuple = Encoding.Word) = False by simp, or_self, ite_false,
          ne_eq, not_true_eq_false, hne, false_or, hsz, hs1]
      | _ => simp [Scan.Desc] at hd

/-- **The encoder reads the value the shape describes.** On the ABI
    encoding of any value `u` a shape `s` following the type tree `t`
    describes, the encoder's walk of `t` reads `toV u`. -/
theorem readV_desc (data : Bytes) (hlen : data.length < 2 ^ 255) :
    ∀ (fuel : Nat) {t : TN} {s : Sh} {u : Val} (loc : Nat), ShapeOf t s → Desc s u →
    t.height ≤ fuel → At data loc (enc u) → readV data fuel t loc = some (toV u)
  | 0, t, _, _, _, _, _, hf, _ => by cases t; simp [TN.height] at hf
  | fuel + 1, t, s, u, loc, hs, hd, hf, hat => by
    cases hs with
    | word =>
      cases u with
      | word w =>
        simp [Scan.Desc] at hd
        simp only [enc] at hat
        simp only [readV, ite_true, wordAt]
        have hb := hat.bound
        rw [if_neg (by omega)]
        have := take_of_At hat
        rw [hd] at this
        simp [this, toV]
      | _ => simp [Scan.Desc] at hd
    | bytes =>
      cases u with
      | bytes b =>
        have hat' : At data loc (encBytes b) := by simpa only [enc] using hat
        have hcb := At_content hat'
        unfold encBytes at hat'
        obtain ⟨hwb', -⟩ := At_append.mp hat'
        obtain ⟨hw, -⟩ := At_append.mp hwb'
        have hwb : loc + 32 ≤ data.length := by
          have := hw.bound; simp only [length_word] at this; exact this
        have hbb := hcb.bound
        have hbl : b.length < 2 ^ 256 := by
          have : (2 : Nat) ^ 255 < 2 ^ 256 := by decide
          omega
        have htw : (data.drop loc).take 32 = word b.length := by
          have := take_of_At hw; rwa [length_word] at this
        simp only [readV, show (Encoding.Buffer = Encoding.Word) = False by simp, ite_false,
          ite_true, wordAt]
        rw [if_neg (by omega), htw]
        simp only
        rw [wordVal_word _ hbl, if_neg (by omega),
          show loc + 32 + b.length - (loc + 32) = b.length by omega, take_of_At hcb]
        rfl
      | _ => simp [Scan.Desc] at hd
    | @array l th i e hth hle =>
      cases u with
      | array vs =>
        rw [Scan.Desc] at hd
        have hat' : At data loc (word vs.length ++ encTuple vs) := by rwa [enc_array] at hat
        obtain ⟨hw, ht⟩ := At_append.mp hat'
        rw [length_word] at ht
        have hk32 : ∀ k (hk : k < vs.length),
            inlineSize l = some (sz vs[k]) ∧ 32 ≤ (enc vs[k]).length :=
          fun k hk => inlineSize_shape (sizeOf vs[k] + 1) (by omega) hle (descAll_get e hd k hk)
        have hcount : vs.length < 2 ^ 256 := by
          have hc := headLen_ge_count vs (by
            intro u hu
            obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hu
            exact (hk32 k hk').2)
          have := encTuple_length_ge vs
          have := ht.bound
          have : (2 : Nat) ^ 255 < 2 ^ 256 := by decide
          omega
        have hwb : loc + 32 ≤ data.length := by
          have := hw.bound; simp only [length_word] at this; exact this
        have htw : (data.drop loc).take 32 = word vs.length := by
          have := take_of_At hw; rwa [length_word] at this
        have hfl : l.height ≤ fuel := by
          have := TN.height_le_of_mem (c := l) (cs := [l]) (by simp)
          rw [TN.height_mk] at hf; omega
        simp only [readV, show (Encoding.Array = Encoding.Word) = False by simp,
          show (Encoding.Array = Encoding.Buffer) = False by simp, ite_false, ite_true, wordAt,
          hth, ne_eq, not_true_eq_false]
        rw [if_neg (by omega), htw]
        simp only [List.length_singleton, ne_eq, not_true_eq_false, ite_false]
        rw [wordVal_word _ hcount]
        obtain ⟨h1, h2, h3⟩ := At_encTuple ht
        have hlv := toVL_length vs
        rw [readLoop_eq data hlen (readV data fuel) [l] true (loc + 32) vs (toVL vs) 0 0
          (headLen vs) hlv.symm (by
            intro k hk hk'
            simp only [ite_true, List.getD_cons_zero]
            refine ⟨(hk32 k hk).1, (hk32 k hk).2, fun l' hl'' => ?_⟩
            rw [toVL_get]
            exact readV_desc data hlen fuel l' hle (descAll_get e hd k hk) hfl hl'') h1 h2 h3]
        rfl
      | _ => simp [Scan.Desc] at hd
    | @tuple cs th i ks hne hks =>
      cases u with
      | tuple vs =>
        rw [Scan.Desc] at hd
        obtain ⟨_, hdl⟩ := hd
        have hat' : At data loc (encTuple vs) := by rwa [enc_tuple] at hat
        have hl1 := ShapeOfL.length hks
        have hl2 := descL_length hdl
        have hlv := toVL_length vs
        simp only [readV, show (Encoding.Tuple = Encoding.Word) = False by simp,
          show (Encoding.Tuple = Encoding.Buffer) = False by simp,
          show (Encoding.Tuple = Encoding.Array) = False by simp, ite_false, ite_true]
        obtain ⟨h1, h2, h3⟩ := At_encTuple hat'
        rw [show cs.length = vs.length by omega]
        rw [readLoop_eq data hlen (readV data fuel) cs false loc vs (toVL vs) 0 0 _ hlv.symm (by
            intro k hk hk'
            simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
            have hg : cs.getD k default = cs[k]'(by omega) := by
              simp [List.getD_eq_getElem?_getD, show k < cs.length by omega]
            rw [hg]
            have hsk := ShapeOfL.get hks k (by omega) (by omega)
            have hdk := descL_get hdl k (by omega) hk
            have hsz := inlineSize_shape (sizeOf vs[k] + 1) (by omega) hsk hdk
            refine ⟨hsz.1, hsz.2, fun l' hl'' => ?_⟩
            rw [toVL_get]
            have hfl : (cs[k]'(by omega)).height ≤ fuel := by
              have := TN.height_le_of_mem (List.getElem_mem (show k < cs.length by omega))
              rw [TN.height_mk] at hf; omega
            exact readV_desc data hlen fuel l' hsk hdk hfl hl'') h1 h2 h3]
        rfl
      | _ => simp [Scan.Desc] at hd

end EIP712
