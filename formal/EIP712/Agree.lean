import EIP712.Canonical
import DecoderFaithfulness.Integrity

/-!
# Roles (evaluator-next) reads exactly what the library hashes

`evaluator-next` scans the calldata once against the permission's shape
(`AbiScanner.scan`), and every rule reads only the location slots the scan
recorded (`Calldata` operands, `Some` / `Every` elements, `Slice` windows).
`DecoderFaithfulness` proves what the scan does, for every shape `Integrity`
accepts (`shapesOK`):

* `strict_reading`: it accepts exactly the calldata that is the content of a
  value the shape describes (the standard ABI encoding, nothing else);
* `faithful_reading`: on such calldata every slot reads exactly the
  encoding of the component its shape node stands for (`Reads`).

The composition for `signTypedMessage`, with a shape that follows the type
trees (`SignShape`, what an `allowSignTypedMessage` authoring produces):

1. the scan accepted ⇒ the calldata is `sel ++ encTuple [domain, message,
   types]` for argument values the shape describes (`strict_reading`);
2. ⇒ the library's fallback decodes exactly those arguments
   (`fallback_canonical`), and the encoder reads exactly those values
   (`readV_desc`);
3. ⇒ every slot Roles' rules read is the encoding of a component of the
   value the encoder reads, at the same path (`faithful_reading`,
   `member_agree`), array elements included (`element_agree`), and a `Slice`
   reads a window of it (`slice_window`).

So no "any calldata" view and no Zip-slot reasoning remain: the evaluator
only runs rules on canonical calldata, and there both sides read one value.
-/

namespace EIP712
open DecoderFaithfulness
open DecoderFaithfulness.Scan (Sh Desc DescL DescAll content paramsVal Reads ReadsB ReadsL ReadsV
  readSlot scan scanElement Slot Loc FNode shapesOK build)

/-! ## The permission's shape -/

/-- `TypeNodeFlat` as a shape: a `Tuple` of three `Word`s. -/
def TypesElem : Sh → Prop
  | .tuple _ [.word _, .word _, .word _] => True
  | _ => False

/-- The shape of a `signTypedMessage` permission (any selector) for the
    type trees `td` (`EIP712Domain`) and `tm` (the primary type): the
    calldata root (4 leading bytes) with a `Tuple` of the three parameters:
    `domain` and `message` normal `Buffer`s (nested calldata with no leading
    bytes) whose `Tuple` follows the type tree, and `types` an `Array` of
    `TypeNodeFlat`. This is what an evaluator-next authoring of
    `allowSignTypedMessage` produces; its rules pin `types`. -/
def SignShape (root : Sh) (td tm : TN) : Prop :=
  ∃ i0 i1 iD jD ksD iM jM ksM iT eT,
    root = .buffer i0 4 [.tuple i1 [.buffer iD 0 [.tuple jD ksD], .buffer iM 0 [.tuple jM ksM],
      .array iT eT]] ∧
    ShapeOf td (.tuple jD ksD) ∧ ShapeOf tm (.tuple jM ksM) ∧ TypesElem eT

theorem tnf_of_desc {e : Sh} (he : TypesElem e) {v : Val} (hd : Desc e v) : IsTNF v := by
  unfold TypesElem at he
  split at he
  · cases v with
    | tuple vs =>
      rw [Scan.Desc] at hd
      obtain ⟨_, hl⟩ := hd
      rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Scan.DescL] at hl
      cases a <;> cases b <;> cases c <;> simp_all [Scan.Desc, IsTNF]
    | _ => simp [Scan.Desc] at hd
  · exact absurd he id

/-- The value a `SignShape` root describes: the selector, the members of
    `domain` and `message`, the elements of `types`. -/
theorem sign_value {root : Sh} {td tm : TN} (hfit : SignShape root td tm) {v : Val}
    (hd : Desc root v) :
    ∃ sel ds ms ts jD ksD jM ksM, v = .call sel [.call [] ds, .call [] ms, .array ts] ∧
      sel.length = 4 ∧ ShapeOf td (.tuple jD ksD) ∧ ShapeOf tm (.tuple jM ksM) ∧
      Desc (.tuple jD ksD) (.tuple ds) ∧ Desc (.tuple jM ksM) (.tuple ms) ∧
      (∀ t ∈ ts, IsTNF t) := by
  obtain ⟨i0, i1, iD, jD, ksD, iM, jM, ksM, iT, eT, rfl, hsd, hsm, he⟩ := hfit
  cases v with
  | call sel args =>
    simp only [Scan.Desc] at hd
    obtain ⟨hsel, _, hargs⟩ := hd
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Scan.DescL] at hargs
    obtain ⟨ha, hb, hc⟩ := hargs
    cases a with
    | call pa as =>
      simp only [Scan.Desc] at ha
      obtain ⟨hpa, hna, hda⟩ := ha
      cases b with
      | call pb bs =>
        simp only [Scan.Desc] at hb
        obtain ⟨hpb, hnb, hdb⟩ := hb
        cases c with
        | array ts =>
          simp only [Scan.Desc] at hc
          have hpa' : pa = [] := List.eq_nil_of_length_eq_zero hpa
          have hpb' : pb = [] := List.eq_nil_of_length_eq_zero hpb
          subst hpa' hpb'
          refine ⟨sel, as, bs, ts, jD, ksD, jM, ksM, rfl, hsel, hsd, hsm,
            by rw [Scan.Desc]; exact ⟨hna, hda⟩, by rw [Scan.Desc]; exact ⟨hnb, hdb⟩,
            fun t ht => ?_⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
          exact tnf_of_desc he (descAll_get eT hc k hk)
        | _ => simp [Scan.Desc] at hc
      | _ => simp [Scan.Desc] at hb
    | _ => simp [Scan.Desc] at ha
  | _ => simp [Scan.Desc] at hd

/-! ## The composition -/

/-- **Roles and the library read one value.** For a shape `Integrity`
    accepts that follows the type trees `td`, `tm` (`SignShape`): when the
    scan accepts the calldata (Roles' rules only run then), the calldata is
    the standard encoding of a call `signTypedMessage(domain, message, types)`
    whose `domain` and `message` members are `ds`, `ms`; every location slot
    reads exactly the encoding of its component of that call
    (`faithful_reading`); the library's fallback decodes exactly the contents
    `encTuple ds`, `encTuple ms` and the type nodes `typesOf ts`; and the
    encoder's walks of `td`, `tm` read exactly `toV (.tuple ds)`,
    `toV (.tuple ms)`. -/
theorem sign_agree (ns : Array FNode) (hok : shapesOK ns) {td tm : TN}
    (hfit : SignShape (build ns 0) td tm) (cd : Bytes) (hcd : cd.length < 2 ^ 200)
    (hscan : (scan cd (build ns 0)).1 = true) :
    ∃ sel ds ms ts jD ksD jM ksM,
      cd = signCall sel ds ms ts ∧ sel.length = 4 ∧
      ShapeOf td (.tuple jD ksD) ∧ ShapeOf tm (.tuple jM ksM) ∧
      Desc (.tuple jD ksD) (.tuple ds) ∧ Desc (.tuple jM ksM) (.tuple ms) ∧
      (∀ t ∈ ts, IsTNF t) ∧
      ReadsB cd (scan cd (build ns 0)).2 (build ns 0)
        (.call sel [.call [] ds, .call [] ms, .array ts]) ∧
      fallbackArgs cd = some ((132, (encTuple ds).length),
        (132 + (enc (.call [] ds)).length, (encTuple ms).length), typesOf ts) ∧
      argBytes cd 132 (encTuple ds).length = encTuple ds ∧
      argBytes cd (132 + (enc (.call [] ds)).length) (encTuple ms).length = encTuple ms ∧
      readV (encTuple ds) td.height td 0 = some (toV (.tuple ds)) ∧
      readV (encTuple ms) tm.height tm 0 = some (toV (.tuple ms)) := by
  obtain ⟨v, hd, hc⟩ := (Scan.strict_reading ns hok cd hcd).mp hscan
  obtain ⟨_, hreads⟩ := Scan.faithful_reading ns hok cd hcd v hd hc
  obtain ⟨sel, ds, ms, ts, jD, ksD, jM, ksM, rfl, hsel, hsd, hsm, hdd, hdm, hts⟩ :=
    sign_value hfit hd
  have hcd' : cd = signCall sel ds ms ts := by rw [← hc]; rfl
  subst hcd'
  obtain ⟨hargs, hX, hY⟩ := fallback_canonical sel ds ms ts hsel hts hcd
  have hlenX : (encTuple ds).length < 2 ^ 255 := by
    have : (encTuple ds).length ≤ (signCall sel ds ms ts).length := by
      rw [← hX]; unfold argBytes; simp; omega
    have : (2 : Nat) ^ 200 < 2 ^ 255 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  have hlenY : (encTuple ms).length < 2 ^ 255 := by
    have : (encTuple ms).length ≤ (signCall sel ds ms ts).length := by
      rw [← hY]; unfold argBytes; simp; omega
    have : (2 : Nat) ^ 200 < 2 ^ 255 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  refine ⟨sel, ds, ms, ts, jD, ksD, jM, ksM, rfl, hsel, hsd, hsm, hdd, hdm, hts, hreads, hargs, hX,
    hY, ?_, ?_⟩
  · exact readV_desc _ hlenX _ 0 hsd hdd (Nat.le_refl _) (by rw [enc_tuple]; simp [At])
  · exact readV_desc _ hlenY _ 0 hsm hdm (Nat.le_refl _) (by rw [enc_tuple]; simp [At])

/-- **The library signs the EIP-712 digest of the values Roles reads.**
    With `sign_agree`'s hypotheses, when the `types` the call carries build
    the trees `td`, `tm` (they do when the rules pin `types` to them) and
    those are the type trees of `EIP712Domain` and the primary type
    (`Lay`), the library's fallback signs the EIP-712 digest (`EIP712.digest`)
    of exactly the `domain` and `message` values whose components Roles' slots
    read. -/
theorem sign_digest (K : Bytes → Bytes) (defs : Defs) (primary : String)
    (ns : Array FNode) (hok : shapesOK ns) {td tm : TN} (hfit : SignShape (build ns 0) td tm)
    (cd : Bytes) (hcd : cd.length < 2 ^ 200) (hscan : (scan cd (build ns 0)).1 = true)
    (hl0 : Lay K defs (.struct "EIP712Domain") td) (hl1 : Lay K defs (.struct primary) tm) :
    ∃ sel ds ms ts, cd = signCall sel ds ms ts ∧
      ReadsB cd (scan cd (build ns 0)).2 (build ns 0)
        (.call sel [.call [] ds, .call [] ms, .array ts]) ∧
      (toTree (typesOf ts) ((typesOf ts).length + 1) 0 = some td →
        toTree (typesOf ts) ((typesOf ts).length + 1) 1 = some tm →
        fallbackDigest K cd = some (digest K defs primary (toV (.tuple ds)) (toV (.tuple ms)))) := by
  obtain ⟨sel, ds, ms, ts, jD, ksD, jM, ksM, hcd', _, _, _, _, _, _, hreads, hargs, hX, hY, hrd,
    hrm⟩ := sign_agree ns hok hfit cd hcd hscan
  refine ⟨sel, ds, ms, ts, hcd', hreads, fun h0 h1 => ?_⟩
  have hroot : ∀ {ty : String} {t : TN}, Lay K defs (.struct ty) t →
      t.encoding = .Tuple ∧ t.typeHash ≠ zeros 32 := by
    intro ty t hl; cases hl with | struct _ _ _ hth => exact ⟨rfl, hth⟩
  have hs : ∀ {ty : String} {t : TN} {index : Nat} {data : Bytes} {v : Val},
      toTree (typesOf ts) ((typesOf ts).length + 1) index = some t →
      Lay K defs (.struct ty) t → readV data t.height t 0 = some (toV v) →
      hashStructE K data (typesOf ts) index = some (encV K defs (.struct ty) (toV v)) := by
    intro ty t index data v ht hl hr
    unfold hashStructE
    rw [if_neg (by have := toTree_lt ht; omega), ht]
    simp only
    rw [if_neg (by rintro (h | h); exact h (hroot hl).1; exact (hroot hl).2 h),
      hashField_spec K defs data _ 0 hl, hr]
    rfl
  unfold fallbackDigest
  rw [hargs]
  simp only
  rw [hX, hY]
  unfold hashTypedMessage
  rw [hs h0 hl0 hrd, hs h1 hl1 hrm]
  simp [digest, hashStruct, List.append_assoc]

/-! ## Members -/

/-- `V.at v p`: the component of an encoder value at a path of member /
    element indices. -/
def V.at : V → List Nat → Option V
  | v, [] => some v
  | .list vs, k :: p => match vs[k]? with
    | some u => u.at p
    | none => none
  | _, _ :: _ => none

/-- `SubAt t s u p t' s' u'`: following the path `p` of struct / `T[k]`
    members from the type tree `t`, its shape `s` and the value `u` reaches
    `t'`, `s'`, `u'`. -/
inductive SubAt : TN → Sh → Val → List Nat → TN → Sh → Val → Prop
  | here {t s u} : SubAt t s u [] t s u
  | field {cs th i ks vs p t' s' u'} (k : Nat) : k < vs.length →
      SubAt (cs.getD k default) (ks.getD k default) (vs.getD k default) p t' s' u' →
      SubAt ⟨.Tuple, cs, th⟩ (.tuple i ks) (.tuple vs) (k :: p) t' s' u'

theorem readsL_get : ∀ {cd : Bytes} {L : Loc} {ks : List Sh} {vs : List Val}, ReadsL cd L ks vs →
    ∀ k (h1 : k < ks.length) (h2 : k < vs.length), Reads cd L ks[k] vs[k]
  | _, _, [], _, _, _, h, _ => by simp at h
  | _, _, _ :: _, _ :: _, h, 0, _, _ => by rw [Scan.ReadsL] at h; simpa using h.1
  | cd, L, _ :: ks, _ :: vs, h, k + 1, h1, h2 => by
    rw [Scan.ReadsL] at h
    simpa using readsL_get h.2 k (by simp at h1; omega) (by simp at h2; omega)
  | _, _, _ :: _, [], h, _, _, _ => by simp [Scan.ReadsL] at h

/-- **Every member Roles reads is the member the encoder reads**, at the
    same path: below a struct (or `T[k]`) whose shape follows its type tree
    and whose slots read the value `u` (`Reads`, from `faithful_reading`),
    the member at path `p` has a shape following its type tree, its slots
    read the component `u'` of `u` at `p`, and the encoder's value at `p` is
    `toV u'`. -/
theorem member_agree (cd : Bytes) (L : Loc) {t : TN} {s : Sh} {u : Val} {p : List Nat}
    {t' : TN} {s' : Sh} {u' : Val} (hsub : SubAt t s u p t' s' u') :
    ShapeOf t s → Desc s u → Reads cd L s u →
    ShapeOf t' s' ∧ Desc s' u' ∧ Reads cd L s' u' ∧ (toV u).at p = some (toV u') := by
  induction hsub with
  | here => intro hs hd hr; exact ⟨hs, hd, hr, rfl⟩
  | @field cs th i ks vs p t' s' u' k hk _ ih =>
    intro hs hd hr
    cases hs with
    | tuple hne hks =>
      rw [Scan.Desc] at hd
      obtain ⟨_, hdl⟩ := hd
      rw [Scan.Reads] at hr
      obtain ⟨_, hrl⟩ := hr
      have hl1 := ShapeOfL.length hks
      have hl2 := descL_length hdl
      have hgc : cs.getD k default = cs[k]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show k < cs.length by omega]
      have hgk : ks.getD k default = ks[k]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show k < ks.length by omega]
      have hgv : vs.getD k default = vs[k] := by simp [List.getD_eq_getElem?_getD, hk]
      obtain ⟨h1, h2, h3, h4⟩ := ih (by rw [hgc, hgk]; exact ShapeOfL.get hks k (by omega) (by omega))
        (by rw [hgk, hgv]; exact descL_get hdl k (by omega) hk)
        (by rw [hgk, hgv]; exact readsL_get hrl k (by omega) hk)
      refine ⟨h1, h2, h3, ?_⟩
      simp only [toV, V.at]
      rw [List.getElem?_eq_getElem (by rw [toVL_length]; exact hk), toVL_get]
      simp only [hgv] at h4
      exact h4

/-- A `Word` member: Roles' slot reads the word the encoder hashes. -/
theorem member_word (cd : Bytes) (L : Loc) {t : TN} {s : Sh} {u : Val} (hs : ShapeOf t s)
    (he : t.encoding = .Word) (hd : Desc s u) (hr : Reads cd L s u) :
    ∃ w i, s = .word i ∧ u = .word w ∧ readSlot cd (L i) = some w ∧ toV u = .atom w := by
  cases hs with
  | word =>
    rename_i i
    cases u with
    | word w => rw [Scan.Reads] at hr; exact ⟨w, i, rfl, rfl, by simpa [enc] using hr, rfl⟩
    | _ => simp [Scan.Desc] at hd
  | _ => simp at he

/-- A `bytes` / `string` member: Roles' slot reads exactly the bytes the
    encoder hashes (`keccak256` of them). -/
theorem member_bytes (cd : Bytes) (L : Loc) {t : TN} {s : Sh} {u : Val} (hs : ShapeOf t s)
    (he : t.encoding = .Buffer) (hd : Desc s u) (hr : Reads cd L s u) :
    ∃ b i lead, s = .buffer i lead [] ∧ u = .bytes b ∧ readSlot cd (L i) = some b ∧
      toV u = .dyn b := by
  cases hs with
  | bytes =>
    rename_i i lead
    cases u with
    | bytes b =>
      simp only [Scan.Reads, Scan.ReadsB] at hr
      exact ⟨b, i, lead, rfl, rfl, by simpa [content] using hr.1, rfl⟩
    | _ => simp [Scan.Desc] at hd
  | _ => simp at he

/-! ## Array elements (`Some`, `Every`) -/

/-- **Elements.** What `Some` / `Every` read at index `k` of an array member
    (`scanArrayElement`, from the start `start` the array's slot holds, or
    a `Slice` narrowed it to): the slots of the element's shape read element
    `start + k` of the array, which is element `start + k` of the value the
    encoder reads. -/
theorem element_agree (cd : Bytes) (hcd : cd.length < 2 ^ 200) {l : TN} {e : Sh} (vs : List Val)
    (off start k : Nat) (L : Loc) (hs : ShapeOf l e) (hw : e.WF) (hn : e.ids.Nodup)
    (hd : DescAll e vs) (hat : Scan.At cd off (enc (.array vs))) (hk : start + k < vs.length) :
    Reads cd (scanElement cd e off (enc (.array vs)).length start k L) e vs[start + k] ∧
      (toV (.array vs)).at [start + k] = some (toV vs[start + k]) := by
  obtain ⟨hg, hat'⟩ := Scan.scanElement_good cd hcd e vs off start k L hw hn hd hat hk
  refine ⟨Scan.good_reads cd e _ _ _ hg (descAll_get e hd _ hk) hat', ?_⟩
  simp only [toV, V.at]
  rw [List.getElem?_eq_getElem (by rw [toVL_length]; exact hk), toVL_get]

/-! ## `Slice` -/

/-- `Slice.narrow` on a location slot, with its bounds resolved (`_bounds`:
    negative indices counted from the end, `0 ≤ start ≤ end ≤ length`): a
    calldata slot narrowed to bytes `[st, en)`, an array slot to elements
    `[start + st, start + en)`. -/
def narrowSlot : Slot → Nat → Nat → Option Slot
  | .set off len start stop _, st, en =>
    if st ≤ en ∧ en ≤ stop - start then some (.set off len (start + st) (start + en) true) else none
  | .unset, _, _ => none

/-- **A sliced read is a window of the member.** A `Slice` of a `Word` or
    `Buffer` slot that reads `bs` reads bytes `[st, en)` of `bs`. With
    `member_word` / `member_bytes`: a window of the word, or of the bytes,
    the encoder hashes. (A `Slice` of an `Array` slot narrows the element
    range; `element_agree` reads from its `start`.) -/
theorem slice_window (cd : Bytes) (off len st en : Nat) (bs : Bytes) (sl : Slot)
    (hr : readSlot cd (.plain off len) = some bs)
    (hn : narrowSlot (.plain off len) st en = some sl) :
    readSlot cd sl = some ((bs.drop st).take (en - st)) := by
  simp only [narrowSlot] at hn
  split at hn
  · rename_i hb
    simp only [Option.some.injEq] at hn
    simp only [readSlot, Option.some.injEq] at hr
    subst hn hr
    simp only [readSlot, List.drop_take, List.take_take, List.drop_drop, Option.some.injEq,
      Nat.zero_add]
    rw [show min (en - st) (len - st) = en - st by simp at hb; omega]
  · simp at hn

/-! ## The `types` argument -/

/-- The type nodes in the bytes a `types` slot reads (`enc` of the array:
    the count word, then three words per element), decoded as the
    library's fallback decodes them. -/
def typesOfEnc (bs : Bytes) : List TNF := typesAt bs 32 (wordVal (bs.take 32))

/-- **The type nodes the library hashes are those in the bytes Roles'
    `types` slot reads.** -/
theorem typesOf_enc (ts : List Val) (hts : ∀ t ∈ ts, IsTNF t) (hlen : ts.length < 2 ^ 256) :
    typesOfEnc (enc (.array ts)) = typesOf ts := by
  unfold typesOfEnc
  rw [enc_array, encTuple_tnf ts hts]
  have h32 : (word ts.length ++ (ts.map enc).flatten).take 32 = word ts.length := by
    rw [List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  rw [h32, wordVal_word _ hlen]
  apply typesAt_canonical ts hts
  have := At_shift (At_self' (word ts.length ++ (ts.map enc).flatten))
  simpa using this

end EIP712
