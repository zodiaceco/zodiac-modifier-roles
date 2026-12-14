import EndToEnd.Hashes
import EIP712.Agree

/-!
# What `SignTypedMessageLib` reads, against what Roles checked

Ported to `evaluator-next` (`contracts-v3-next`, `cad7518b`). Roles checks the
calldata by scanning it against the permission's shape (`AbiScanner.scan`)
and reading location slots; the library reads the same calldata with
Solidity's ABI decoder (`signMessage(bytes)`, `personalSign(bytes)`) or by
hand (the `signTypedMessage` fallback). The scan only accepts the standard
ABI encoding (`strict_reading`), and there every slot reads the encoding of
its component (`faithful_reading`). So "Roles' reader and the library's
decoder agree" reduces to: on canonical calldata, the library decodes the
spec value. These theorems prove it, and state what a pin gives.

A pin is a rule `Equal(Calldata operand on the argument's shape node,
Literal)` under `And` / `Or`; the lemma that a passing evaluation makes that
slot read a pinned value (`pinsArg_sound`, library `Evaluate`) is built
separately. The theorems below take its conclusion as hypothesis: "the slot
of shape node `k` reads a pinned value".

* `route_bytes`: under a shape `(bytes)` with the argument an opaque
  `Buffer`, the message Solidity's decoder hands `signMessage` /
  `personalSign` is exactly what Roles' slot reads; so if that slot reads a
  pinned message, the library signs a pinned message.
* `route_types`: under the `signTypedMessage` shape (`EIP712.SignShape`),
  the type nodes the hand-written fallback hashes are those in the bytes
  Roles' `types` slot reads.
* `route_typed`: so a typed-message permission with pinned `types`
  produces a `RoleTx` digest only if a pinned value has the `RoleTx` type
  hash at `types[1]`, unless keccak256 collides.
-/

namespace EndToEnd
open DecoderFaithfulness
open DecoderFaithfulness.Scan (Sh Desc DescL readSlot scan FNode shapesOK build)

/-! ## `bytes` arguments -/

/-- Solidity's ABI decoder (coder v2) for `f(bytes calldata message)`:
    `abi_decode_tuple_t_bytes_calldata_ptr` and
    `abi_decode_t_bytes_calldata_ptr`. `none` is a revert. -/
def solDecodeBytes (data : Bytes) : Option Bytes :=
  if data.length < 4 + 32 then none else
  let off := EIP712.load data 4
  if off > 2 ^ 64 - 1 then none else
  let p := 4 + off
  if ¬ (p + 31 < data.length) then none else
  let len := EIP712.load data p
  if len > 2 ^ 64 - 1 then none else
  if p + 32 + len > data.length then none else
  some ((data.drop (p + 32)).take len)

/-- The shape of `f(bytes message)` with the message an opaque `Buffer`
    (slot `k`). -/
def BytesShape (root : Sh) (k : Nat) : Prop :=
  ∃ i j lead, root = .buffer i 4 [.tuple j [.buffer k lead []]]

theorem encTuple_bytes (m : Bytes) : encTuple [.bytes m] = word 32 ++ encBytes m := by
  simp [encTuple, headLen, encParts, Val.isStatic, enc]

/-- **Solidity's decoder reads the message Roles' slot reads.** For a shape
    `Integrity` accepts of the form `(bytes)`: when the scan accepts the
    calldata, Solidity's decoder accepts it and returns exactly the bytes
    the message's slot reads (calldata shorter than `2^64` bytes). -/
theorem route_bytes_reads (ns : Array FNode) (hok : shapesOK ns) {k : Nat}
    (hshape : BytesShape (build ns 0) k) (cd : Bytes) (hcd : cd.length < 2 ^ 64)
    (hscan : (scan cd (build ns 0)).1 = true) :
    ∃ m, solDecodeBytes cd = some m ∧ readSlot cd ((scan cd (build ns 0)).2 k) = some m := by
  have hcd200 : cd.length < 2 ^ 200 := by
    have : (2 : Nat) ^ 64 < 2 ^ 200 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  obtain ⟨v, hd, hc⟩ := (Scan.strict_reading ns hok cd hcd200).mp hscan
  obtain ⟨_, hreads⟩ := Scan.faithful_reading ns hok cd hcd200 v hd hc
  obtain ⟨i, j, lead, hroot⟩ := hshape
  rw [hroot] at hd hreads ⊢
  -- the value: a selector and one `bytes`
  cases v with
  | call sel args =>
    simp only [Scan.Desc] at hd
    obtain ⟨hsel, _, hargs⟩ := hd
    rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [Scan.DescL] at hargs
    cases a with
    | bytes m =>
      refine ⟨m, ?_, ?_⟩
      · -- Solidity's decoder on `sel ++ word 32 ++ word |m| ++ m ++ padding`
        have hcd' : cd = sel ++ (word 32 ++ (word m.length ++ (m ++
            zeros (ceil32 m.length - m.length)))) := by
          rw [← hc]; simp [Scan.content, encTuple_bytes, encBytes, List.append_assoc]
        have hc32 := ceil32_ge m.length
        have hlen : cd.length = 4 + 32 + 32 + m.length + (ceil32 m.length - m.length) := by
          rw [hcd']; simp [hsel]; omega
        have hat := EIP712.At_self' cd
        rw [hcd'] at hat
        have at0 := EIP712.At_shift hat
        rw [hsel] at at0
        have at1 := EIP712.At_shift at0
        simp only [length_word] at at1
        have at2 := EIP712.At_shift at1
        simp only [length_word] at at2
        rw [← hcd'] at at0 at1 at2
        have hm64 : m.length < 2 ^ 64 := by omega
        have hm256 : m.length < 2 ^ 256 := by
          have : (2 : Nat) ^ 64 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
          omega
        have l0 : EIP712.load cd 4 = 32 := by
          rw [EIP712.load_At (length_word 32) at0, wordVal_word 32 (by
            have : (32 : Nat) < 2 ^ 64 := by decide
            have : (2 : Nat) ^ 64 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
            omega)]
        have l1 : EIP712.load cd (4 + 32) = m.length := by
          rw [EIP712.load_At (length_word _) at1, wordVal_word _ hm256]
        unfold solDecodeBytes
        simp only [l0, l1]
        rw [if_neg (by omega), if_neg (by decide), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        have := EIP712.take_of_At (EIP712.At_left at2)
        simp only [Nat.zero_add] at this ⊢
        rw [show 4 + 32 + 32 = 0 + 4 + 32 + 32 by rfl]
        exact congrArg some this
      · simp only [Scan.ReadsB, Scan.Reads, Scan.paramsVal, Scan.ReadsL] at hreads
        simpa [Scan.content] using hreads.2.2.1.1
    | _ => simp [Scan.Desc] at hargs
  | _ => simp [Scan.Desc] at hd

/-- **The library signs a pinned message.** If the message's slot reads a
    pinned value (what a passing `Equal` pin gives), and Solidity's decoder
    accepts the calldata, the message `signMessage` / `personalSign` gets is
    that pinned value. -/
theorem route_bytes (ns : Array FNode) (hok : shapesOK ns) {k : Nat}
    (hshape : BytesShape (build ns 0) k) (cd : Bytes) (hcd : cd.length < 2 ^ 64)
    (hscan : (scan cd (build ns 0)).1 = true) (pins : List Bytes)
    (hpin : ∃ p ∈ pins, readSlot cd ((scan cd (build ns 0)).2 k) = some p)
    {m : Bytes} (hdec : solDecodeBytes cd = some m) : m ∈ pins := by
  obtain ⟨m', hd, hr⟩ := route_bytes_reads ns hok hshape cd hcd hscan
  obtain ⟨p, hp, hpr⟩ := hpin
  rw [hd] at hdec
  cases hdec
  rw [hr] at hpr
  cases hpr
  exact hp

/-! ## The `types` argument -/

/-- The slot of the `types` parameter in a `signTypedMessage` shape. -/
def typesId : Sh → Nat
  | .buffer _ _ [.tuple _ [_, _, .array i _]] => i
  | _ => 0

/-- **The fallback hashes the type nodes Roles' `types` slot reads.** Under
    the `signTypedMessage` shape, when the scan accepts the calldata, the
    `types` the hand-written fallback decodes are those in the bytes the
    `types` slot reads (`typesOfEnc`), and the `domain` / `message` it
    decodes are the contents of the arguments. -/
theorem route_types (ns : Array FNode) (hok : shapesOK ns) {td tm : EIP712.TN}
    (hfit : EIP712.SignShape (build ns 0) td tm) (cd : Bytes) (hcd : cd.length < 2 ^ 200)
    (hscan : (scan cd (build ns 0)).1 = true) :
    ∃ a0 a1 bs, EIP712.fallbackArgs cd = some (a0, a1, EIP712.typesOfEnc bs) ∧
      readSlot cd ((scan cd (build ns 0)).2 (typesId (build ns 0))) = some bs := by
  obtain ⟨sel, ds, ms, ts, _, _, _, _, hcd', _, _, _, _, _, hts, hreads, hargs, _, _, _, _⟩ :=
    EIP712.sign_agree ns hok hfit cd hcd hscan
  obtain ⟨i0, i1, iD, jD, ksD, iM, jM, ksM, iT, eT, hroot, _, _, _⟩ := hfit
  have hlen : ts.length < 2 ^ 256 := by
    have h1 : (enc (Val.array ts)).length ≤ cd.length := by
      rw [hcd', EIP712.signCall, EIP712.encTuple3 _ _ _ rfl rfl rfl]; simp; omega
    have h2 : (enc (Val.array ts)).length = 32 + 96 * ts.length := by
      rw [enc_array, EIP712.encTuple_tnf ts hts]; simp [EIP712.flatten_96 ts hts]
    have : (2 : Nat) ^ 200 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  refine ⟨_, _, enc (.array ts), by rw [hargs, EIP712.typesOf_enc ts hts hlen], ?_⟩
  rw [hroot] at hreads ⊢
  simp only [typesId]
  simp only [Scan.ReadsB, Scan.Reads, Scan.paramsVal, Scan.ReadsL] at hreads
  exact hreads.2.2.2.2.1

/-! ## Pinned `types` and `RoleTx` digests -/

theorem hashStructE_lt {K : Bytes → Bytes} {data : Bytes} {types : List EIP712.TNF} {index : Nat}
    {r : Bytes} (h : EIP712.hashStructE K data types index = some r) : index < types.length := by
  unfold EIP712.hashStructE at h
  split at h
  · simp at h
  · omega

/-- **A typed-message permission with pinned `types` signs a `RoleTx`
    digest only if a pinned value has the `RoleTx` type hash at `types[1]`.**
    Under the `signTypedMessage` shape, when the scan accepts the calldata,
    the `types` slot reads a pinned value `p` (what a passing `Equal` pin on
    it gives), and the library's fallback signs a digest of the EIP-712 form
    with type hash `th`, then the type nodes in `p` carry `th` at the
    message root `types[1]`, unless keccak256 collides on the inputs of the
    two digests. `K` returns 32 bytes. -/
theorem route_typed (K : Bytes → Bytes) (hK : ∀ x, (K x).length = 32)
    (ns : Array FNode) (hok : shapesOK ns) {td tm : EIP712.TN}
    (hfit : EIP712.SignShape (build ns 0) td tm) (cd : Bytes) (hcd : cd.length < 2 ^ 200)
    (hscan : (scan cd (build ns 0)).1 = true) (pins : List Bytes)
    (hpin : ∃ p ∈ pins, readSlot cd ((scan cd (build ns 0)).2 (typesId (build ns 0))) = some p)
    {domainSep th fields : Bytes} (hds : domainSep.length = 32) (hth : th.length = 32)
    (hD : EIP712.fallbackDigest K cd = some (typedDigest K domainSep th fields)) :
    (∃ p ∈ pins, ((EIP712.typesOfEnc p).getD 1 default).typeHash = th) ∨
      ∃ dom msg, SafeSigning.CollisionIn K (typedInputs K dom msg (EIP712.typesOfEnc
        ((readSlot cd ((scan cd (build ns 0)).2 (typesId (build ns 0)))).getD [])) ++
        typedDigestInputs K domainSep th fields) := by
  obtain ⟨sel, ds, ms, ts, _, _, _, _, hcd', _, _, _, _, _, hts, _, hargs0, _, _, _, _⟩ :=
    EIP712.sign_agree ns hok hfit cd hcd hscan
  obtain ⟨a0, a1, bs, hargs, hslot⟩ := route_types ns hok hfit cd hcd hscan
  obtain ⟨p, hp, hpr⟩ := hpin
  rw [hslot] at hpr
  have hbp : bs = p := Option.some.inj hpr
  rw [hbp] at hargs hslot
  unfold EIP712.fallbackDigest at hD
  rw [hargs] at hD
  simp only at hD
  -- the type nodes the library hashes: those of `ts`
  rw [hargs0] at hargs
  simp only [Option.some.injEq, Prod.mk.injEq] at hargs
  obtain ⟨_, _, htypes⟩ := hargs
  -- `types[1]` exists and its type hash is 32 bytes
  have h1 : 1 < (EIP712.typesOfEnc p).length := by
    unfold EIP712.hashTypedMessage at hD
    split at hD
    · rename_i _ _ _ hm; exact hashStructE_lt hm
    · simp at hD
  have hl1 : ((EIP712.typesOfEnc p).getD 1 default).typeHash.length = 32 := by
    rw [← htypes] at h1 ⊢
    unfold EIP712.typesOf at h1 ⊢
    simp only [List.length_map] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1]
    simp only [Option.map_some, Option.getD_some]
    obtain ⟨a, b, c, he, _, _, hc, _⟩ := EIP712.tnf_enc (hts ts[1] (List.getElem_mem h1))
    rw [he]; exact hc
  rcases typed_typeHash K hK _ _ _ domainSep th fields hds hth hl1 hD with h | h
  · exact .inl ⟨p, hp, h⟩
  · exact .inr ⟨_, _, by rw [hslot]; exact h⟩

end EndToEnd
