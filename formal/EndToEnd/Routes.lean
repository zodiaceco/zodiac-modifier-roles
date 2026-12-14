import EndToEnd.Library
import EndToEnd.Pins

/-!
# Routes from a signing permission to a `RoleTx` (evaluator-next)

A Roles Modifier `R` runs `execTransactionWithSignature` for a module `S` (a
Safe) once `S.isValidSignature(D, "")` accepts the digest `D` of a `RoleTx`
for `R` (`typedDigest K domainSep_R typeHash_RoleTx fields`). The Safe
accepts `D` because some key is set in `signedMessages`. If that key was
written by `SignTypedMessageLib` in a call a role of `S`'s own Roles
Modifier let through (`Engine.evaluate` passed), this file says which
permissions allow it:

* `signMessage(bytes)`: only if the lint does not find a pin on the message
  (`pins k r = false`), or `D` itself is a pinned literal;
* `signTypedMessage` (fallback): only if the lint does not find a pin on
  `types`, or a pinned `types` value has the `RoleTx` type hash at
  `types[1]`;
* `personalSign`: never.

each unless keccak256 collides on inputs the statement names. The pin is
the lint `pins` (`Pins.lean`): a decidable check on the rule tree, for a
shape node outside every Array (`encl ns x = []`, decidable on the flat
shape array).

The evaluator side is `Engine.evaluate`: strict scan, then rules reading
slots.
-/

namespace EndToEnd
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate
open SafeSigning (validBytes signMessageKey personalSignKey signTypedKey safeTypeHash
  safeMessageInputs personalHash signTyped_exact personalSign_exact)

/-- A passing evaluation ran on calldata the scan accepted. -/
theorem evaluate_ok_scan {E : Env} {ns : Array FNode} (hok : shapesOK ns) {cd : Bytes} {r : Rule}
    {cons c : List Entry} (h : evaluate E (build ns) cd r cons = some (.ok, c)) :
    (scan cd (build ns 0)).1 = true := by
  obtain ⟨-, hw, hn⟩ := integrity_wf ns hok
  unfold evaluate at h
  split at h
  · simp at h
  · rename_i hs; rw [scanCap_accepts cd _ _ hw hn] at hs; simpa using hs

/-- The two `CollisionIn` (SafeSigning's and EndToEnd's) are the same. -/
theorem coll_ss {K : Bytes → Bytes} {xs : List Bytes} (h : SafeSigning.CollisionIn K xs) :
    CollisionIn K xs := h

/-- **`signMessage`.** A permission on `signMessage(bytes)` whose passing
    rule pins the message node `k` lets the Safe accept a digest `D` only if
    `D` is a pinned literal, unless keccak256 collides on the message key's
    inputs or on the pinned literals. -/
theorem only_flagged_message (E : Env) (ns : Array FNode) (hok : shapesOK ns) {k : Nat}
    (hshape : BytesShape (build ns 0) k) (hk : k < ns.size) (he : encl ns k = [])
    {cd : Bytes} (hcd : cd.length < 2 ^ 64) {r : Rule} {cons c' : List Entry}
    (hrun : evaluate E (build ns) cd r cons = some (.ok, c'))
    {m : Bytes} (hm : solDecodeBytes cd = some m) {ds th D : Bytes}
    (hTH : th = safeTypeHash E.keccak)
    (hvalid : validBytes E.keccak th ds (· = signMessageKey E.keccak ds m) D) :
    pins k r = false ∨ D ∈ pinned k r ∨
      CollisionIn E.keccak (safeMessageInputs E.keccak th ds D ++ safeMessageInputs E.keccak th ds m) ∨
      ∃ bs, CollisionIn E.keccak (bs :: pinned k r) := by
  -- the Safe accepts `D` because of `signMessage(m)`: `D = m`
  have hex := signTyped_exact E.keccak th ds m D hTH hvalid
  cases hp : pins k r
  · exact .inl rfl
  · obtain ⟨bs, lit, hbs, hl, hk'⟩ :=
      pinsArg_sound E cd (build ns) k (integrity_wf ns hok).2.1 (integrity_wf ns hok).2.2 (outside_of_encl hok hk he) hp hrun
    rcases hk' with heq | hc
    · have hmem := route_bytes ns hok hshape cd hcd (evaluate_ok_scan hok hrun) (pinned k r)
        ⟨lit, hl, by rw [hbs, heq]⟩ hm
      rcases hex with hD | hc
      · exact .inr (.inl (hD ▸ hmem))
      · exact .inr (.inr (.inl (coll_ss hc)))
    · exact .inr (.inr (.inr ⟨bs, hc⟩))

/-- **`personalSign`.** It never makes the Safe accept an EIP-712 digest,
    unless keccak256 collides on the inputs named. -/
theorem only_flagged_personal (K : Bytes → Bytes) {ds th m domainSep th' fields : Bytes}
    (hTH : th = safeTypeHash K)
    (hvalid : validBytes K th ds (· = personalSignKey K ds m) (typedDigest K domainSep th' fields)) :
    CollisionIn K ((SafeSigning.prefix191 ++ SafeSigning.decimal m.length ++ m) ::
        typedDigestInputs K domainSep th' fields) ∨
      CollisionIn K (safeMessageInputs K th ds (typedDigest K domainSep th' fields) ++
        safeMessageInputs K th ds (personalHash K m)) := by
  rcases personalSign_exact K th ds m _ hTH hvalid with hD | hc
  · exact .inl (coll_ss (personal_ne_typed K m domainSep th' fields hD.symm))
  · exact .inr (coll_ss hc)

/-- **`signTypedMessage`.** A permission on `signTypedMessage` (the shape
    `allowSignTypedMessage` builds) whose passing rule pins the `types` node
    lets the Safe accept a `RoleTx`-form digest (type hash `th'`) only if a
    pinned `types` value carries `th'` at `types[1]`, unless keccak256
    collides on inputs the statement names. -/
theorem only_flagged_typed (E : Env) (hK : ∀ x, (E.keccak x).length = 32)
    (ns : Array FNode) (hok : shapesOK ns) {td tm : EIP712.TN}
    (hfit : EIP712.SignShape (build ns 0) td tm)
    (hT : typesId (build ns 0) < ns.size) (he : encl ns (typesId (build ns 0)) = [])
    {cd : Bytes} (hcd : cd.length < 2 ^ 200) {r : Rule} {cons c' : List Entry}
    (hrun : evaluate E (build ns) cd r cons = some (.ok, c'))
    {digest : Bytes} (hdig : EIP712.fallbackDigest E.keccak cd = some digest)
    {ds th domainSep th' fields : Bytes} (hTH : th = safeTypeHash E.keccak)
    (hdsl : domainSep.length = 32) (hthl : th'.length = 32)
    (hvalid : validBytes E.keccak th ds (· = signTypedKey E.keccak ds digest)
      (typedDigest E.keccak domainSep th' fields)) :
    pins (typesId (build ns 0)) r = false ∨
      (∃ p ∈ pinned (typesId (build ns 0)) r,
        ((EIP712.typesOfEnc p).getD 1 default).typeHash = th') ∨
      CollisionIn E.keccak (safeMessageInputs E.keccak th ds (typedDigest E.keccak domainSep th' fields) ++
        safeMessageInputs E.keccak th ds digest) ∨
      (∃ bs, CollisionIn E.keccak (bs :: pinned (typesId (build ns 0)) r)) ∨
      (∃ dom msg tys, CollisionIn E.keccak (typedInputs E.keccak dom msg tys ++
        typedDigestInputs E.keccak domainSep th' fields)) := by
  have hex := signTyped_exact E.keccak th ds digest _ hTH hvalid
  cases hp : pins (typesId (build ns 0)) r
  · exact .inl rfl
  · obtain ⟨bs, lit, hbs, hl, hk'⟩ :=
      pinsArg_sound E cd (build ns) _ (integrity_wf ns hok).2.1 (integrity_wf ns hok).2.2 (outside_of_encl hok hT he) hp hrun
    rcases hk' with heq | hc
    · rcases hex with hD | hc
      · rw [← hD] at hdig
        rcases route_typed E.keccak hK ns hok hfit cd hcd (evaluate_ok_scan hok hrun)
            (pinned (typesId (build ns 0)) r) ⟨lit, hl, by rw [hbs, heq]⟩ hdsl hthl hdig with
          h | ⟨dom, msg, hc⟩
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inr ⟨dom, msg, _, coll_ss hc⟩)))
      · exact .inr (.inr (.inl (coll_ss hc)))
    · exact .inr (.inr (.inr (.inl ⟨bs, hc⟩)))

end EndToEnd
