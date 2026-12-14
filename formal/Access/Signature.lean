import Access.Exec

/-!
# Signatures: only the module's own

`SignatureChecker.signedBy(hash, signature)` (core-contracts 5.0.0), as
transcribed in `Access.signedBy`:

```
if (signature.length < 20) return address(0);
if (signature.length == 65) {
  r = signature[0:32]; s = signature[32:64]; v = uint8(signature[64]);
  signer = ecrecover(hash, v, r, s);
  if (signer != address(0)) return signer;
}
signer = address(bytes20(signature));
return _isValidContractSignature(signer, hash, signature[20:]) ? signer : address(0);
```

`_isValidContractSignature` returns false without code at `signer`, else
`signer.staticcall(isValidSignature(hash, signature[20:]))` succeeded and
returned `0x1626ba7e`.

What the code checks of an ECDSA signature: nothing but what the
`ecrecover` precompile checks itself, which is `v ∈ {27, 28}` and
`0 < r, s < n` (secp256k1's order), returning zero otherwise. There is no
`s ≤ n/2` check and no `v` normalization (`0/1` are not accepted). So a
signature and its twin `(r, n - s, v ^ 1)` both verify
(`high_s_accepted`). That does not allow a replay: `consumed` is keyed on
the signer and the digest, not the signature (`Access.relayed_once`: any
signature for a relayed `RoleTx` is refused afterwards).

`ecrecover` is an oracle. `EcdsaSound ecr Signs` is the cryptographic
assumption, stated as what ECDSA guarantees: a non-zero result is an
address whose key signed that hash (`Signs a h`, abstract). `Malleable` is
the ECDSA fact that the twin recovers the same key.
-/

namespace Access
open MultiSend EndToEnd

/-- secp256k1's group order. -/
def secpN : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- **ECDSA unforgeability, as an oracle property**: `ecrecover` returns
    a non-zero address only for a hash that address's key signed. -/
def EcdsaSound (ecr : Bytes → Nat → Nat → Nat → Nat) (Signs : Nat → Bytes → Prop) : Prop :=
  ∀ h v r s, ecr h v r s ≠ 0 → Signs (ecr h v r s) h

/-- The precompile returns zero unless `v ∈ {27, 28}` and `0 < r, s < n`. -/
def PrecompileRanges (ecr : Bytes → Nat → Nat → Nat → Nat) : Prop :=
  ∀ h v r s, ecr h v r s ≠ 0 → (v = 27 ∨ v = 28) ∧ 0 < r ∧ r < secpN ∧ 0 < s ∧ s < secpN

/-- ECDSA malleability: `(r, n - s)` with the other `v` recovers the same key. -/
def Malleable (ecr : Bytes → Nat → Nat → Nat → Nat) : Prop :=
  ∀ h v r s, ecr h v r s ≠ 0 → ecr h (55 - v) r (secpN - s) = ecr h v r s

/-- **Only the signer's own signature, or its ERC-1271 approval.** If
    `signedBy` returns `a ≠ 0`, then `a`'s key signed the hash, or the
    signature names `a` in its first 20 bytes, `a` has code, and `a`'s
    `isValidSignature(hash, signature[20:])` approved it. -/
theorem signedBy_sound {X : Ext} {Signs : Nat → Bytes → Prop} (hE : EcdsaSound X.ecr Signs)
    {w : World} {hash sig : Bytes} {a : Nat} (h : signedBy X w hash sig = a) (ha : a ≠ 0) :
    Signs a hash ∨
      (20 ≤ sig.length ∧ a = wordVal (sig.take 20) ∧ w.code a ≠ [] ∧ X.erc w a hash (sig.drop 20) = true) := by
  unfold signedBy at h
  have erc : ∀ {a' : Nat}, 20 ≤ sig.length →
      (if w.code (wordVal (sig.take 20)) ≠ [] ∧ X.erc w (wordVal (sig.take 20)) hash (sig.drop 20) = true
        then wordVal (sig.take 20) else 0) = a' → a' ≠ 0 →
      Signs a' hash ∨ (20 ≤ sig.length ∧ a' = wordVal (sig.take 20) ∧ w.code a' ≠ [] ∧
        X.erc w a' hash (sig.drop 20) = true) := by
    intro a' hl h ha
    split at h
    · rename_i hc; subst h; exact .inr ⟨hl, rfl, hc.1, hc.2⟩
    · exact absurd h.symm ha
  split at h
  · exact absurd h.symm ha
  · rename_i hl
    simp only at h
    split at h
    · split at h
      · rename_i he; subst h; exact .inl (hE _ _ _ _ he)
      · exact erc (by omega) h ha
    · simp only [ne_eq, not_true_eq_false, ite_false] at h
      exact erc (by omega) h ha

/-- **A relayed execution runs only with the module's signature or
    approval.** If `execTransactionWithRoleSigned(rt, sig)` commits, it ran
    for `rt.module`, which signed the digest (ECDSA) or approved it through
    its own `isValidSignature` (ERC-1271, called while the guard is set). -/
theorem relayed_signed {X : Ext} {Signs : Nat → Bytes → Prop} (hE : EcdsaSound X.ecr Signs)
    {env : Env} {w w' : World} {sender : Nat} {rt : RoleTx} {sig : Bytes} {inner : List Act} {ok : Bool}
    {ls : List Label} (h : stepAct X env w (.call sender (.execSigned rt sig) inner ok) = some (w', ls)) :
    rt.module ≠ 0 ∧ w.s.modules rt.module ≠ 0 ∧ ValidAt w env.now rt.roleKey rt.module ∧
      (Signs rt.module (digest X.K env.chainId env.self rt) ∨
        (rt.module = wordVal (sig.take 20) ∧ w.code rt.module ≠ [] ∧
          X.erc { w with guard := true } rt.module (digest X.K env.chainId env.self rt) (sig.drop 20) = true)) := by
  obtain ⟨m, r, _, _, _, _, _, _, ho, hv, -⟩ := exec_attributed (by rfl) h
  rcases ho with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨rt', sig', hc, hm, hr, -, -, -, -, hsig, h0, hmod, -, -⟩
  · cases hc
  · cases hc
  simp only [Call.execSigned.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  subst hm hr
  refine ⟨h0, hmod, hv, ?_⟩
  rcases signedBy_sound hE hsig h0 with hs | ⟨-, ha, hcode, herc⟩
  · exact .inl hs
  · exact .inr ⟨ha, hcode, herc⟩

/-- A 65-byte ECDSA signature `r ‖ s ‖ v`. -/
def sig65 (r s v : Nat) : Bytes := natBE 32 r ++ natBE 32 s ++ [⟨v % 256, Nat.mod_lt _ (by decide)⟩]

theorem sig65_parts (r s v : Nat) (hr : r < 2 ^ 256) (hs : s < 2 ^ 256) (hv : v < 256) :
    (sig65 r s v).length = 65 ∧ ((sig65 r s v).getD 64 0).val = v ∧
      wordVal ((sig65 r s v).take 32) = r ∧ wordVal (((sig65 r s v).drop 32).take 32) = s := by
  have l1 := length_natBE 32 r
  have l2 := length_natBE 32 s
  refine ⟨by simp [sig65, l1, l2], ?_, ?_, ?_⟩
  · simp only [sig65, List.append_assoc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [l1, l2, Nat.mod_eq_of_lt hv]
  · simp only [sig65, List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact wordVal_natBE 32 r (by simpa using hr)
  · simp only [sig65, List.append_assoc]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
    simp only [List.nil_append]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact wordVal_natBE 32 s (by simpa using hs)

/-- **High-`s` signatures are accepted.** A 65-byte signature that
    `ecrecover` accepts, and its twin `(r, n - s, 55 - v)`, give the same
    signer (no `s ≤ n/2` check in `signedBy`). Harmless for replays:
    `relayed_once` refuses any signature once the digest is consumed. -/
theorem high_s_accepted {X : Ext} (hM : Malleable X.ecr) (hP : PrecompileRanges X.ecr) {w : World}
    {hash : Bytes} {r s v : Nat} (h0 : X.ecr hash v r s ≠ 0) :
    signedBy X w hash (sig65 r s v) = X.ecr hash v r s ∧
      signedBy X w hash (sig65 r (secpN - s) (55 - v)) = X.ecr hash v r s := by
  obtain ⟨hv, hr0, hrN, hs0, hsN⟩ := hP _ _ _ _ h0
  have hN : secpN < 2 ^ 256 := by decide
  have hv' : v < 256 := by omega
  obtain ⟨l1, g1, r1, s1⟩ := sig65_parts r s v (by omega) (by omega) hv'
  obtain ⟨l2, g2, r2, s2⟩ := sig65_parts r (secpN - s) (55 - v) (by omega) (by omega) (by omega)
  have ht := hM _ _ _ _ h0
  constructor
  · unfold signedBy
    rw [ite_f (by omega), l1]
    simp only [ite_true, g1, r1, s1, ne_eq, h0, not_false_eq_true, ite_true]
  · unfold signedBy
    rw [ite_f (by omega), l2]
    simp only [ite_true, g2, r2, s2, ht, ne_eq, h0, not_false_eq_true, ite_true]

end Access
