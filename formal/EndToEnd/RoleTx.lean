import MultiSend.Bytes

/-!
# Signed `RoleTx`: what a signature authorizes, and only once

`execTransactionWithRoleSigned(roleTx, signature)` (`contracts/Roles.sol`,
`contracts/core/RoleTx.sol`, `contracts-v3-next` at `cad7518b`) runs a
transaction under a role for a module that signed it, relayed by anyone.
core-contracts' `moduleOnlySigned` (core-contracts 5.0.0, `core/Modifier.sol`,
`signature/SignatureChecker.sol`, `signature/ExecutionTracker.sol`) checks
the signature over the EIP-712 digest and marks it consumed.

Transcribed here:
- `structHash`: `RoleTxLib.hashStruct`, `keccak256(abi.encode(TYPEHASH, to,
  value, keccak256(data), operation, roleKey, module, salt, deadline))`.
- `digest`: `SignatureChecker.hashTypedData`, `keccak256(0x1901 ‖
  keccak256(abi.encode(DOMAIN_SEPARATOR_TYPEHASH, block.chainid, this)) ‖
  structHash)`.
- `relay`: the checks of `moduleOnlySigned` and of
  `execTransactionWithRoleSigned` before `_execStrict`, in order.

Deviations, each checked by reading the code:
- keccak256 is a parameter `K` (32-byte output); the type hashes are `K` of
  the type strings (the contracts hold them as constants; the driver checks
  them).
- `signedBy(digest, signature)` (ECDSA, or ERC-1271 through a staticcall)
  is not modelled: `relay` takes the signer it returns.
- `relay` succeeding stands for the whole call succeeding. If anything
  after it reverts (`_execStrict` reverts when the call fails), the consumed
  mark reverts with it: the signature stays usable.
- The `nonReentrant` guard and `_authenticatedModule` (attribution) are
  tested on chain, not modelled.
-/

namespace EndToEnd
open MultiSend

/-- `K` collides on two of the inputs `xs`. Theorems name `xs` from their own values. -/
def CollisionIn (K : Bytes → Bytes) (xs : List Bytes) : Prop :=
  ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ K x = K y

def ascii (s : String) : Bytes := s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

def roleTxType : Bytes :=
  ascii "RoleTx(address to,uint256 value,bytes data,uint8 operation,bytes32 roleKey,address module,bytes32 salt,uint64 deadline)"

def domainType : Bytes := ascii "EIP712Domain(uint256 chainId,address verifyingContract)"

/-- `struct RoleTx`, numbers for the static fields. -/
structure RoleTx where
  to : Nat
  value : Nat
  data : Bytes
  op : Nat
  roleKey : Nat
  module : Nat
  salt : Nat
  deadline : Nat
  deriving DecidableEq, Repr

/-- The ranges of the ABI types: the calldata decoder rejects anything else
    (`operation` is an enum with two members). -/
def RoleTx.Valid (r : RoleTx) : Prop :=
  r.to < 2 ^ 160 ∧ r.value < 2 ^ 256 ∧ r.op < 2 ∧ r.roleKey < 2 ^ 256 ∧ r.module < 2 ^ 160 ∧
    r.salt < 2 ^ 256 ∧ r.deadline < 2 ^ 64

/-- `abi.encode(TYPEHASH, to, value, keccak256(data), operation, roleKey,
    module, salt, deadline)`. -/
def structInput (K : Bytes → Bytes) (r : RoleTx) : Bytes :=
  K roleTxType ++ word r.to ++ word r.value ++ K r.data ++ word r.op ++ word r.roleKey ++
    word r.module ++ word r.salt ++ word r.deadline

def structHash (K : Bytes → Bytes) (r : RoleTx) : Bytes := K (structInput K r)

/-- `abi.encode(DOMAIN_SEPARATOR_TYPEHASH, block.chainid, this)`. -/
def domainInput (K : Bytes → Bytes) (chainId self : Nat) : Bytes :=
  K domainType ++ word chainId ++ word self

def digestInput (K : Bytes → Bytes) (chainId self : Nat) (r : RoleTx) : Bytes :=
  [0x19, 0x01] ++ K (domainInput K chainId self) ++ structHash K r

/-- The EIP-712 digest a module signs for `r`, on chain `chainId`, for the
    Roles Modifier at `self`. -/
def digest (K : Bytes → Bytes) (chainId self : Nat) (r : RoleTx) : Bytes :=
  K (digestInput K chainId self r)

/-- Every input `digest` hashes. -/
def digestInputs (K : Bytes → Bytes) (chainId self : Nat) (r : RoleTx) : List Bytes :=
  [r.data, structInput K r, domainInput K chainId self, digestInput K chainId self r]

/-! ## The digest binds every field, the chain and the Roles Modifier -/

theorem word_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : word a = word b) : a = b := by
  have := congrArg wordVal h
  rwa [wordVal_word a ha, wordVal_word b hb] at this

theorem eq_or_coll {K : Bytes → Bytes} {x y : Bytes} {xs : List Bytes} (hx : x ∈ xs) (hy : y ∈ xs)
    (h : K x = K y) : x = y ∨ CollisionIn K xs := by
  by_cases hne : x = y
  · exact .inl hne
  · exact .inr ⟨x, hx, y, hy, hne, h⟩

/-- **The digest binds the transaction.** Two `RoleTx` (with their chain
    and Roles Modifier) that have the same digest are the same, unless
    keccak256 collides on two of the inputs the two digests hash. So a
    signature over one digest authorizes exactly one transaction, under one
    role, for one module, salt and deadline, on one chain and one Roles
    Modifier. -/
theorem digest_binds {K : Bytes → Bytes} (hK : ∀ x, (K x).length = 32)
    {c₁ s₁ c₂ s₂ : Nat} {r₁ r₂ : RoleTx} (hv₁ : r₁.Valid) (hv₂ : r₂.Valid)
    (hc₁ : c₁ < 2 ^ 256) (hc₂ : c₂ < 2 ^ 256) (hs₁ : s₁ < 2 ^ 160) (hs₂ : s₂ < 2 ^ 160)
    (h : digest K c₁ s₁ r₁ = digest K c₂ s₂ r₂) :
    (c₁ = c₂ ∧ s₁ = s₂ ∧ r₁ = r₂) ∨
      CollisionIn K (digestInputs K c₁ s₁ r₁ ++ digestInputs K c₂ s₂ r₂) := by
  have m1 : ∀ x ∈ digestInputs K c₁ s₁ r₁, x ∈ digestInputs K c₁ s₁ r₁ ++ digestInputs K c₂ s₂ r₂ :=
    fun x hx => List.mem_append_left _ hx
  have m2 : ∀ x ∈ digestInputs K c₂ s₂ r₂, x ∈ digestInputs K c₁ s₁ r₁ ++ digestInputs K c₂ s₂ r₂ :=
    fun x hx => List.mem_append_right _ hx
  -- the outer hash
  refine (eq_or_coll (m1 _ (by simp [digestInputs])) (m2 _ (by simp [digestInputs])) h).elim
    (fun hd => ?_) .inr
  simp only [digestInput] at hd
  obtain ⟨hd1, hsh⟩ := List.append_inj' hd (by simp [structHash, hK])
  obtain ⟨_, hdom⟩ := List.append_inj' hd1 (by simp [hK])
  -- the domain separator
  refine (eq_or_coll (m1 _ (by simp [digestInputs])) (m2 _ (by simp [digestInputs])) hdom).elim
    (fun hdm => ?_) .inr
  simp only [domainInput] at hdm
  obtain ⟨hdm1, hself⟩ := List.append_inj' hdm (by simp)
  obtain ⟨_, hchain⟩ := List.append_inj' hdm1 (by simp)
  -- the struct hash
  refine (eq_or_coll (m1 _ (by simp [digestInputs])) (m2 _ (by simp [digestInputs])) hsh).elim
    (fun hst => ?_) .inr
  simp only [structInput] at hst
  obtain ⟨h8, hdl⟩ := List.append_inj' hst (by simp)
  obtain ⟨h7, hsalt⟩ := List.append_inj' h8 (by simp)
  obtain ⟨h6, hmod⟩ := List.append_inj' h7 (by simp)
  obtain ⟨h5, hrk⟩ := List.append_inj' h6 (by simp)
  obtain ⟨h4, hop⟩ := List.append_inj' h5 (by simp)
  obtain ⟨h3, hdata⟩ := List.append_inj' h4 (by simp [hK])
  obtain ⟨h2, hval⟩ := List.append_inj' h3 (by simp)
  obtain ⟨_, hto⟩ := List.append_inj' h2 (by simp)
  -- the data
  refine (eq_or_coll (m1 _ (by simp [digestInputs])) (m2 _ (by simp [digestInputs])) hdata).elim
    (fun hdt => ?_) .inr
  obtain ⟨t1, v1, o1, k1, md1, sa1, d1⟩ := hv₁
  obtain ⟨t2, v2, o2, k2, md2, sa2, d2⟩ := hv₂
  have lt : ∀ {a k : Nat}, k ≤ 256 → a < 2 ^ k → a < 2 ^ 256 :=
    fun hk h => Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk)
  have e1 : r₁.to = r₂.to := word_inj (lt (by decide) t1) (lt (by decide) t2) hto
  have e2 : r₁.value = r₂.value := word_inj v1 v2 hval
  have e4 : r₁.op = r₂.op := word_inj (lt (k := 1) (by decide) o1) (lt (k := 1) (by decide) o2) hop
  have e5 : r₁.roleKey = r₂.roleKey := word_inj k1 k2 hrk
  have e6 : r₁.module = r₂.module := word_inj (lt (by decide) md1) (lt (by decide) md2) hmod
  have e7 : r₁.salt = r₂.salt := word_inj sa1 sa2 hsalt
  have e8 : r₁.deadline = r₂.deadline := word_inj (lt (by decide) d1) (lt (by decide) d2) hdl
  left
  refine ⟨word_inj hc₁ hc₂ hchain, word_inj (lt (by decide) hs₁) (lt (by decide) hs₂) hself, ?_⟩
  cases r₁; cases r₂
  rw [RoleTx.mk.injEq]
  exact ⟨e1, e2, hdt, e4, e5, e6, e7, e8⟩

/-! ## Relaying: checks, attribution, and at most once -/

/-- What an accepted relay executes: `_execStrict(to, value, data,
    operation, roleKey)`, attributed to `module` (`sentOrSignedByModule`). -/
structure Exec where
  to : Nat
  value : Nat
  data : Bytes
  op : Nat
  roleKey : Nat
  module : Nat
  deriving DecidableEq, Repr

/-- `consumed[signer][hash]` of `ExecutionTracker`. -/
abbrev Consumed := Nat → Bytes → Bool

def mark (cs : Consumed) (m : Nat) (d : Bytes) : Consumed :=
  fun m' d' => if m' = m ∧ d' = d then true else cs m' d'

/-- The checks of a relayed call, in order: `moduleOnlySigned` (signer
    non-zero and an enabled module, digest not consumed, then marked) and
    `execTransactionWithRoleSigned` (signer is `roleTx.module`, deadline not
    passed). `signer` is what `signedBy` returned. -/
def relay (K : Bytes → Bytes) (chainId self now : Nat) (isModule : Nat → Bool) (cs : Consumed)
    (r : RoleTx) (signer : Nat) : Option (Consumed × Exec) :=
  let d := digest K chainId self r
  if signer = 0 ∨ isModule signer = false then none     -- NotAuthorized
  else if cs signer d then none                          -- HashAlreadyConsumed
  else if signer ≠ r.module then none                    -- NotAuthorized(signer)
  else if now > r.deadline then none                     -- SignatureExpired
  else some (mark cs signer d, ⟨r.to, r.value, r.data, r.op, r.roleKey, signer⟩)

/-- **What an accepted relay runs.** It runs exactly the signed transaction
    under the signed role, attributed to the signed module, which is the
    signer and an enabled module; the block time is at most the deadline;
    the digest was not consumed by that module, and is now. -/
theorem relay_ok {K : Bytes → Bytes} {chainId self now : Nat} {isModule : Nat → Bool}
    {cs cs' : Consumed} {r : RoleTx} {signer : Nat} {x : Exec}
    (h : relay K chainId self now isModule cs r signer = some (cs', x)) :
    x = ⟨r.to, r.value, r.data, r.op, r.roleKey, r.module⟩ ∧ signer = r.module ∧
      signer ≠ 0 ∧ isModule signer = true ∧ now ≤ r.deadline ∧
      cs signer (digest K chainId self r) = false ∧ cs' = mark cs signer (digest K chainId self r) := by
  unfold relay at h
  by_cases h1 : signer = 0 ∨ isModule signer = false
  · simp [h1] at h
  · rw [ite_eq_right h1] at h
    by_cases h2 : cs signer (digest K chainId self r) = true
    · simp [h2] at h
    · simp only [h2, Bool.false_eq_true, ite_false] at h
      by_cases h3 : signer ≠ r.module
      · simp [h3] at h
      · rw [ite_eq_right h3] at h
        by_cases h4 : now > r.deadline
        · simp [h4] at h
        · simp only [h4, ite_false, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [not_or, Bool.not_eq_false] at h1
          simp only [Decidable.not_not] at h3
          subst h3
          exact ⟨rfl, rfl, h1.1, h1.2, by omega, by simpa using h2, rfl⟩

/-- What can happen to `consumed` on a Roles Modifier: a relay (it takes
    effect only if accepted), or `invalidate(hash)` by some address. Nothing
    else writes `consumed`. -/
inductive Event where
  | relay (now : Nat) (isModule : Nat → Bool) (r : RoleTx) (signer : Nat)
  | invalidate (who : Nat) (d : Bytes)

/-- The relays that execute in a sequence of events, with their signers. -/
def run (K : Bytes → Bytes) (chainId self : Nat) : Consumed → List Event → List (Nat × RoleTx)
  | _, [] => []
  | cs, .invalidate who d :: evs => run K chainId self (mark cs who d) evs
  | cs, .relay now isM r signer :: evs =>
    match relay K chainId self now isM cs r signer with
    | none => run K chainId self cs evs
    | some (cs', _) => (signer, r) :: run K chainId self cs' evs

theorem mark_mono {cs : Consumed} {m d m' d'} (h : cs m' d' = true) : mark cs m d m' d' = true := by
  unfold mark; split <;> simp_all

/-- Once consumed, a digest never executes again for that module. -/
theorem run_consumed (K : Bytes → Bytes) (chainId self : Nat) :
    ∀ (evs : List Event) (cs : Consumed) (m : Nat) (r : RoleTx),
      cs m (digest K chainId self r) = true → (m, r) ∉ run K chainId self cs evs
  | [], _, _, _, _ => by simp [run]
  | .invalidate who d :: evs, cs, m, r, h => by
    simp only [run]; exact run_consumed K chainId self evs _ m r (mark_mono h)
  | .relay now isM r' signer :: evs, cs, m, r, h => by
    simp only [run]
    cases hr : relay K chainId self now isM cs r' signer with
    | none => exact run_consumed K chainId self evs cs m r h
    | some p =>
      obtain ⟨cs', x⟩ := p
      obtain ⟨-, -, -, -, -, hfree, rfl⟩ := relay_ok hr
      simp only [List.mem_cons, Prod.mk.injEq, not_or]
      refine ⟨?_, run_consumed K chainId self evs _ m r (mark_mono h)⟩
      rintro ⟨rfl, rfl⟩
      rw [h] at hfree; exact absurd hfree (by decide)

/-- **Each signed transaction executes at most once.** In any sequence of
    relays and invalidations on one Roles Modifier, a module's `RoleTx`
    executes at most once, and never after the module invalidated its
    digest. No assumption on keccak256. -/
theorem run_once (K : Bytes → Bytes) (chainId self : Nat) :
    ∀ (evs : List Event) (cs : Consumed) (m : Nat) (r : RoleTx),
      (run K chainId self cs evs).count (m, r) ≤ 1
  | [], _, _, _ => by simp [run]
  | .invalidate who d :: evs, cs, m, r => by simp only [run]; exact run_once K chainId self evs _ m r
  | .relay now isM r' signer :: evs, cs, m, r => by
    simp only [run]
    cases hr : relay K chainId self now isM cs r' signer with
    | none => exact run_once K chainId self evs cs m r
    | some p =>
      obtain ⟨cs', x⟩ := p
      simp only
      by_cases he : (signer, r') = (m, r)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨-, -, -, -, -, -, rfl⟩ := relay_ok hr
        rw [List.count_cons_self, List.count_eq_zero_of_not_mem
          (run_consumed K chainId self evs _ signer r' (by simp [mark]))]
        simp
      · rw [List.count_cons_of_ne he]
        exact run_once K chainId self evs cs' m r

end EndToEnd
