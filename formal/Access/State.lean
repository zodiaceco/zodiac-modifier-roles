import EndToEnd.Authorize
import EndToEnd.Settle
import EndToEnd.RoleTx
import Access.ExtCode

/-!
# Core as a state machine

Transcription of every external entry point of `Roles`
(`contracts/Roles.sol`, `contracts/core/{Setup,Storage,Authorization,
Settlement,Accrual,RoleTx,ExtCode}.sol`, `contracts-v3-next` at `cad7518b`) and of
what it inherits from core-contracts 5.0.0 (`core/Modifier.sol`,
`core/Module.sol`, `factory/Ownable.sol`, `factory/Initializable.sol`,
`signature/SignatureChecker.sol`, `signature/ExecutionTracker.sol`), as one
step function per entry point on a record of the contract's storage. The
spec it is checked against is `specs/core.md`.

Reused transcriptions, not repeated here: `EndToEnd.authorize`
(`_authorize`, for every evaluator and unwrapper), `EndToEnd.settleAll`
(`_settle`'s allowance loop), `EndToEnd.settleMembership` (its membership
update), `EndToEnd.accrue` (`Accrual.accrue`), `EndToEnd.digest`
(`hashTypedData(hashStruct(roleTx))`), `EndToEnd.relay` (the checks of
`moduleOnlySigned` and `execTransactionWithRoleSigned` around the signer),
`Access.extWrite` (`ExtCode.write`).

## Calls and nesting

An `Act` is one external call into Roles: a sender, an entry point with its
arguments, and, for the four execution entry points, what happens during the
avatar's call: `inner`, the calls into Roles made while it runs (by any
contract, as any sender: the target, a contract it calls, the avatar itself),
and `ok`, whether the avatar reports success. Each inner call commits or
reverts on its own (a caller that catches the revert goes on); when `ok` is
false the call frame reverted, and with it every inner call. This covers
every interleaving: an inner call inside a sub-frame that later reverts is
the same as one that was not made.

## Deviations, each checked by reading the code

- Storage is functions; mappings of structs are flattened (`members r m`
  is `roles[r].members[m]`). Packed words are sums (`|` of disjoint bit
  ranges). Every argument is in its ABI range (`Call.Valid`): the calldata
  decoder reverts otherwise. Condition buffers are shorter than `2^32 - 1`
  bytes (`ExtCode`'s `PUSH4` size): calldata that long is beyond any
  block's gas.
- Reverts are `none`, without the error; events are not modelled (the
  differential test compares storage).
- `block.timestamp`, `block.chainid` and `address(this)` are the `Env`.
- External code is an oracle (`Ext`): the evaluator (`IEvaluator.evaluate`
  is `view`, so Solidity calls it with `STATICCALL`), unwrappers
  (`ITransactionUnwrapper.unwrap` is `view`: `STATICCALL`), `ecrecover`,
  and the ERC-1271 `isValidSignature` (`signer.staticcall`). A static call
  cannot write: every state-changing opcode (`SSTORE`, `TSTORE`, `LOG`,
  `CREATE*`, `SELFDESTRUCT`, `CALL` with value) reverts in a static
  context, and the context is inherited by everything it calls. So each
  oracle is a function of the world returning a value only: the evaluator
  cannot write (`ev`'s type).
- The code of every account is `code`, the EVM's, not Roles' storage. Only
  `ExtCode.write` changes it here; changes by others are the `PtrInv`
  hypothesis of `Access.ExtCode`.
- The avatar's call is the `ok` flag and the inner calls; what it does
  outside Roles is not modelled.
- `getModulesPaginated`, `membershipOf`, `accruedAllowance`, `consumed`,
  `isModuleEnabled` and the public getters are views: not steps.
-/

namespace Access
open MultiSend EndToEnd

/-! ## Storage -/

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x = k then v else f x

def upd2 {α : Type} (f : Nat → Nat → α) (a b : Nat) (v : α) : Nat → Nat → α :=
  fun x y => if x = a ∧ y = b then v else f x y

/-- The persistent storage of `Roles` other than `initialized` and
    `consumed`. -/
structure Store where
  /-- `Ownable.owner` -/
  owner : Nat
  /-- `Module.avatar` -/
  avatar : Nat
  /-- `Module.target`: where executions are sent -/
  target : Nat
  /-- `RolesStorage.evaluator` -/
  evaluator : Nat
  /-- `Modifier.modules`: the linked list of enabled modules -/
  modules : Nat → Nat
  /-- `roles[r].members[m]`: start (64) | end (64) | usesLeft (128) -/
  members : Nat → Nat → Nat
  /-- `roles[r].clearance[t]`: 0 None, 1 Target, 2 Function -/
  clearance : Nat → Nat → Nat
  /-- `roles[r].scopeConfig[key]`: options (2) << 160 | pointer -/
  scope : Nat → Nat → Nat
  /-- `RolesStorage.allowances` -/
  allowances : Nat → Allow
  /-- `RolesStorage.unwrappers[key]` -/
  unwrappers : Nat → Nat
  /-- `RolesStorage.defaultRoles` -/
  defaultRoles : Nat → Nat

/-- Everything a step can read or write. -/
structure World where
  s : Store
  /-- `Initializable._initialized` -/
  initialized : Bool
  /-- `ExecutionTracker.consumed[signer][hash]` -/
  consumed : Consumed
  /-- `RolesStorage._reentrancyGuard` (transient) -/
  guard : Bool
  /-- `Modifier._authenticatedModule` (transient) -/
  auth : Nat
  /-- runtime code of every account (the EVM's) -/
  code : Nat → Bytes

/-- `block.timestamp`, `block.chainid`, `address(this)`. -/
structure Env where
  now : Nat
  chainId : Nat
  self : Nat

/-- External code, as oracles (see the deviations above). -/
structure Ext where
  /-- keccak256 -/
  K : Bytes → Bytes
  /-- `IEvaluator(evaluator).evaluate(...)`, a static call: `(status,
      consumptions)`, `none` if it reverts -/
  ev : World → Evaluator
  /-- `ITransactionUnwrapper(adapter).unwrap(...)` for the code at `adapter`,
      a static call -/
  uw : World → Nat → Unwrapper
  /-- the `ecrecover` precompile: `(hash, v, r, s) ↦ address`, `0` on failure -/
  ecr : Bytes → Nat → Nat → Nat → Nat
  /-- `signer.staticcall(isValidSignature(hash, signature))` succeeded and
      returned the magic value -/
  erc : World → Nat → Bytes → Bytes → Bool

def SENTINEL : Nat := 1
def MAX64 : Nat := 2 ^ 64 - 1
def MAX128 : Nat := 2 ^ 128 - 1

/-! ## Entry points -/

/-- Every external, non-view entry point of `Roles`, with its arguments. -/
inductive Call where
  -- zodiac-core
  | setUp (owner avatar target evaluator : Nat)
  | transferOwnership (newOwner : Nat)
  | setAvatar (a : Nat)
  | setTarget (t : Nat)
  | enableModule (m : Nat)
  | disableModule (prev m : Nat)
  | invalidate (hash : Bytes)
  -- Setup
  | setEvaluator (e : Nat)
  | grantRole (m r start end_ uses : Nat)
  | revokeRole (m r : Nat)
  | renounceRole (r : Nat)
  | assignRoles (m : Nat) (roleKeys : List Nat) (memberOf : List Bool)
  | setDefaultRole (m r : Nat)
  | allowTarget (r t : Nat) (buf : Bytes) (opt : Nat)
  | scopeTarget (r t : Nat)
  | revokeTarget (r t : Nat)
  | allowFunction (r t sel : Nat) (buf : Bytes) (opt : Nat)
  | allowFunctionGlobally (r sel : Nat) (buf : Bytes)
  | revokeFunction (r t sel : Nat)
  | revokeFunctionGlobally (r sel : Nat)
  | setAllowance (k balance maxRefill refill period timestamp : Nat)
  | updateAllowance (k maxRefill refill period : Nat)
  | setTransactionUnwrapper (t sel adapter : Nat)
  -- execution
  /-- `execTransactionFromModule` and `execTransactionFromModuleReturnData`
      (the same writes; they differ in what they return) -/
  | execFromModule (to value : Nat) (data : Bytes) (op : Nat)
  | execWithRole (to value : Nat) (data : Bytes) (op r : Nat)
  | execSigned (rt : RoleTx) (sig : Bytes)
  deriving DecidableEq

/-- The ABI ranges of the arguments (`address`, `bytes4`, `uint64`,
    `uint128`, `bytes32`, `enum Operation`, `enum ExecutionOptions`). -/
def Call.Valid : Call → Prop
  | .setUp o a t e => o < 2 ^ 160 ∧ a < 2 ^ 160 ∧ t < 2 ^ 160 ∧ e < 2 ^ 160
  | .transferOwnership o => o < 2 ^ 160
  | .setAvatar a => a < 2 ^ 160
  | .setTarget t => t < 2 ^ 160
  | .enableModule m => m < 2 ^ 160
  | .disableModule p m => p < 2 ^ 160 ∧ m < 2 ^ 160
  | .invalidate h => h.length = 32
  | .setEvaluator e => e < 2 ^ 160
  | .grantRole m r st en u => m < 2 ^ 160 ∧ r < 2 ^ 256 ∧ st < 2 ^ 64 ∧ en < 2 ^ 64 ∧ u < 2 ^ 128
  | .revokeRole m r => m < 2 ^ 160 ∧ r < 2 ^ 256
  | .renounceRole r => r < 2 ^ 256
  | .assignRoles m rs _ => m < 2 ^ 160 ∧ ∀ r ∈ rs, r < 2 ^ 256
  | .setDefaultRole m r => m < 2 ^ 160 ∧ r < 2 ^ 256
  | .allowTarget r t b o => r < 2 ^ 256 ∧ t < 2 ^ 160 ∧ b.length + 1 < 2 ^ 32 ∧ o < 4
  | .scopeTarget r t => r < 2 ^ 256 ∧ t < 2 ^ 160
  | .revokeTarget r t => r < 2 ^ 256 ∧ t < 2 ^ 160
  | .allowFunction r t s b o => r < 2 ^ 256 ∧ t < 2 ^ 160 ∧ s < 2 ^ 32 ∧ b.length + 1 < 2 ^ 32 ∧ o < 4
  | .allowFunctionGlobally r s b => r < 2 ^ 256 ∧ s < 2 ^ 32 ∧ b.length + 1 < 2 ^ 32
  | .revokeFunction r t s => r < 2 ^ 256 ∧ t < 2 ^ 160 ∧ s < 2 ^ 32
  | .revokeFunctionGlobally r s => r < 2 ^ 256 ∧ s < 2 ^ 32
  | .setAllowance k b m r p ts => k < 2 ^ 256 ∧ b < 2 ^ 128 ∧ m < 2 ^ 128 ∧ r < 2 ^ 128 ∧ p < 2 ^ 64 ∧ ts < 2 ^ 64
  | .updateAllowance k m r p => k < 2 ^ 256 ∧ m < 2 ^ 128 ∧ r < 2 ^ 128 ∧ p < 2 ^ 64
  | .setTransactionUnwrapper t s a => t < 2 ^ 160 ∧ s < 2 ^ 32 ∧ a < 2 ^ 160
  | .execFromModule to v _ op => to < 2 ^ 160 ∧ v < 2 ^ 256 ∧ op < 2
  | .execWithRole to v _ op r => to < 2 ^ 160 ∧ v < 2 ^ 256 ∧ op < 2 ∧ r < 2 ^ 256
  | .execSigned rt _ => rt.Valid

instance (c : Call) : Decidable c.Valid := by
  cases c <;> simp only [Call.Valid, RoleTx.Valid] <;> infer_instance

/-- One external call into Roles. For an execution, `inner` are the calls
    into Roles made during the avatar's call and `ok` whether it succeeds;
    other entry points ignore them. -/
inductive Act where
  | call (sender : Nat) (c : Call) (inner : List Act) (ok : Bool)

/-! ## Owner-only setters -/

/-- `Modifier.enableModule` (after `onlyOwner`). -/
def enableModule (s : Store) (m : Nat) : Option Store :=
  if m = 0 ∨ m = SENTINEL then none                      -- InvalidModule
  else if s.modules m ≠ 0 then none                      -- AlreadyEnabledModule
  else some { s with modules := upd (upd s.modules m (s.modules SENTINEL)) SENTINEL m }

/-- `Modifier.disableModule` (after `onlyOwner`). -/
def disableModule (s : Store) (prev m : Nat) : Option Store :=
  if m = 0 ∨ m = SENTINEL then none                      -- InvalidModule
  else if s.modules prev ≠ m then none                   -- AlreadyDisabledModule
  else some { s with modules := upd (upd s.modules prev (s.modules m)) m 0 }

/-- `Modifier.isModuleEnabled`. -/
def isModuleEnabled (s : Store) (m : Nat) : Bool := m ≠ SENTINEL ∧ s.modules m ≠ 0

/-- The membership word `grantRole` stores. -/
def memberWord (start end_ uses : Nat) : Nat :=
  start * 2 ^ 192 + (if end_ ≠ 0 then end_ else MAX64) * 2 ^ 128 + (if uses ≠ 0 then uses else MAX128)

/-- `Setup.grantRole` (after `onlyOwner`). -/
def grantRole (s : Store) (m r start end_ uses : Nat) : Option Store :=
  let s1 := { s with members := upd2 s.members r m (memberWord start end_ uses) }
  if isModuleEnabled s1 m then some s1 else enableModule s1 m

/-- `Setup.revokeRole` (after `onlyOwner`). -/
def revokeRole (s : Store) (m r : Nat) : Store := { s with members := upd2 s.members r m 0 }

/-- The loop of `Setup.assignRoles`: `memberOf[i]` out of range panics. -/
def assignRoles (s : Store) (m : Nat) : List Nat → List Bool → Option Store
  | [], _ => some s
  | _ :: _, [] => none
  | r :: rs, b :: bs =>
    (if b then grantRole s m r 0 0 0 else some (revokeRole s m r)).bind (assignRoles · m rs bs)

/-- `_storeScopeConfig`: write the buffer, pack the pointer with the options. -/
def storeScope (K : Bytes → Bytes) (code : Nat → Bytes) (buf : Bytes) (opt : Nat) :
    Option ((Nat → Bytes) × Nat) :=
  (extWrite K code buf).map fun (code', p) => (code', opt * 2 ^ 160 + p)

/-- What an owner-only setter writes: the storage and the code of
    accounts. `none` when it reverts. The `onlyOwner` check is in
    `ownerStep`. -/
def setter (X : Ext) (env : Env) (s : Store) (code : Nat → Bytes) : Call → Option (Store × (Nat → Bytes))
  | .transferOwnership o => some ({ s with owner := o }, code)
  | .setAvatar a => some ({ s with avatar := a }, code)
  | .setTarget t => some ({ s with target := t }, code)
  | .enableModule m => (enableModule s m).map (·, code)
  | .disableModule p m => (disableModule s p m).map (·, code)
  | .setEvaluator e =>
    if e = 0 then none                                   -- ZeroAddressNotAllowed
    else if code e = [] then none                        -- EvaluatorNotAContract
    else some ({ s with evaluator := e }, code)
  | .grantRole m r st en u => (grantRole s m r st en u).map (·, code)
  | .revokeRole m r => some (revokeRole s m r, code)
  | .assignRoles m rs bs => (assignRoles s m rs bs).map (·, code)
  | .setDefaultRole m r => some ({ s with defaultRoles := upd s.defaultRoles m r }, code)
  | .allowTarget r t buf opt =>
    if t = 0 then none else
    (storeScope X.K code buf opt).map fun (code', sc) =>
      ({ s with clearance := upd2 s.clearance r t 1, scope := upd2 s.scope r (targetKey t) sc }, code')
  | .scopeTarget r t => if t = 0 then none else some ({ s with clearance := upd2 s.clearance r t 2 }, code)
  | .revokeTarget r t => if t = 0 then none else some ({ s with clearance := upd2 s.clearance r t 0 }, code)
  | .allowFunction r t sel buf opt =>
    if t = 0 then none else
    (storeScope X.K code buf opt).map fun (code', sc) => ({ s with scope := upd2 s.scope r (fnKey t sel) sc }, code')
  | .allowFunctionGlobally r sel buf =>
    (storeScope X.K code buf 0).map fun (code', sc) => ({ s with scope := upd2 s.scope r (globalKey sel) sc }, code')
  | .revokeFunction r t sel => if t = 0 then none else some ({ s with scope := upd2 s.scope r (fnKey t sel) 0 }, code)
  | .revokeFunctionGlobally r sel => some ({ s with scope := upd2 s.scope r (globalKey sel) 0 }, code)
  | .setAllowance k b mx rf p ts =>
    let a : Allow := ⟨rf, if mx ≠ 0 then mx else MAX128, p, b, if ts ≠ 0 then ts else env.now⟩
    some ({ s with allowances := upd s.allowances k a }, code)
  | .updateAllowance k mx rf p =>
    let (b, ts) := accrue env.now (s.allowances k)
    let a : Allow := ⟨rf, if mx ≠ 0 then mx else MAX128, p, b, if ts < env.now then env.now else ts⟩
    some ({ s with allowances := upd s.allowances k a }, code)
  | .setTransactionUnwrapper t sel a => some ({ s with unwrappers := upd s.unwrappers (fnKey t sel) a }, code)
  | _ => none

/-- The owner-only entry points. -/
def Call.ownerOnly : Call → Bool
  | .transferOwnership _ | .setAvatar _ | .setTarget _ | .enableModule _ | .disableModule _ _
  | .setEvaluator _ | .grantRole _ _ _ _ _ | .revokeRole _ _ | .assignRoles _ _ _
  | .setDefaultRole _ _ | .allowTarget _ _ _ _ | .scopeTarget _ _ | .revokeTarget _ _
  | .allowFunction _ _ _ _ _ | .allowFunctionGlobally _ _ _ | .revokeFunction _ _ _
  | .revokeFunctionGlobally _ _ | .setAllowance _ _ _ _ _ _ | .updateAllowance _ _ _ _
  | .setTransactionUnwrapper _ _ _ => true
  | _ => false

/-- An owner-only setter called by `sender`: `onlyOwner`, then the setter. -/
def ownerStep (X : Ext) (env : Env) (w : World) (sender : Nat) (c : Call) : Option World :=
  if sender ≠ w.s.owner then none                       -- OwnableUnauthorizedAccount
  else (setter X env w.s w.code c).map fun (s', code') => { w with s := s', code := code' }

/-- `Setup.setUp` (`initializer`): `none` once initialized. -/
def setUpStep (w : World) (o a t e : Nat) : Option World :=
  if w.initialized then none                            -- AlreadyInitialized
  else if a = 0 ∨ t = 0 ∨ e = 0 then none               -- ZeroAddressNotAllowed
  else if w.s.modules SENTINEL ≠ 0 then none            -- SetupModulesAlreadyCalled
  else
    let s' : Store := { w.s with owner := o, avatar := a, target := t, evaluator := e,
                                 modules := upd w.s.modules SENTINEL SENTINEL }
    some { w with initialized := true, s := s' }

/-! ## Executions -/

/-- The role `r` as `EndToEnd.authorize` reads it. -/
def roleOf (s : Store) (r : Nat) : Role := ⟨s.clearance r, s.scope r⟩

/-- The registered unwrappers: `unwrappers[_key(to, selector)]`, the code
    at that address. -/
def reg (X : Ext) (w : World) : Nat → Nat → Option Unwrapper := fun t sel =>
  let a := w.s.unwrappers (fnKey t sel)
  if a = 0 then none else some (X.uw w a)

/-- The evaluator call: reverts (`EvaluatorNotAContract`) when `evaluator`
    has no code, else the oracle. -/
def evalOf (X : Ext) (w : World) : Evaluator :=
  if w.code w.s.evaluator = [] then fun _ _ _ => none else X.ev w

/-- `Roles._authenticate(roleKey)`: the module `_authenticatedModule`, if
    it holds a membership of `r` valid at `now`. -/
def authenticate (w : World) (now r : Nat) : Option Nat :=
  if r = 0 then none                                    -- NoMembership
  else
    let m := w.auth
    let mb := w.s.members r m
    if mb = 0 then none                                 -- NoMembership
    else if now < mb / 2 ^ 192 % 2 ^ 64 then none       -- MembershipNotYetValid
    else if now > mb / 2 ^ 128 % 2 ^ 64 then none       -- MembershipExpired
    else some m

/-- `Settlement._settle(module, roleKey, consumptions)`. -/
def settle (env : Env) (w : World) (m r : Nat) (cons : List Consumption) : Option World :=
  (settleAll (accrue env.now) w.s.allowances cons).map fun st =>
    { w with s := { w.s with allowances := st,
                             members := upd2 w.s.members r m (settleMembership (w.s.members r m)) } }

/-- `SignatureChecker.signedBy(hash, signature)`. A 65-byte signature is
    tried with `ecrecover` first (`v = signature[64]`, no other check);
    otherwise, or if that returns zero, the first 20 bytes name a contract
    whose `isValidSignature(hash, signature[20:])` decides. -/
def signedBy (X : Ext) (w : World) (h sig : Bytes) : Nat :=
  if sig.length < 20 then 0
  else
    let e := if sig.length = 65 then
      X.ecr h (sig.getD 64 0).val (wordVal (sig.take 32)) (wordVal ((sig.drop 32).take 32)) else 0
    if e ≠ 0 then e
    else
      let a := wordVal (sig.take 20)
      if w.code a ≠ [] ∧ X.erc w a h (sig.drop 20) = true then a else 0

/-- What a step records: one label per committed state change. -/
inductive Label where
  /-- an owner-only setter, by the owner -/
  | owner (c : Call)
  | setUp
  /-- `renounceRole(r)` by `m` -/
  | renounce (m r : Nat)
  /-- `invalidate(d)` by `m` -/
  | invalidate (m : Nat) (d : Bytes)
  /-- an execution starts, attributed to module `m` under role `r` -/
  | begin (m r : Nat)
  /-- it ends (settling the call if it succeeded) -/
  | finish (m r : Nat)
  deriving DecidableEq

mutual
/-- One call into Roles, with everything it runs: the world after and the
    labels of what it committed, or `none` when it reverts. -/
def stepAct (X : Ext) (env : Env) (w : World) : Act → Option (World × List Label)
  | .call sender c inner ok =>
    if ¬ c.Valid then none else
    match c with
    | .setUp o a t e => (setUpStep w o a t e).map (·, [.setUp])
    | .renounceRole r =>
      some ({ w with s := { w.s with members := upd2 w.s.members r sender 0 } }, [.renounce sender r])
    | .invalidate d => some ({ w with consumed := mark w.consumed sender d }, [.invalidate sender d])
    | .execFromModule to value data op =>
      -- nonReentrant, moduleOnly
      if w.guard then none else
      if w.auth ≠ 0 then none else                       -- AlreadyAuthenticated
      if w.s.modules sender = 0 then none else           -- NotAuthorized
      let w2 := { w with guard := true, auth := sender }
      let r := w2.s.defaultRoles sender                  -- _defaultRole
      if r = 0 then none else                            -- NoDefaultRole
      match authenticate w2 env.now r with
      | none => none
      | some m =>
        match authorize (reg X w2) (roleOf w2.s r) (evalOf X w2) to value data op with
        | none => none
        | some cons =>
          if ok then
            let (w3, ls) := stepList X env w2 inner
            (settle env w3 m r cons).map fun w4 =>
              ({ w4 with guard := false, auth := 0 }, .begin m r :: ls ++ [.finish m r])
          else
            -- the call failed: its frame, and everything in it, reverted;
            -- the entry point returns false without reverting
            some ({ w2 with guard := false, auth := 0 }, [.begin m r, .finish m r])
    | .execWithRole to value data op r =>
      if w.guard then none else
      if w.auth ≠ 0 then none else
      if w.s.modules sender = 0 then none else
      let w2 := { w with guard := true, auth := sender }
      match authenticate w2 env.now r with
      | none => none
      | some m =>
        match authorize (reg X w2) (roleOf w2.s r) (evalOf X w2) to value data op with
        | none => none
        | some cons =>
          if ok then
            let (w3, ls) := stepList X env w2 inner
            (settle env w3 m r cons).map fun w4 =>
              ({ w4 with guard := false, auth := 0 }, .begin m r :: ls ++ [.finish m r])
          else none                                      -- ModuleTransactionFailed
    | .execSigned rt sig =>
      if w.guard then none else
      if w.auth ≠ 0 then none else
      let d := digest X.K env.chainId env.self rt
      -- the ERC-1271 static call runs with the guard set
      let signer := signedBy X { w with guard := true } d sig
      match relay X.K env.chainId env.self env.now (fun a => decide (w.s.modules a ≠ 0)) w.consumed rt signer with
      | none => none
      | some (cs, x) =>
        let w2 := { w with guard := true, auth := signer, consumed := cs }
        match authenticate w2 env.now x.roleKey with
        | none => none
        | some m =>
          match authorize (reg X w2) (roleOf w2.s x.roleKey) (evalOf X w2) x.to x.value x.data x.op with
          | none => none
          | some cons =>
            if ok then
              let (w3, ls) := stepList X env w2 inner
              (settle env w3 m x.roleKey cons).map fun w4 =>
                ({ w4 with guard := false, auth := 0 }, .begin m x.roleKey :: ls ++ [.finish m x.roleKey])
            else none
    | c => (ownerStep X env w sender c).map (·, [.owner c])

/-- The calls made during the avatar's call, in order; each commits or
    reverts on its own. -/
def stepList (X : Ext) (env : Env) (w : World) : List Act → World × List Label
  | [] => (w, [])
  | a :: as =>
    match stepAct X env w a with
    | some (w', ls) =>
      let (w'', ls') := stepList X env w' as
      (w'', ls ++ ls')
    | none => stepList X env w as
end

end Access
