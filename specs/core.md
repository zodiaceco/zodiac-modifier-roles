# Core

What `Roles` (`contracts/Roles.sol`, `contracts/core/`) stores, who may call
each entry point, what each may write, and the invariants that follow.
Inherited behaviour comes from core-contracts 5.0.0 (`Modifier`, `Module`,
`Ownable`, `Initializable`, `SignatureChecker`, `ExecutionTracker`).

The Lean library `formal/Access` transcribes this contract as a state
machine and proves the claims marked **[proven]**, naming the theorem.
Claims marked **[tested]** are checked against the deployed contract by
`test/formal/access-lean.spec.ts`. Claims marked **[EVM]** are facts about
the EVM that the proofs take as given.

## 1. Storage

| Variable                    | Type                 | Meaning                                                                                    |
| --------------------------- | -------------------- | ------------------------------------------------------------------------------------------ |
| `_initialized`              | `bool`               | `setUp` has run                                                                            |
| `owner`                     | `address`            | may call every setter (§3)                                                                 |
| `avatar`                    | `address`            | the account the roles act for; read by evaluators (`Module.avatar`), not by Core           |
| `target`                    | `address`            | where executions are sent: `IAvatar(target).execTransactionFromModuleReturnData`           |
| `consumed[signer][hash]`    | `bool`               | a signed digest used by an execution or invalidated by its signer                          |
| `modules[a]`                | `address`            | linked list of enabled modules from `SENTINEL = 0x1`; `a` is enabled when `modules[a] ≠ 0` |
| `roles[r].members[m]`       | `uint256`            | membership: `start (64) ‖ end (64) ‖ usesLeft (128)`; `0` = none                           |
| `roles[r].clearance[t]`     | `Clearance`          | `None`, `Target` or `Function`: which scope entries apply to calls to `t`                  |
| `roles[r].scopeConfig[key]` | `uint256`            | scope entry: `options (2) << 160 ‖ pointer (160)`; `0` = none                              |
| `allowances[k]`             | `Allowance`          | `refill`, `maxRefill`, `period` (parameters), `balance`, `timestamp` (state)               |
| `unwrappers[key]`           | `address`            | transaction unwrapper (adapter) for a target and selector                                  |
| `defaultRoles[m]`           | `bytes32`            | role used by `execTransactionFromModule*` for module `m`                                   |
| `evaluator`                 | `address`            | the condition evaluator, called with `STATICCALL`                                          |
| `_reentrancyGuard`          | `bool`, transient    | an execution is in progress                                                                |
| `_authenticatedModule`      | `address`, transient | the module the current execution runs for                                                  |

Scope keys: target entry `t ‖ 0xFF…FF (12 bytes)`, function entry
`t ‖ selector ‖ 0 (8 bytes)`, global entry `0 (20 bytes) ‖ selector ‖ 0`.
An unwrapper key is a function key. The condition buffer a `pointer` holds
is the runtime code of the pointer contract minus its leading `0x00`
(`ExtCode`, §5).

The **configuration** is all of the above except memberships, allowance
`balance` and `timestamp`, `consumed` and the transient slots.

## 2. Entry points

Every external function that can write. Views (`membershipOf`,
`accruedAllowance`, `consumed`, `isModuleEnabled`, `getModulesPaginated`
and the public getters) are not listed.

| Entry point                                                                | Caller                                                         | Writes                                                                                                       |
| -------------------------------------------------------------------------- | -------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------ |
| `setUp(params)`                                                            | anyone, once (`initializer`); the constructor calls it         | `_initialized`, `owner`, `avatar`, `target`, `evaluator`, `modules[SENTINEL]`                                |
| `transferOwnership(o)`                                                     | owner                                                          | `owner`                                                                                                      |
| `setAvatar(a)`, `setTarget(t)`                                             | owner                                                          | `avatar`, `target`                                                                                           |
| `enableModule(m)`, `disableModule(prev, m)`                                | owner                                                          | `modules`                                                                                                    |
| `setEvaluator(e)`                                                          | owner                                                          | `evaluator` (non-zero, with code)                                                                            |
| `grantRole(m, r, start, end, uses)`                                        | owner                                                          | `members[r][m]` (`end = 0` → never, `uses = 0` → unlimited `2^128 - 1`); enables `m` if needed               |
| `revokeRole(m, r)`                                                         | owner                                                          | `members[r][m] = 0`                                                                                          |
| `assignRoles(m, rs, bs)`                                                   | owner                                                          | `grantRole(m, r, 0, 0, 0)` or `revokeRole(m, r)` per entry                                                   |
| `setDefaultRole(m, r)`                                                     | owner                                                          | `defaultRoles[m]`                                                                                            |
| `allowTarget(r, t, buf, opt)`                                              | owner                                                          | `clearance[r][t] = Target`, target entry; deploys `buf` (§5)                                                 |
| `scopeTarget(r, t)`, `revokeTarget(r, t)`                                  | owner                                                          | `clearance[r][t] = Function` / `None`                                                                        |
| `allowFunction(r, t, sel, buf, opt)`, `allowFunctionGlobally(r, sel, buf)` | owner                                                          | function / global entry (global: options `None`); deploys `buf`                                              |
| `revokeFunction(r, t, sel)`, `revokeFunctionGlobally(r, sel)`              | owner                                                          | deletes the entry                                                                                            |
| `setAllowance(k, …)`, `updateAllowance(k, …)`                              | owner                                                          | `allowances[k]` (update: accrues under the old parameters first)                                             |
| `setTransactionUnwrapper(t, sel, a)`                                       | owner                                                          | `unwrappers[key]`                                                                                            |
| `renounceRole(r)`                                                          | anyone                                                         | `members[r][msg.sender] = 0`                                                                                 |
| `invalidate(hash)`                                                         | anyone                                                         | `consumed[msg.sender][hash] = true`                                                                          |
| `execTransactionFromModule(…)`, `execTransactionFromModuleReturnData(…)`   | an enabled module, under `defaultRoles[msg.sender]`            | transient slots; after a successful call, settlement (§4). A failed call returns `false` and settles nothing |
| `execTransactionWithRole(…, r)`                                            | an enabled module                                              | as above; a failed call reverts                                                                              |
| `execTransactionWithRoleSigned(roleTx, sig)`                               | anyone, with a signature of `roleTx.module`, an enabled module | `consumed[module][digest] = true`, then as above; a failed call reverts (and with it the mark)               |

All arguments are in their ABI ranges (the calldata decoder reverts
otherwise). Buffers are shorter than `2^32 - 1` bytes (calldata that large
exceeds any block's gas).

## 3. Access control

**Owner only.** Only a step by the current `owner` changes the
configuration, adds code, grants or extends a membership, or raises what an
allowance can pay out. **[proven]** `owner_needed` (any chain of steps),
`nonOwner_runs` (any run of transactions).

**What anyone else can change.** A step that is not the owner's changes
storage only by:

1. settling an execution: each allowance an execution consumed is accrued to
   the block time and reduced by the amount (its stored `balance` may go up,
   by the accrual; what it can pay out at any later time never does), its
   `timestamp` set to the accrued one; one use of the executing module's
   membership of the role is taken (cleared at the last use; unlimited
   memberships unchanged);
2. `renounceRole`: clearing the caller's own membership;
3. marking `consumed[m][d]`: `invalidate` by `m`, or a signed execution
   signed by `m` (only ever `false → true`);
4. the transient slots, set during an execution and reset at its end.

**[proven]** `nonOwner_one` (each step, with its actor), `nonOwner_steps`,
`nonOwner_runs`: no configuration or code changes; a membership changes only
by losing uses or being cleared (`MemberDecr`), and only for a module that
acted (sent, signed, renounced); `consumed` only for an actor, only set; no
allowance gains (`NoGain`: same parameters, accrued balance at every time
from the block on at most what it was, `spent_noGain`). **[tested]** non-owner
calls to every setter revert, on random sequences.

**The evaluator cannot write.** `IEvaluator.evaluate` and
`ITransactionUnwrapper.unwrap` are `view`: Solidity calls them with
`STATICCALL`, and every state change in a static context reverts
(`SSTORE`, `TSTORE`, `LOG*`, `CREATE*`, `SELFDESTRUCT`, value transfers),
in every call it makes. The same holds for ERC-1271 `isValidSignature`
(`signer.staticcall`). **[modelling fact]** these are functions returning
values in the model.

**No one clears `consumed`**, the owner included. **[proven]** `consumed_mono`.

**`setUp` runs once.** After the constructor, `setUp` reverts
(`AlreadyInitialized`). **[tested]**

## 4. Executions

**Attribution.** An execution under role `r` runs only if:

- the module `m` it runs for sent it and is enabled (`modules[m] ≠ 0`), or
  `m = roleTx.module`, `signedBy(digest(roleTx), sig) = m`, `m` is enabled,
  `consumed[m][digest]` was unset and `block.timestamp ≤ deadline`;
- `r ≠ 0` and `m`'s membership of `r` is set, `start ≤ block.timestamp ≤
end`; a set membership always has a use left;
- `_authorize` passed (every executed transaction passed its permission,
  `EndToEnd.executed_authorized`).

The use is charged after the call to `members[r][m]` as it is then.
**[proven]** `exec_attributed`, `membersWf_steps`, `relayed_signed`.
**[tested]** on random sequences.

**Reentrancy.** All four execution entry points are `nonReentrant` (a
transient flag); `moduleOnly` / `moduleOnlySigned` add core-contracts'
`_authenticatedModule` guard. While an execution's call is in progress:

- every execution entry point reverts, for every caller (**[proven]**
  `exec_guarded`);
- the only state changes possible are the owner's setters (by the owner, for
  example when the avatar is the owner and the role may call Roles),
  `renounceRole` and `invalidate` by their callers (**[proven]**
  `guarded_act`, `exec_shape`);
- so executions never interleave: in any run, no execution begins while
  another is open (**[proven]** `steps_noNest`, `runTop_noNest`), and
  between transactions both transient slots are zero (`runTop_idle`).

After the call `_settle` reads storage as the call left it: it accrues each
allowance from storage, so an owner's change during the call is respected,
and re-reads the membership, so a renounce or revoke during the call is not
undone (**[proven]** `exec_attributed`, `EndToEnd.settle_spec`).
**[tested]** nested executions (refused), owner setters, renounces and
invalidations from inside executions, failing calls.

**Signed executions run at most once.** Once a relayed `RoleTx` commits,
every later relay of it reverts, with any signature, after any steps.
**[proven]** `relayed_once` (subsumes `EndToEnd.run_once`).

## 5. Condition buffers (`ExtCode`)

`ExtCode.write(buf)` computes the CREATE2 address of creation code
`63 ‖ len(buf)+1 (4 bytes) ‖ 80 60 0e 60 00 39 60 00 f3 ‖ 00 ‖ buf` under
the ERC-2470 factory with salt 0, and deploys it there unless code is
already there. The creation code returns `0x00 ‖ buf`; the evaluator reads
the code from offset 1.

- The creation code returns exactly `0x00 ‖ buf` (**[proven]**
  `runInit_initCode`, on an interpreter of the six opcodes it uses).
- Pointer code halts at its first byte (**[proven]** `pointer_inert`); code
  never changes once deployed (**[EVM]**, EIP-6780), and no step of Roles
  changes code that is there (**[proven]** `code_stable`).
- After `allowTarget` / `allowFunction` / `allowFunctionGlobally` of `buf`,
  the scope word is `opt << 160 ‖ ptrOf(buf)` and the pointer reads `buf`;
  what it reads never changes after
  (**[proven]** `allow_reads`, `reads_persist`, `ptrInv_steps`). **[tested]**
  the code at every scope pointer equals the model's.

## 6. Signatures

`signedBy(hash, sig)`: shorter than 20 bytes → none. 65 bytes → `ecrecover(hash,
v = sig[64], r, s)`, accepted if non-zero. Otherwise, or if that is zero, the
first 20 bytes are a contract that must answer `isValidSignature(hash,
sig[20:])` with `0x1626ba7e`.

- Only the module's own key (ECDSA) or its own `isValidSignature`
  approves (**[proven]** `signedBy_sound`, `relayed_signed`, with
  `ecrecover` an oracle satisfying ECDSA unforgeability).
- No `s ≤ n/2` check, no `v` normalization: high-`s` twins verify, `v ∈
{0, 1}` does not (**[proven]** `high_s_accepted`; **[tested]**). Twins do
  not replay: `consumed` is keyed on signer and digest.
- A 65-byte contract signature (a 45-byte payload) is tried as ECDSA first;
  if `ecrecover` returns an address, that is the signer, and the contract
  is not asked (**[tested]**: refused).
