# Access: Core as a state machine

Who can change what in Roles, who an execution runs for, that executions
never interleave, that a scope's pointer reads what the owner stored, and
that only a module's own signature authorizes a relayed execution. The spec
these theorems prove is [`specs/core.md`](../../specs/core.md).

```
cd formal
lake build Access access-model
cd .. && bun test test/formal/access-lean.spec.ts
```

Transcribed from `contracts-v3-next` at `cad7518b`, with
core-contracts 5.0.0.

## The model

`State.lean` transcribes every external entry point that can write
(`setUp`, the owner's setters, `renounceRole`, `invalidate`, and the four
executions), as `stepAct` on a `World`: the storage record (`Store`, plus
`initialized` and `consumed`), the two transient slots (`guard`, `auth`),
and the code of every account. It reuses, rather than repeats,
`EndToEnd.authorize` (`_authorize`), `EndToEnd.settleAll` /
`settleMembership` (`_settle`), `EndToEnd.accrue`, `EndToEnd.digest` and
`EndToEnd.relay` (the `RoleTx` digest and relay checks).

An `Act` is one call into Roles: sender, entry point and arguments, and,
for an execution, the calls into Roles made during the avatar's call (by
any sender) and whether the call succeeds. Each inner call commits or
reverts on its own; a failed call reverts all of them. This covers every
interleaving of calls into Roles during an execution.

External code is an oracle (`Ext`): keccak256, the evaluator, unwrappers,
`ecrecover`, ERC-1271 `isValidSignature`. Each is called with
`STATICCALL` (`view` interfaces; `signer.staticcall`), so each is a
function returning a value: none can write (the modelling fact behind "the
evaluator cannot write").

`stepAct` also returns a label per committed state change: `owner c`,
`setUp`, `renounce m r`, `invalidate m d`, `begin m r`, `finish m r`.
`Steps.lean` gives each label its relation (`One`) and proves that every
call is a chain of them (`act_steps`). The theorems are about `One` and
`Steps`; `Run.lean` lifts them to sequences of transactions at different
block times (`runTop`, `Runs`).

Deviations from the code (each in the file headers): numbers are `Nat`
with ABI ranges as `Call.Valid`; packed words are sums; reverts are
`none`; events are not modelled; condition buffers are shorter than
`2^32 - 1` bytes.

## Theorems

| Theorem                                                                                  | Statement                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     |
| ---------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `act_steps` (`Steps`)                                                                    | Every call that commits, with whatever it runs during the avatar's call, is a chain of labelled steps, each satisfying its relation.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          |
| `nonOwner_one`, `nonOwner_steps` (`Owner`), `nonOwner_runs` (`Run`)                      | **What anyone but the owner can change.** A step that is not the owner's leaves the configuration (`cfgOf`: owner, avatar, target, evaluator, modules, clearances, scope words, allowance parameters, unwrappers, default roles), all code and `initialized` unchanged; changes a membership only for its actor and only by `settleMembership` (one use) or clearing it; sets `consumed` entries only for its actor; and changes an allowance only by settling it at the block time. Over any chain or run: memberships only lose uses (`MemberDecr`), and only of modules that acted; `consumed` is only set, only by actors; no allowance gains (`NoGain`). |
| `owner_needed` (`Owner`)                                                                 | **Only the owner changes configuration.** If a chain changes the configuration or code, grants or extends a membership, or lets an allowance pay out more, one of its steps is the owner's.                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
| `spent_noGain` (`Owner`)                                                                 | **Settling never adds.** An allowance settled at `now` accrues, at every later time, at most what it would have without the execution (via `Allowance.accrue_accrue`). Its stored balance can rise (the accrual is written); what it can pay out cannot.                                                                                                                                                                                                                                                                                                                                                                                                      |
| `consumed_mono`, `code_stable` (`Owner`)                                                 | No step of anyone, the owner included, clears `consumed` or changes code that is there.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| `exec_guarded` (`Exec`)                                                                  | **`nonReentrant`.** With the guard set, every execution entry point reverts, for any caller and arguments.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    |
| `guarded_act`, `exec_shape` (`Exec`)                                                     | **What can happen during the avatar's call**: only owner setters (by the owner), `renounceRole`, `invalidate` (and `setUp`, blocked by `initialized`); an execution's labels are `begin`, those, `finish`.                                                                                                                                                                                                                                                                                                                                                                                                                                                    |
| `steps_noNest` (`Exec`), `runTop_noNest`, `runTop_idle` (`Run`)                          | **Executions never interleave**: in any chain from a world with the guard off, and in any run, no execution begins while another is open; between transactions the transient slots are zero.                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| `exec_attributed` (`Exec`)                                                               | **Attribution.** A committed execution ran for module `m` under role `r`: `m` sent it and is enabled (with `r = defaultRoles[m]` for `execTransactionFromModule*`), or `m = roleTx.module`, `signedBy` returned `m` on the digest, `m` is enabled, the digest was unused and the deadline not passed (and the transaction is the `RoleTx`'s). `m`'s membership of `r ≠ 0` was valid at the block time; `_authorize` passed; the call either failed (only `execTransactionFromModule*`, nothing changes) or succeeded and `_settle` charged the consumptions and one use of `members[r][m]` as the call left them.                                             |
| `membersWf_steps` (`Exec`)                                                               | A membership is cleared or has a use left: so the membership `_authenticate` accepts has one.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
| `relayed_once` (`Exec`)                                                                  | **A signed `RoleTx` executes at most once**: after a relay of it commits, every later relay of it reverts, with any signature, after any steps of anyone. Subsumes `EndToEnd.run_once` (relays and invalidations only), now for the whole contract.                                                                                                                                                                                                                                                                                                                                                                                                           |
| `signedBy_sound`, `relayed_signed` (`Signature`)                                         | **Only the module's own signature.** With `ecrecover` an oracle satisfying ECDSA unforgeability (`EcdsaSound`: a non-zero result is an address whose key signed the hash), a relayed execution ran only if `roleTx.module` signed the digest, or the signature names it in its first 20 bytes, it has code, and its own `isValidSignature` approved.                                                                                                                                                                                                                                                                                                          |
| `high_s_accepted` (`Signature`)                                                          | No `s ≤ n/2` check: a signature and its high-`s` twin give the same signer (with `Malleable`, the ECDSA fact). Harmless: `relayed_once`.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| `runInit_initCode`, `pointer_inert` (`ExtCode`)                                          | **The creation code returns `0x00 ++ buf`**, run on an interpreter of its six opcodes; pointer code halts at its first byte.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| `extWrite_read` (`ExtCode`), `allow_reads`, `reads_persist`, `ptrInv_steps` (`Pointers`) | **A scope's pointer reads what the owner stored.** After `allowTarget` / `allowFunction` / `allowFunctionGlobally` of `buf` with options `opt`, the scope word is `opt << 160 ‖ ptrOf buf` and the pointer reads `buf`; what a pointer reads never changes afterwards; `PtrInv` (code at pointer addresses is pointer code) holds through every step. With `owner_needed`: what the evaluator reads for a scope is what the owner last stored for it.                                                                                                                                                                                                         |

`NonVacuity.lean` runs the model (by `decide`): the owner configures a
role and a non-owner's setter is refused; an execution commits with a
nested attempt refused and a renounce during the call, charging one use; a
relay commits and its replay is refused.

All theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

## Assumptions

- **Oracles**: the evaluator, unwrappers and `isValidSignature` are
  arbitrary functions of the world (static calls). `ecrecover` satisfies
  `EcdsaSound` where `relayed_signed` says so.
- **EVM**: code at an address never changes once there (EIP-6780; and
  pointer code never runs anything).
- **Sizes**: arguments in their ABI ranges; buffers shorter than
  `2^32 - 1` bytes; block times below `2^64`.
- The avatar executes the call Core forwards (`IAvatar(target)`), and
  reports whether it succeeded; what it does besides calling Roles is not
  modelled.

## Findings

- **High-`s` signatures are accepted; `v` is not normalized**
  (`SignatureChecker.signedBy` calls `ecrecover` directly). A signature's
  twin `(r, n - s, v ^ 1)` executes a fresh `RoleTx` (tested); `v ∈ {0, 1}`
  is refused (tested). No replay: `consumed` is keyed on signer and digest
  (`relayed_once`). Wallets producing `v ∈ {0, 1}` signatures cannot relay;
  the off-chain `RoleTx` "signature" is not unique, so it must not be used
  as an identifier.
- **A 65-byte ERC-1271 signature can be shadowed by `ecrecover`.** A
  contract signature whose payload is 45 bytes is tried as ECDSA first; if
  `ecrecover` returns an address, that address is the signer and the
  contract is not asked: the relay reverts `NotAuthorized`. Concrete case
  in the test: `signer ‖ 0x00…03 (12 bytes) ‖ 0x00…09 (32 bytes) ‖ 0x1b`.
  Liveness only: impersonating a module this way needs an ECDSA forgery.
- **An ERC-1271 module authorizes whatever its `isValidSignature`
  approves.** By design ("its own approval"), but a permissive
  implementation (as `AccessApproveAll` in the test) lets anyone relay as
  that module.
- **Uses count successful executions only.** `execTransactionFromModule*`
  with a failing call charges no use and no allowance: a module with one use
  left can try any number of failing calls.
- `renounceRole` emits `RevokeRole` even for a membership that does not
  exist; `0x1` (`SENTINEL`) passes `moduleOnly`'s `modules[msg.sender] ≠ 0`
  but can neither send transactions nor be granted a role (`enableModule`
  rejects it).

## Differential test

`test/formal/access-lean.spec.ts` (`ACCESS_STEPS`, `ACCESS_SEED`) runs the
driver `access-model` (`DiffAccess.lean`: a stateful `stepAct`) beside a
deployed `Roles` with `MockScriptedEvaluator`. Actors are five
`AccessPuppet`s (contracts that forward calls; the owner is one, so it can
act during executions), three EOAs, and an ERC-1271 module
(`TestERC1271Signer`). Random top-level calls: every setter by the owner
or not (including `setUp`, `transferOwnership`, unwrappers with and
without code, evaluators without code), `renounceRole`, `invalidate`,
direct executions (all three entry points) and relayed ones (ECDSA,
ERC-1271, high-`s` twins, garbage, truncated, other modules, expired,
replays). Executions target `MockRecorder` or `AccessScript`, which makes
1–4 calls into Roles during the call (owner setters, renounces,
invalidations, nested executions) through puppets, and sometimes fails
afterwards. Each call is a raw transaction at a block time the test sets.
After each, the outcome is compared, and every storage word the model
has over every address, role, key and digest the run used (owner, avatar,
target, evaluator, `initialized`, `modules`, memberships, clearances,
scope words, the code at every scope pointer, allowances, unwrappers,
default roles, `consumed`), and the model's steps: exactly one execution
per committed execution, and one step per inner call that committed on
chain.

Three seeds of 600 calls (after a 28-call preamble by the owner): 0
differences. 692 calls committed, 1,192 reverted; 1,264 executions, 221
executed; 339 calls made during executions (130 nested executions, all
refused on chain and in the model; 153 committed); 399 owner steps; 121
setters by non-owners refused; relays executed with ECDSA (17) and ERC-1271
(29) signatures, 13 high-`s` twins and 75 re-submissions of earlier
signatures (one executed, the model agreeing). A second test runs the
signature cases of the findings deterministically, each against the model.

Planted bugs, each reverted afterwards: `revokeTarget` writing `Target`
instead of `None` in the model is caught on seeds 2 and 3 (seed 1 never
revokes a set target); removing the guard check from the model's
`execTransactionWithRole` is caught on all three seeds (a nested execution
in Lean's steps), and breaks the proofs of `act_steps` and `exec_guarded`.

## Not covered

- The evaluator, unwrappers and the avatar are oracles: what a role can do
  through them is the other libraries' subject (`EndToEnd`, `MultiSend`,
  `Evaluate`).
- Events are not modelled (the other differential tests compare them).
- Gas: out-of-gas reverts are reverts; the model does not say when they
  happen.
- A real Safe as avatar, and owner changes made by the Safe's owners, are
  not in the test (the owner is a puppet).
