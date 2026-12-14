# End to end: how authority composes across contracts

The other libraries each prove one contract or function faithful. This one
is about how they compose: Core with the evaluator it calls, MultiSend
batches checked one by one and settled together, signed `RoleTx` relayed by
anyone, and who an execution is attributed to.

```
cd formal
lake build EndToEnd
```

Transcribed from `contracts-v3-next` at `cad7518b`, against
`evaluator-next`.

## The top-level statement

`Top.lean`, `roles_authorizes_only_permitted`: assume every registered
unwrapper is `MultiSendUnwrapper` and Core's scopes hold conditions packed by
`Evaluator.pack`. When `_authorize` lets a call through (calldata shorter
than `2^200` bytes), the transactions the avatar executes (the call, or
exactly those MultiSend runs) are each `Permitted` (a scope for its target
and selector, options allowing its value and operation), and for each,
either its scope has no condition, or its calldata is the standard ABI
encoding of a value `v` the condition's shapes describe and the condition's
rules pass when evaluated on `v` itself (`Evaluate.evaluateSpec`).

A condition packed by the SDK's `checkAndPack` is `Stored.ofSdk`, one packed
by `Evaluator.pack` is `Stored.ofPack`; `Stored.ofSdk_reads` / `ofPack_reads`
(from `ConditionPacking.pack_certain`) says the evaluator reading those bytes
sees exactly its shapes and rules.

It composes `executed_authorized` (Core, any evaluator), `checks_exec`
(MultiSend), and, for the deployed evaluator (`evNext`), `strict_reading`
and `evaluate_faithful` through `evNext_passed`: a pass of
`evaluator-next` means exactly that. Allowances are bounded separately, for
any evaluator output (`settle_spec`, `Allowance.settle_limit`). The steps it
takes beyond the libraries (the stored condition is what `Evaluator.pack`
wrote, which `ConditionPacking` reads back; the pointer's code does not
change) are listed in the file.

## Core: every executed transaction passed its permission

`Authorize.lean` transcribes `Authorization._authorize` and `_transaction`:
scope resolution (target or function entry, then the global entry), the
calldata length check, the execution options, and the evaluator call.
`MultiSend.checks` is the dispatch to batches.

| Theorem                                                 | Statement                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
| ------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `executed_authorized` (`Authorize`)                     | **Every transaction the avatar executes passed its permission.** If every registered unwrapper is `MultiSendUnwrapper` and `_authorize` lets a call through with consumptions `cons`, the avatar executes the call itself (no unwrapper for it) or exactly the transactions `MultiSend`'s loop runs (`MultiSend.checks_exec`). The evaluator passed each of them on its own calldata and scope, in order, with the consumptions threaded from `[]` to `cons` (`Chain`), and each was `Permitted`: empty or with a full selector, a non-zero scope, options that allow its value and operation. For every evaluator. |
| `resolve_cases`                                         | A transaction resolves a non-zero scope only through the target entry of a `Target` target, the function entry for its own target and selector on a `Function` target, or the global entry for its selector; the last two only with a full selector.                                                                                                                                                                                                                                                                                                                                                                |
| `resolve_short`, `authorize_short`                      | Calldata shorter than four bytes resolves only a target entry: it goes through only as one empty call under a target entry, never through an unwrapper, a function or a global entry.                                                                                                                                                                                                                                                                                                                                                                                                                               |
| `fnKey_ne_targetKey`, `fnKey_inj`, `globalKey_ne_fnKey` | The scope keys do not collide: a function entry is never a target entry, function keys determine target and selector, and a global entry is never the function entry of a non-zero target.                                                                                                                                                                                                                                                                                                                                                                                                                          |

## Settlement

`Settle.lean` transcribes `Settlement._settle` / `_consume`, and
`Accrual.accrue` (`accrue`).

| Theorem                  | Statement                                                                                                                                                                                                                                                                                                                                                                                                                              |
| ------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `settle_spec` (`Settle`) | **Settlement deducts the total per allowance.** `_settle` succeeds exactly when, for every allowance, the amounts consumed from it in this execution (all transactions of a batch, duplicate entries included) total at most its balance accrued from storage after the call. It then stores that balance minus the total, with the accrued timestamp, and leaves every other allowance as it was. For any `accrue` with `AccrueIdem`. |
| `accrue_idem`            | `Accrual.accrue` has `AccrueIdem`: accruing again at the same block time, after writing the accrued timestamp, changes nothing.                                                                                                                                                                                                                                                                                                        |
| `settleMembership_spec`  | An execution is one use, batches included: a limited membership loses one use and keeps its validity window, or is cleared at its last use.                                                                                                                                                                                                                                                                                            |

So whatever the evaluator returns, no execution takes more from an
allowance than it holds at settlement. How much accrues over time (the
spending limit) is the [`Allowance`](../Allowance/README.md) library's subject.

## Signed `RoleTx`

`RoleTx.lean` transcribes `RoleTxLib.hashStruct`, core-contracts'
`hashTypedData` (domain: chain id and the Roles Modifier's address), and the
checks of a relayed call: `moduleOnlySigned` (signer non-zero and an enabled
module, digest not consumed by it, then marked) and
`execTransactionWithRoleSigned` (signer is `roleTx.module`, deadline not
passed). The signature check itself (`signedBy`: ECDSA, or ERC-1271) is not
modelled: the model takes the signer it returns.

| Theorem                   | Statement                                                                                                                                                                                                                                                                                                                                       |
| ------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `digest_binds` (`RoleTx`) | **The digest binds the transaction.** Two `RoleTx` with their chain and Roles Modifier that have the same digest are equal in every field (target, value, calldata, operation, role, module, salt, deadline), chain and Roles Modifier, unless keccak256 collides on two of the inputs the two digests hash (`CollisionIn K xs`, as on `main`). |
| `relay_ok`                | An accepted relay runs exactly the signed transaction under the signed role, attributed to the signed module, which is the signer and an enabled module; the block time is at most the deadline; the digest was unused by that module and is marked used.                                                                                       |
| `run_once`                | **Each signed transaction executes at most once** per Roles Modifier, in any sequence of relays and `invalidate` calls, and never after its signer invalidated it. No assumption on keccak256.                                                                                                                                                  |

Assumptions: keccak256 is a parameter `K` with 32-byte outputs; field values
in their ABI ranges (`RoleTx.Valid`), which the calldata decoder enforces.

`NonVacuity.lean` (built with the library): a two-transaction batch that
`authorize` lets through with charges, a settlement with duplicate entries
after two refills, an accepted relay that is refused on replay and after its
deadline.

## Tests

All three need the Lean driver (`lake build multisend-model`) and are skipped
without it. `MockScriptedEvaluator` (`contracts/__test__/mocks/`) is an
evaluator whose verdict is a fixed function of the transaction, mirrored in
the driver: it records every transaction it is asked about as a consumption
(settled as a `ConsumeAllowance` event, so the events list what Core
checked), fails some by status and charges some.

- `test/formal/core-lean.spec.ts` (`CORE_CASES`, `CORE_SEED`): each case gives
  a fresh role random target, function and global entries (in random order,
  with random options; sometimes MultiSend itself), three allowances (with
  and without refill, caps, balances above the cap) and a membership with
  limited or unlimited uses. Then one to three executions: single calls of
  every calldata length, MultiSend batches (valid, truncated, empty, short,
  with value, called instead of delegatecalled), and calls to MultiSend that
  are not batches. After each, the outcome (revert, failed call, success),
  the `ConsumeAllowance` events, the membership and every allowance (balance
  and timestamp) are compared with `authorize` + `settleAll` +
  `settleMembership`. Three seeds of 400 roles, 2,385 executions: 0
  differences. 555 settled (349 charging an allowance), 75 calls failed at
  the avatar, 1,755 reverted, for every reason Core has
  (`TransactionNotAllowed`, `FunctionSignatureTooShort`,
  `MalformedMultiEntrypoint`, `ConditionViolation`, `AllowanceExceeded`,
  `SendNotAllowed`, `DelegateCallNotAllowed`, `NoMembership`); 811 were calls
  to MultiSend.
- `test/formal/multisend-lean.spec.ts`: part 4 runs batches through Roles
  (see [MultiSend](../MultiSend/README.md#differential-test)).
- `test/formal/roletx-lean.spec.ts` (`ROLETX_CASES`, `ROLETX_STEPS`,
  `ROLETX_SEED`): the Lean `structHash` and `digest` (with an executable
  keccak256, `Keccak.lean`) equal viem's EIP-712 hashes for random `RoleTx`,
  chains and addresses. Then a random sequence on chain: signed executions by
  three modules of two roles and a non-module, for the signer's module or
  another, under its role, another or none, with deadlines passed or not and
  reused salts; replays of earlier submissions; invalidations. Each is
  signed over the Lean digest and relayed by a non-module, and compared with
  `relay` (then membership and `authorize`): whether it executes, the call
  the target saw, whose membership paid the use (attribution to
  `roleTx.module` under `roleTx.roleKey`), and the `consumed` mark on chain
  after every step. Three seeds: 3,000 digests equal; 1,800 steps with 0
  differences, 483 executed, 1,140 refused (541 replays submitted), 177
  invalidations.

## Attribution and reentrancy

Proven in [`Access`](../Access/README.md) (`exec_attributed`,
`runTop_noNest`, `exec_guarded`), on a state machine of the whole Core. The argument, as the proof follows it:

1. All four execution entry points are `nonReentrant` (a transient flag), and
   `moduleOnly` / `moduleOnlySigned` add core-contracts' transient
   `_authenticatedModule` guard.
2. Before the avatar's call, every external call Core makes to other code
   is a staticcall: the ERC-1271 `isValidSignature` (core-contracts), the
   unwrapper (`view`), and the evaluator (`view`). Everything the evaluator
   calls (custom checkers, price adapters) runs inside that staticcall. The
   only write before the call is the digest's `consumed` mark.
3. During the call, a nested execution reverts with `Reentrancy`; a caller
   that is not the owner can only `invalidate` its own digests and
   `renounceRole` its own memberships.
4. After the call, `_settle` re-reads storage (see above), so the writes in
   step 3 are respected, not overwritten.

`test/core/reentrancy.spec.ts` (v3) checks step 3 for the four entry points;
`roletx-lean.spec.ts` checks attribution of relayed executions.

## Signing routes (evaluator-next)

`Hashes.lean` and `Library.lean`. They need `EIP712`, `SafeSigning` and
`DecoderFaithfulness`.

| Theorem                         | Statement                                                                                                                                                                                                                                                                                                                                                          |
| ------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `personal_ne_typed` (`Hashes`)  | A `personal_sign` hash is never an EIP-712 digest, unless keccak256 collides on the two digests' inputs. Unchanged.                                                                                                                                                                                                                                                |
| `typed_typeHash`                | If the encoder's digest has the EIP-712 form with type hash `th`, then `types[1]` (the message root) carries `th`, unless keccak256 collides on the two digests' inputs. The encoder hashes the message from node 1.                                                                                                                                               |
| `route_bytes_reads` (`Library`) | **Solidity's decoder reads what Roles' slot reads.** For a shape `(bytes)` (`BytesShape`, the message an opaque `Buffer`) that `Integrity` accepts: when the scan accepts the calldata (shorter than `2^64` bytes), Solidity's ABI decoder (`solDecodeBytes`, coder v2 for `f(bytes calldata)`) accepts it and returns exactly the bytes the message's slot reads. |
| `route_bytes`                   | So if that slot reads a pinned message, `signMessage` / `personalSign` sign a pinned message.                                                                                                                                                                                                                                                                      |
| `route_types`                   | **The fallback reads what Roles' `types` slot reads.** Under the `signTypedMessage` shape (`EIP712.SignShape`), when the scan accepts, the type nodes the hand-written fallback decodes (`_locateArgument(0x44, 0x60)`, then three words per element) are those in the bytes the `types` slot reads (`typesOfEnc`).                                                |
| `route_typed`                   | So with the `types` slot reading a pinned value `p`, a `RoleTx` digest (EIP-712 form with type hash `th`) is signed only if `p`'s type nodes carry `th` at `types[1]`, unless keccak256 collides.                                                                                                                                                                  |

The scan only accepts the standard encoding (`strict_reading`), so it is
enough that both decoders read the spec value on canonical
calldata (`EIP712.fallback_canonical`, `route_bytes_reads`). A pin is a
rule `Equal(Calldata operand on the argument's shape node, Literal)` under
`And` / `Or`; that a passing evaluation makes the slot read a pinned value
is `pinsArg_sound` ([below](#pins-and-consumption-evaluator-next)). The
theorems here take its conclusion as hypothesis
(`∃ p ∈ pins, readSlot cd (L k) = some p`); `Routes.lean` composes the two.

Tests: `test/formal/safe-signing-lean.spec.ts` compares `solDecodeBytes`
(driver query `sdb`) with `SignTypedMessageLib.signMessage` on canonical and
changed calldata (head word, length word, bytes, truncation): the library
reverts exactly when the model does, and otherwise stores the key of the
message the model decodes (120 calls, 98 signed, 0 differences); a planted
change in the model's length bound is caught. The fallback's decoding is
tested there too (`sk call`, see [SafeSigning](../SafeSigning/README.md)).

## Pins and consumption (evaluator-next)

`Pins.lean` and `Consume.lean` sit on the `Evaluate` model of
`evaluator-next` (see [Evaluate](../Evaluate/README.md)).

| Theorem                      | Statement                                                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| ---------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `pinsArg_sound` (`Pins`)     | **A pinned argument passes only as a pinned value.** `pins x r` (decidable, the lint): every way `r` passes reaches, through `Or` (every branch) and `And` (some child), an `Equal(Raw)` of `Calldata x` against a `Literal`. If `Engine.evaluate` passes such a rule and `x` is outside every Array, the bytes the scan recorded for `x` are a pinned literal, unless keccak256 collides on two of them (`CollisionIn`). No assumption on calldata, `Integrity` or the other operators. |
| `pinsArg_value`              | On calldata that encodes `v` (shapes `Integrity` accepts, `encl x = []`), those bytes are `x`'s component of `v`: its encoding, or the content of a `bytes` value.                                                                                                                                                                                                                                                                                                                       |
| `evaluate_steps` (`Consume`) | **Failed branches leave no trace.** For conditions `Integrity` accepts, a passing evaluation's records are the incoming ones after `Allowance.consumeAll` over the spends of the passing path (`And` / `Every` thread; `Or` / `Some` restart per branch / element).                                                                                                                                                                                                                      |
| `evaluate_consumptions`      | One record per allowance, none overdrawn, each the accrued balance at the first touch plus the sum of that allowance's charges (`Allowance.consumeAll_ok`).                                                                                                                                                                                                                                                                                                                              |

Both rest on the `Evaluate` model, which its differential test checks against
`EvaluatorNext`.

## Only flagged signing permissions reach a `RoleTx`

`Routes.lean` composes the pieces: a role's call into `SignTypedMessageLib`
passed `Engine.evaluate`; the key the library stored makes the Safe accept
the digest `D` of a `RoleTx` (EIP-712 form, type hash `th'`).

| Theorem                 | Statement                                                                                                                                                                                                               |
| ----------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `only_flagged_message`  | `signMessage(bytes)`: the lint finds no pin on the message node, or `D` is a pinned literal; else keccak256 collides on the message key's inputs or on the pinned literals.                                             |
| `only_flagged_typed`    | `signTypedMessage` (the shape `allowSignTypedMessage` builds): the lint finds no pin on the `types` node, or a pinned `types` value carries `th'` at `types[1]`; else keccak256 collides on inputs the statement names. |
| `only_flagged_personal` | `personalSign`: never, unless keccak256 collides.                                                                                                                                                                       |

So a permission lint that flags signing permissions without a pin (`pins`
false, or the pinned shape node inside an Array) flags every one that can
reach a `RoleTx` through the library. Routes outside the library (the
Safe's owners, delegatecall into other code, calls to the Safe itself) are
not covered.

## Not covered

- A real Safe as the avatar: ERC-1271 signers, owner changes during
  executions and nesting through a second Roles Modifier are tested with
  stand-ins only (`access-lean.spec.ts`).

Hypotheses that are deployment facts: unwrappers are
registered only for `MultiSend` (`executed_authorized` assumes it); the Safe
executes the call Core forwards unchanged (read in `Roles._exec`).
