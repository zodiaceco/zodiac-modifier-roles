# Formal verification of Roles v3

Machine-checked proofs (Lean 4) of the Zodiac Roles Modifier v3: the
evaluator (`contracts/evaluator-next/`), the Core, the SDK's `checkAndPack`,
`MultiSend` batches and the signing library. Each property is one Lean library in this Lake package,
with its own README. This page says what is proven, what is only tested and
what is not covered; the Lean statements are the authoritative versions.

```
cd formal
lake build                      # every proof, and the test drivers (Lean 4.35 via elan, no Mathlib)
cd .. && bun test test/formal   # differential tests: the Lean models against the contracts
```

A successful build means every theorem below is proven. There is no `sorry`,
`admit` or custom `axiom`; the theorems depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). The differential tests skip
unless the drivers are built. The contracts are transcribed from
`contracts-v3-next` at `cad7518b`; each transcription names its source file and
lists where it deviates from the Solidity.

## How the pieces fit

A call through Roles goes: the evaluator scans the whole calldata against
the permission's shape, then runs the permission's rules on the locations
the scan recorded; Core checks the role, scope and options around it, runs
the call (each transaction of a `MultiSend` batch checked on its own), and
settles the allowances. The proofs follow that path:

1. **Packing on the client** (`CheckAndPack`, `ConditionPacking`): what the
   evaluator reads from storage is exactly the condition the SDK's
   `checkAndPack` checked and packed, so every theorem below applies to it.
2. **Reading calldata** (`DecoderFaithfulness`): the scan accepts exactly
   the standard ABI encoding, and every location a rule reads then holds
   the bytes the ABI spec assigns to its component.
3. **Evaluating rules** (`Evaluate`): on such calldata, the rules compute the
   same thing as on the decoded value itself, and each operator does what its
   spec says.
4. **Core** (`EndToEnd`, `MultiSend`, `Allowance`): every transaction the
   avatar executes passed its own permission, and allowances never pay out
   more than their balance and refills.
5. **Signing** (`EIP712`, `SafeSigning`, `EndToEnd`): what the Safe signs
   through `SignTypedMessageLib` is what Roles checked, and only flagged
   signing permissions can authorize a `RoleTx`.

## Status

The top-level statement is `EndToEnd.roles_authorizes_only_permitted`: when
Roles lets a call through, every transaction the avatar executes is
permitted by its role's scope and options, and either its scope has no
condition, or its calldata is the standard ABI encoding of a value on which
the permission's rules pass. The rows below are its parts and their
neighbours.

| Property                                                                                                                                                                                                                                                                                                          | Library                                                                          | Status                                                     |
| ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------- | ---------------------------------------------------------- |
| **Strict reading**: for every shape `Integrity` accepts, the scan accepts calldata if and only if it is the standard ABI encoding of a value the shape describes                                                                                                                                                  | [`DecoderFaithfulness`](DecoderFaithfulness/README.md)                           | Proven                                                     |
| **Faithful reading**: on such calldata, every location a rule reads holds exactly the bytes the ABI spec assigns to its component, array elements included; a variant branch that does not fit is cleared                                                                                                         | [`DecoderFaithfulness`](DecoderFaithfulness/README.md)                           | Proven                                                     |
| **Shapes**: what `Integrity` accepts is what the reading theorems assume, and `Packer` lays it out as that tree                                                                                                                                                                                                   | [`DecoderFaithfulness`](DecoderFaithfulness/README.md)                           | Proven                                                     |
| **Packing**: any buffer `Evaluator.pack` returns reads back, through `Unpacker` and the `packed/*` readers, as exactly the condition `Integrity` accepted (header, shapes, rules, operands, literals, capture flags)                                                                                              | [`ConditionPacking`](ConditionPacking/README.md)                                 | Proven                                                     |
| **Client packing**: the SDK's `checkAndPack` accepts the same conditions as `Evaluator.pack` and returns the same bytes; `unpack` inverts it; `isValidPacked` accepts exactly the bytes it can return                                                                                                             | [`CheckAndPack`](CheckAndPack/README.md)                                         | Proven for the specification, TypeScript tested against it |
| **Rule evaluation**: for every condition `Integrity` accepts, evaluation on calldata encoding `v` equals the rules evaluated on `v` (each operand reads its component at the current element and `Slice` window); the semantics of every operator; it reverts only on `WithinRatio` / `WithinAllowance` overflows | [`Evaluate`](Evaluate/README.md)                                                 | Proven                                                     |
| **Typing**: `Integrity` accepts exactly what `specs/integrity.md` describes; an accepted condition ends in `Malformed` only through the data-dependent cases §6 lists; a decidable static check rules them all out                                                                                                | [`Typing`](Typing/README.md)                                                     | Proven                                                     |
| **Permission semantics**: a condition means a predicate on the decoded call, and evaluation passes exactly when it holds (allowance-free; with allowances, passing implies it); `narrows` decides soundly that one permission allows nothing another doesn't                                                      | [`Semantics`](Semantics/README.md)                                               | Proven                                                     |
| **Consumption threading**: a passing evaluation's records are the charges of the passing path, one per allowance, none overdrawn                                                                                                                                                                                  | [`EndToEnd`](EndToEnd/README.md#pins-and-consumption-evaluator-next)             | Proven                                                     |
| **Allowances**: a charge is the spend's value rounded up once; over any executions, an allowance pays out at most its balance plus refills, whatever the evaluator returns; `updateAllowance` is not retroactive                                                                                                  | [`Allowance`](Allowance/README.md)                                               | Proven                                                     |
| **Core**: every transaction the avatar executes, batches included, resolved a scope for its own target and selector, had options allowing its value and operation, and passed the evaluator, for every evaluator; settlement deducts the total per allowance                                                      | [`EndToEnd`](EndToEnd/README.md)                                                 | Proven                                                     |
| **MultiSend**: the transactions Core checks in a batch are exactly the transactions MultiSend executes                                                                                                                                                                                                            | [`MultiSend`](MultiSend/README.md)                                               | Proven                                                     |
| **Signed `RoleTx`**: the digest binds every field, the chain and the Roles Modifier; a relay runs exactly the signed call for the signing module, before its deadline, at most once                                                                                                                               | [`EndToEnd`](EndToEnd/README.md#signed-roletx)                                   | Proven                                                     |
| **Access control**: only the owner changes configuration, code, grants or refills; anyone else only settles, spends uses, renounces its own memberships and marks its own digests; nobody clears a consumed digest                                                                                                | [`Access`](Access/README.md)                                                     | Proven                                                     |
| **Attribution and reentrancy**: executions never interleave; an execution runs only for a sending or signing enabled module with a valid membership, and is charged to it after the call; a relayed `RoleTx` runs at most once                                                                                    | [`Access`](Access/README.md)                                                     | Proven                                                     |
| **Signatures and condition storage**: only the module's own key or its own ERC-1271 approval authorizes a relay; a scope's pointer reads the buffer the owner stored                                                                                                                                              | [`Access`](Access/README.md)                                                     | Proven                                                     |
| **EIP-712 signing**: when the scan accepts a `signTypedMessage` call, Roles and the library read one value, and the library signs the EIP-712 digest of exactly the values Roles read                                                                                                                             | [`EIP712`](EIP712/README.md)                                                     | Proven                                                     |
| **Signing through the Safe**: each signing function makes exactly its hash valid in the Safe's `isValidSignature`; `signMessage` signs raw hashes                                                                                                                                                                 | [`SafeSigning`](SafeSigning/README.md)                                           | Proven                                                     |
| **Pins**: a pinned argument passes only as a pinned value (the permission lint `pins`)                                                                                                                                                                                                                            | [`EndToEnd`](EndToEnd/README.md#pins-and-consumption-evaluator-next)             | Proven                                                     |
| **Only flagged signing permissions reach a `RoleTx`**: only if the lint finds no pin, or the pin is `RoleTx`-shaped; `personalSign` never                                                                                                                                                                         | [`EndToEnd`](EndToEnd/README.md#only-flagged-signing-permissions-reach-a-roletx) | Proven                                                     |

## Reading calldata

[`DecoderFaithfulness`](DecoderFaithfulness/README.md). For every flat shape
array $`s`$ that `Integrity` accepts, with tree $`t = \mathsf{build}(s)`$,
and calldata shorter than $`2^{200}`$ bytes:

```math
\mathsf{scan}(\mathsf{cd}, t) \text{ accepts}
\iff
\exists v.\; t \text{ describes } v \;\wedge\; \mathsf{cd} = \mathsf{content}(v)
```

For a function call this is $`\mathsf{cd} = \mathit{selector} \mathbin{+\!\!+} \mathsf{enc}(\vec a)`$
exactly (`scan_call_iff`): no trailing bytes, every offset where the spec
puts it, no gaps between tails, zero padding, nested calldata exact. On such
calldata every location slot reads $`\mathsf{enc}`$ of its component, or the
content of a `bytes` value (`faithful_reading`); element $`k`$ of an array,
as `Some` and `Every` see it, is the spec's element $`k`$
(`scanElement_good`). $`\mathsf{enc}`$ is the Solidity ABI spec, transcribed
in `Spec.lean` without reference to Roles. The contract records only the
shapes the rules read; `scanCap_accepts` and `scanCap_slot` prove that this
changes neither what is accepted nor any location a rule reads.

[`ConditionPacking`](ConditionPacking/README.md): if `Evaluator.pack`
returns bytes, reading them the way `Unpacker` and the `packed/*` libraries
do gives back the shape tree and rule tree `Integrity` accepted, and
`Integrity` accepts what is read back (`pack_certain`). That is the
hypothesis of the evaluation theorems, so they hold for what Core stores.

[`CheckAndPack`](CheckAndPack/README.md): permissions are packed on the
client. `checkAndPack` is `Evaluator.pack` (`checkAndPack_eq`), and stored
bytes are valid exactly when `checkAndPack` can return them
(`isValidPacked_iff`), in which case `unpack` shows the condition the
evaluator enforces (`checkAndPack_unpack`).

## Evaluating rules

[`Evaluate`](Evaluate/README.md) transcribes `Engine`, `OperandValue`, the
operators and the rule part of `Integrity`. `evaluate_faithful`: for every
condition `Integrity` accepts and calldata encoding a value $`v`$,
`Engine.evaluate` gives exactly what the same rule walk gives reading $`v`$
directly: same status, same records, panics in the same places. So an
operand never reads a stale element from another iteration, an element of an
Array nobody iterates, or an unset slot (other than a cleared variant
branch, which is `Malformed`). On top of it: what each comparison, `Bitmask`,
`Slice`, `Length`, `Some` / `Every` (zipped and sliced) computes; and
`evaluate_panic`, which says evaluation reverts only on a `WithinRatio` or
`WithinAllowance` overflow. `Call` targets and price adapters are oracles.

## Types and meaning

[`Typing`](Typing/README.md) transcribes `specs/integrity.md` on its own and
proves `Integrity` accepts exactly that (`integrity_spec`). On calldata that
encodes a value, a condition it accepts ends in `Malformed` only through a
data-dependent case (`evaluate_malformed_cause`); a decidable static check on
the condition alone rules those out (`static_never_malformed`). They are
listed in §6 of the spec.

[`Semantics`](Semantics/README.md) gives a condition a meaning:
`compile` turns a rule tree into a predicate on the decoded call, and for
allowance-free conditions `Integrity` accepts, evaluation passes (when it
does not panic) exactly when the predicate holds (`evaluate_iff`); with
allowances, passing implies it. `narrows` is a decidable, sound check that
one permission allows nothing another doesn't (`narrows_sound`,
`narrows_evaluate`); the pin lint is an instance (`pins_narrows`).

## Core and allowances

[`EndToEnd`](EndToEnd/README.md). In v3 the evaluator is a separate contract
that Core calls and trusts, so the Core theorems hold for every evaluator.
`executed_authorized`: every transaction the avatar executes (the call
itself, or each transaction MultiSend runs) resolved a scope entry for its
own target and selector, had options allowing its value and operation, and
passed the evaluator on its own calldata, with the consumptions threaded
through the batch. `settle_spec`: settlement succeeds exactly when, per
allowance, the amounts consumed total at most the balance accrued from
storage after the call, and then deducts them. `digest_binds`, `relay_ok`,
`run_once`: a signature authorizes one transaction, under one role, for one
module, on one chain and Roles Modifier, before its deadline, at most once.

[`Access`](Access/README.md) transcribes Core as a state machine (every
entry point, and calls into Roles made during an execution) against the
spec `specs/core.md`. Over any run: only the owner changes configuration,
code, grants or refills (`owner_needed`, `nonOwner_runs`); executions never
interleave (`runTop_noNest`); each runs only for an enabled module that sent
it or signed it, with a valid membership, charged after the call
(`exec_attributed`); a relayed `RoleTx` runs at most once (`relayed_once`,
which subsumes `run_once`); only the module's own key or ERC-1271 approval
authorizes a relay (`relayed_signed`); a scope's pointer reads the buffer the
owner stored (`allow_reads`).

[`MultiSend`](MultiSend/README.md) defines the batch format from Safe's
documentation and proves against it both `MultiSendUnwrapper.unwrap` and the
assembly loop of `MultiSend.multiSend` (1.3.0, 1.4.1 and 1.5.0): Core checks exactly what MultiSend
executes, in order (`checks_exec`).

[`Allowance`](Allowance/README.md): a charge is the spend's value rounded up
once, for any decimals and price (`charge_ok`); over any executions up to
time `T`, an allowance pays out at most its balance plus `refill` per full
period (`spending_limit`, `executions_limit`), whatever consumption lists the
evaluator returns (`settle_limit`); `updateAllowance` applies the old refill
before it and the new one after (`update_limit`). Overflows in `Units.align`
panic rather than fail with a status; `charge_panic` bounds when a spend
that fits can panic.

## Signing

[`EIP712`](EIP712/README.md) transcribes the EIP-712 standard itself, the
contract's `EIP712Encoder` and `SignTypedMessageLib`'s fallback.
`hashField_spec` / `hashTypedMessage_spec`: the encoder computes the EIP-712
hash of what it reads. `sign_agree` / `sign_digest`: for a
`signTypedMessage` permission whose shape follows the type trees, when the
scan accepts, Roles' slots and the library read one value, and with `types`
pinned the library signs the EIP-712 digest of exactly the values Roles
read; every member, array element and `Slice` window a rule reads is the
member the encoder hashes (`member_agree`, `element_agree`,
`slice_window`).

[`SafeSigning`](SafeSigning/README.md): the library's `uintToString` is the
decimal; `personalSign` and `signTypedMessage` make exactly their hash valid
in the Safe's `isValidSignature`; `signMessage` of 32 bytes signs that raw
hash, so it subsumes every other signing permission.

[`EndToEnd`](EndToEnd/README.md#only-flagged-signing-permissions-reach-a-roletx)
puts them together with the pin lint: `pinsArg_sound` (a passing rule that
pins a shape node makes its slot read a pinned literal), `route_bytes` /
`route_typed` (what the library signs is what that slot reads), and
`only_flagged_message` / `_typed` / `_personal`: a signing permission lets
the Safe accept a `RoleTx` digest only if the lint finds no pin, or the
pinned message is that digest, or the pinned `types` carry the `RoleTx`
type hash.

## Assumptions

- **keccak256** is a parameter `K` of the theorems. Where a statement
  depends on it, the alternative is a collision on inputs the theorem names,
  computed from its own values (`CollisionIn K xs`): the property holds, or
  these specific byte strings collide, which no one knows how to find. An
  alternative "keccak256 has some collision" would be vacuous.
- **Sizes**: calldata shorter than $`2^{200}`$ bytes (or $`2^{64}`$ where
  Solidity's decoder is modelled); counts and widths that `Integrity` and
  ABI decoding enforce.
- **External code** is an oracle: `Call` targets, price adapters, the
  Safe's fallback handler (transcribed from 1.3.0 / 1.4.1, checked by
  inspection).
- **Signatures**: `ecrecover` is sound (a non-zero result is an address
  whose key signed the hash); ERC-1271 contracts answer for themselves.
- **Deployment facts**: unwrappers are registered only for `MultiSend` /
  `MultiSendCallOnly`; the Safe delegatecalls MultiSend with the calldata
  Core unwrapped (Core forwards it unchanged).
- **Stored conditions are `checkAndPack` (or `Evaluator.pack`) output.** Core
  stores the bytes unchecked; other bytes are out of scope, and
  `isValidPacked` tells them apart.

## Not covered

- **The SDK's TypeScript** is tested against its Lean specification and the
  contract, not proven.
- **Compiled bytecode.** The contract proofs are about the Solidity source
  (transcribed into Lean); the differential tests compare the models with
  the compiled contracts on random inputs.
- **A real Safe** as avatar or owner: the tests use stand-ins
  (`MockSafeSigning`, puppet owners); tests that need Safe 1.4.1 were not
  ported. Events are not modelled.
- **Gas**: out-of-gas reverts, and a bound on evaluation cost.
- **Overflow panics** in `WithinRatio` / `Units` are characterized, not
  avoided: they fail closed, and also abort later `Or` branches.
- **CI** does not build the proofs or the drivers yet, so the differential
  tests skip there.

## Findings in the contracts

None lets a role member do more than its permission allows.

- **Signatures**: high-s signatures are accepted (no replay: `consumed` is
  keyed by signer and digest); a 65-byte ERC-1271 signature can be read as
  ECDSA first and refused (liveness only).
- **Overflow panics** abort later `Or` branches (fail closed, deliberate).

## Layout

| Path                           | Contents                                                                                                                                                                                                   |
| ------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `DecoderFaithfulness/`         | ABI spec, `AbiScanner` / `Integrity._shapes` / `Packer` layout transcriptions, reading theorems                                                                                                            |
| `CheckAndPack/`                | Specification of the SDK's `checkAndPack`, `unpack`, `isValidPacked`, and their theorems                                                                                                                   |
| `ConditionPacking/`            | `Evaluator.pack`, `Packer.pack` and the packed readers, read-back theorems                                                                                                                                 |
| `Evaluate/`                    | `Engine`, operands, operators, rule `Integrity`; the value-level spec and `evaluate_faithful`                                                                                                              |
| `Allowance/`                   | Accrual, charges, consumption, settlement, spending limits                                                                                                                                                 |
| `MultiSend/`                   | Batch format, unwrapper, MultiSend's loop, Core's dispatch                                                                                                                                                 |
| `EndToEnd/`                    | Core authorization and settlement, signed `RoleTx`, pins, consumption, signing routes                                                                                                                      |
| `EIP712/`, `SafeSigning/`      | EIP-712 spec, encoder, library fallback; Safe signing keys                                                                                                                                                 |
| `Diff*.lean`                   | Test drivers (`roles-model`, `evaluate-model`, `eip712-model`, `multisend-model`, `allowance-model`, `typing-model`, `semantics-model`, `access-model`, `sdk-model`): run the models on queries from stdin |
| `../test/formal/`              | The differential tests (`*.spec.ts`) and their generators                                                                                                                                                  |
| `../contracts/__test__/mocks/` | Test contracts the differential tests deploy (`MockAbiScanner`, `MockEvalEcho`, `MockScriptedEvaluator`, `MockSafeSigning`, `MockEIP712Encoder`, `MockUintToString`, …)                                    |
