# MultiSend: Roles checks exactly what MultiSend executes

A Roles member can send a batch: a delegatecall from the Safe to `MultiSend`
with `multiSend(bytes transactions)`. Roles does not check the batch as one
call; `MultiSendUnwrapper` splits it and Core checks each transaction with
its own permission. That is only safe if the transactions Core checks are
the transactions MultiSend then executes.

```
cd formal
lake build MultiSend
```

Transcribed from `contracts-v3-next` at `cad7518b`: `MultiSendUnwrapper.sol`,
and Core's dispatch to it (`Core.lean`), so the statement holds for what Core
checks, not only for what the unwrapper returns.

## The reference

`parse` (`Basic.lean`) is the batch format as Safe's `MultiSend` documents
it: transactions concatenated, each `abi.encodePacked(uint8 operation,
address to, uint256 value, uint256 dataLength, bytes data)`, operation `0`
(call) or `1` (delegatecall). Both contracts are compared with it, not with
each other.

## What is proven

| Theorem                      | Statement                                                                                                                                                                                                                                                                                                                                                                                                                          |
| ---------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `exec_parse` (`Agree.lean`)  | On a batch in the format without a zero destination, `multiSend`'s assembly loop executes exactly its transactions, in order, whatever memory follows the batch.                                                                                                                                                                                                                                                                   |
| `unwrap_parse`               | When `MultiSendUnwrapper.unwrap` succeeds, the outer call is a delegatecall without value, the calldata is `multiSend(bytes)` with the standard head (offset `0x20`, length `L`, `4 + ceil32(64 + L)` bytes), the batch is not empty, the entries it returns, with the calldata slices `data[dataLocation : dataLocation + dataSize]`, are `parse` of the batch, every slice lies inside the calldata, and no destination is zero. |
| `unwrap_exec`                | Together: MultiSend, handed `data[68 : 68 + L]` by the Solidity ABI decoder, executes exactly the transactions the unwrapper returns, with the same operation, target, value and calldata.                                                                                                                                                                                                                                         |
| `checks_short` (`Core.lean`) | Calldata shorter than four bytes is checked as one call, whatever unwrappers are registered.                                                                                                                                                                                                                                                                                                                                       |
| `checks_batch_adapter`       | Core checks a batch only through the unwrapper registered for the call's own target and selector, on calldata with a full selector, and never an empty one.                                                                                                                                                                                                                                                                        |
| `checks_exec`                | **Core checks exactly what MultiSend executes.** When `_authorize` reaches the checks of a batch through `MultiSendUnwrapper`, the transactions it hands `_transaction`, each with its calldata slice, are exactly the transactions MultiSend executes, in order.                                                                                                                                                                  |
| `checks_total`               | Core's own checks never reject what the unwrapper accepts: the empty-result check and the calldata slices never revert on an accepted batch.                                                                                                                                                                                                                                                                                       |

No assumption on the calldata beyond `data.length < 2^256`. The proofs use
only Lean's standard axioms (`#print axioms`: `propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`. `EndToEnd.executed_authorized` builds on
`checks_exec`: every transaction the avatar executes passed its own
permission.

## The transcriptions

- `unwrap` (`Basic.lean`): `MultiSendUnwrapper.sol`, slice reads included (a
  read past the end of `data` reverts, a short read is zero-padded). The
  unwrapper reads an entry's length word before checking that the entry
  fits; the proof covers that order. Every addition is checked in Solidity;
  the model compares unbounded sums, which fail exactly where the checked
  ones overflow or exceed the bound.
- `execLoop`: the assembly loop of `MultiSend.multiSend`
  (`contracts/__test__/fixtures/MultiSend.sol`, the same loop as Safe's
  `MultiSend` 1.3.0 / 1.4.1). Its parameter `self` is where a zero
  destination goes: the zero address there, the Safe itself in 1.5.0. The
  unwrapper rejects such entries, so the theorems hold for all versions.
  Memory past the batch is arbitrary. The loop
  condition is `i < length` with `i` starting at `0x20`, so MultiSend skips an
  entry that starts in the last 32 bytes of a batch; no entry of a batch in
  the format starts there (every entry has at least 85 bytes).
- `checks` (`Core.lean`): the dispatch at the top of
  `Authorization._authorize`. The unwrapper registry is a function of target
  and selector; an unwrapper is a function of `(to, value, data,
operation)` that may revert. Both a revert and an empty result revert
  `_authorize`.
- A call that fails reverts the whole batch; the model leaves that out (it
  only removes executions).
- `MultiSendCallOnly` reverts on delegatecall entries: it executes the same
  transactions or nothing.

The byte helpers (`Bytes.lean`) are a copy of `DecoderFaithfulness/Bytes.lean`,
in this library's namespace.

## Differential test

`test/formal/multisend-lean.spec.ts` (with the Lean driver built: `lake build
multisend-model`; skipped otherwise; `MULTISEND_CASES`, `MULTISEND_SEED`):
random batches, valid and mutated (operation `2`+, half the time exactly `2`;
trailing bytes; wrong data lengths; a zero destination; header edits; empty batches; calldata
shorter than a selector; random byte flips).

1. `MultiSendUnwrapper.unwrap` on chain returns what the Lean `unwrap`
   returns, entries or revert.
2. MultiSend, delegatecalled like the Safe does it (`MockDelegator`), calls
   what the Lean `execLoop` executes (calls recorded by `MockRecorder`).
   Skipped: calldata that is not a `multiSend` call, batches whose loop reads
   memory past the batch, and calls sending more ether than the caller has.
3. When the unwrapper accepts, the Lean MultiSend executes exactly the
   unwrapped entries with their slices, and Lean's `checks` returns them.
4. Through a Roles Modifier (`TestAvatar`, the unwrapper registered, the
   recorders allowed): `MockScriptedEvaluator` records every transaction
   Core checks, which settlement emits as `ConsumeAllowance` events. The
   events are the transactions of Lean's `checks`, in order, and the calls
   the avatar's MultiSend makes are the same transactions, on chain. Batches
   with a transaction the role refuses (a target it does not allow, calldata
   of one to three bytes) and calldata Lean does not unwrap must revert.

4 seeds of 1,600 batches: 0 differences. In all, 1,632 batches accepted by
the unwrapper, 3,934 MultiSend executions compared, 1,367 batches through
Roles.

A planted bug (the model accepting operation `2` in `validateLoop` and
`unwrapLoop`, its proofs stubbed) is caught by parts 1, 3 and 4. The proofs
reject it too.

`NonVacuity.lean` (built with the library): a two-entry batch the unwrapper
accepts and Core checks, so the hypotheses of `unwrap_exec` and
`checks_exec` hold on a non-trivial input.

## Not covered

- MultiSend 1.5.0 is modelled from its source; the differential test runs the
  1.3.0 / 1.4.1 loop.

- That the unwrapper is registered only for the real `MultiSend` /
  `MultiSendCallOnly` addresses (`setTransactionUnwrapper` is owner
  configuration). Core checks what the unwrapper returns, never the outer
  call.
- The Solidity ABI decoder handing `multiSend` the bytes at the offset in
  the head: standard, and exercised by the differential test.
- That the Safe delegatecalls MultiSend with the same `data` Roles
  unwrapped. `checks_exec` assumes it; the forwarding (Core passes `to,
value, data, operation` on to the avatar unchanged, `Roles._exec`) is
  checked by reading the code, and part 4 of the test runs it.
