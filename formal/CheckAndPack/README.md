# checkAndPack: the SDK's packing

Permissions are checked and packed on the client by `checkAndPack`
(`src/checkAndPack.ts`, `@zodiaceco/roles-core`), and Core stores the bytes
unchecked. Whoever reads stored permissions uses `unpack` and
`isValidPacked` (`src/unpack.ts`) to show them, or to report bytes that are
no `checkAndPack` result.

```
cd formal
lake build CheckAndPack        # proofs
lake build sdk-model           # differential-testing driver (DiffSdk.lean)
cd .. && bun test test/formal/sdk.spec.ts
```

`Basic.lean` specifies the three functions on the raw numbers of the structs
in `PackTypes.sol`. The theorems are about that specification; the
differential test ties the TypeScript to it.

## What is proven

| Theorem                     | Statement                                                                                                                                                                                                                                 |
| --------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `checkAndPack_eq`           | **`checkAndPack` is `Evaluator.pack`.** On every input ABI encoding can carry (`InRange`), both accept the same conditions and return the same bytes.                                                                                     |
| `checkAndPack_out_of_range` | All other input is rejected: the client has no ABI decoder to do it.                                                                                                                                                                      |
| `checkAndPack_certain`      | **The evaluator reads the returned bytes as the condition that was checked**: the same shape tree, rule tree and capture flags, with `Integrity` holding. These are the hypotheses of every evaluation theorem (`EndToEnd.Stored.ofSdk`). |
| `unpack_checkAndPack`       | `unpack` gives back the condition `checkAndPack` packed, without the fields the format does not have (root parents, the index of a `Literal` or context operand, the bytes of a non-`Literal`).                                           |
| `checkAndPack_unpack`       | What `unpack` returns packs to the bytes it was given. So a condition shown from stored bytes is the one the evaluator enforces.                                                                                                          |
| `isValidPacked_iff`         | **`isValidPacked` accepts exactly the bytes `checkAndPack` can return**, and `pack_isValidPacked`: those of `Evaluator.pack` too.                                                                                                         |
| `checkAndPack_inj`          | Two conditions with the same bytes are the same condition, up to the fields the format does not have.                                                                                                                                     |

`Root.lean` proves that nothing depends on the parent of entry `0`, which
`Integrity` does not check and `Packer` does not store.

## Tests

`test/formal/sdk.spec.ts` compares the TypeScript, the Lean specification and
the contract:

1. `checkAndPack` against `Evaluator.pack` and Lean, on random conditions and
   on changed ones (a field, an operand, an entry added or dropped, numbers
   out of range): the same bytes, or a rejection for the same reason
   (`IllFormedShape`, `IllFormedRule`, ABI encoding).
2. `unpack` against Lean, on the packed bytes and on corruptions of them
   (bytes and bits changed, dropped, added, truncation): the same condition
   or a rejection.
3. `checkAndPack` against `Evaluator.pack` at the size limits: literal
   length and offset, operands per rule, number of Arrays.

With `SDK_SEEDS=8 SDK_CASES=1200`: 28,800 conditions (13,978 accepted) and
55,912 corrupted buffers (9,742 of them still valid), 0 differences. 26 planted bugs, at
least one per check of `Integrity` and per derived field of `Packer`, were
all caught by the default run.

`test/sdk.spec.ts` covers what only exists in TypeScript: fractions,
negative numbers, malformed hex.

## Not covered

- The TypeScript itself is tested, not proven.
- More than 65,535 shapes, rules or operands: checked in the specification
  and the TypeScript, but too large to run through the contract.
- Empty bytes mean no condition. `isValidPacked` rejects them; callers
  handle them first.
