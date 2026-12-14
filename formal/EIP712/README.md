# EIP-712 signing

Machine-checked proofs about how a Roles member gets the avatar to sign an
EIP-712 message: what Roles' evaluator (`evaluator-next`) reads from a
`signTypedMessage` call to `SignTypedMessageLib`, the arguments the
library's fallback decodes, and the digest `EIP712Encoder` computes. The
EIP-712 standard itself is the reference: `Spec.lean` transcribes it
directly (`encodeType`, `typeHash`, `encodeData`, `hashStruct`, the
`\x19\x01` digest), independent of the ABI and of Roles.

```
cd formal
lake build EIP712
```

Transcribed contracts (branch `contracts-v3-next`, commit `cad7518b`):
`periphery/signing/EIP712Encoder.sol` (`Encoder.lean`) and the fallback of
`periphery/signing/SignTypedMessageLib.sol` (`Lib.lean`), each listing its
deviations from the Solidity. The Roles side is not transcribed here: it
builds on [`DecoderFaithfulness`](../DecoderFaithfulness/README.md), which
proves what `evaluator-next`'s scanner reads (`strict_reading`,
`faithful_reading`, `scanElement_good`). The ABI spec (`Val`, `enc`) and the
bytes are `DecoderFaithfulness`'s, so both sides are about the same values.

## How the composition goes

`evaluator-next` scans the whole calldata against the permission's shape
before any rule runs, and rules read only the location slots the scan
recorded. So, for a shape `Integrity` accepts:

1. the scan accepted ⇒ the calldata is `sel ++ enc(domain, message, types)`
   for argument values the shape describes, in the standard ABI encoding
   (`strict_reading`);
2. ⇒ the library's fallback decodes exactly those arguments
   (`fallback_canonical`), and the encoder's walk reads exactly those values
   (`readV_desc`);
3. ⇒ every slot Roles' rules read is the encoding of a component of the
   value the encoder reads, at the same path (`faithful_reading`,
   `member_agree`), array elements included (`element_agree`); a `Slice`
   reads a window of it (`slice_window`).

## What is proven

`K` is keccak256, a parameter: no theorem assumes anything of it, except that
a struct's `typeHash` is not zero (the encoder tells structs from fixed-size
arrays by a non-zero `typeHash`). Calldata is shorter than `2^200` bytes.

| Theorem                                                | Statement                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| ------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `hashField_spec` (`Hash.lean`)                         | **On any bytes**, `_hashField` is the EIP-712 spec applied to what it reads: it reverts exactly when its walk (`readV`) fails, and otherwise returns `encV` (EIP-712 `enc`; `hashStruct` for a struct) of the value read.                                                                                                                                                                                                                                                                                                                                                                                                                  |
| `readV_enc` (`Decode.lean`)                            | On the ABI encoding of a typed EIP-712 value, the walk reads exactly that value. With `inlineSize_lay`: `_inlineSize` agrees with the ABI's static / dynamic and head sizes.                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
| `hashTypedMessage_spec` (`Digest.lean`)                | When `types` rebuilds (`_toTree`) into the type trees of `EIP712Domain` (node 0) and the primary type (node 1), and `domain` / `message` are the ABI encodings of typed values, the contract returns the EIP-712 digest of those values.                                                                                                                                                                                                                                                                                                                                                                                                   |
| `readV_desc` (`Shape.lean`)                            | **The encoder reads the value the shape describes.** If the evaluator's shape `s` follows the type tree `t` (`ShapeOf`: atoms are `Word`s, `bytes` / `string` opaque `Buffer`s, structs and `T[k]` `Tuple`s, `T[]` `Array`s), then on the ABI encoding of any value `u` the shape describes, the encoder's walk of `t` reads `toV u`.                                                                                                                                                                                                                                                                                                      |
| `fallback_canonical` (`Canonical.lean`)                | On `sel ++ enc(bytes d, bytes m, types)` in the standard encoding, the fallback's `_locateArgument` and `types[i]` reads decode exactly the contents `enc(d)`, `enc(m)` and the type nodes of `types` (`typesOf`).                                                                                                                                                                                                                                                                                                                                                                                                                         |
| `sign_agree` (`Agree.lean`)                            | **Roles and the library read one value.** For a shape `Integrity` accepts that follows the type trees (`SignShape`: the calldata root with leading bytes 4, `domain` and `message` normal `Buffer`s with no leading bytes over `Tuple`s that follow `td`, `tm`, `types` an `Array` of three-word `Tuple`s; what an evaluator-next `allowSignTypedMessage` produces), when the scan accepts the calldata: it is `signCall sel ds ms ts`; every slot reads exactly its component of that call (`ReadsB`); the fallback decodes exactly `enc(ds)`, `enc(ms)`, `typesOf ts`; and the encoder reads exactly `toV (tuple ds)`, `toV (tuple ms)`. |
| `sign_digest`                                          | With that: when the call's `types` build `td`, `tm` (they do when the rules pin `types`) and these are the type trees of `EIP712Domain` and the primary type (`Lay`), **the library signs the EIP-712 digest of exactly the `domain` and `message` values Roles' slots read**.                                                                                                                                                                                                                                                                                                                                                             |
| `member_agree`, `member_word`, `member_bytes`          | **Every member Roles reads is the member the encoder reads**, at the same path through structs and `T[k]`: its slots read the component `u'` of the value at that path, and the encoder's value there is `toV u'`. A `Word` slot reads the word the encoder hashes; an opaque `Buffer` slot reads exactly the bytes the encoder hashes.                                                                                                                                                                                                                                                                                                    |
| `element_agree`                                        | What `Some` / `Every` read at index `k` of an array member (from the `start` its slot holds, or a `Slice` narrowed it to): the element's slots read element `start + k`, which is element `start + k` of the value the encoder reads (`scanElement_good`).                                                                                                                                                                                                                                                                                                                                                                                 |
| `slice_window`                                         | A `Slice` of a `Word` or `Buffer` slot reading `bs` reads bytes `[start, end)` of `bs`: a window of the word or the bytes the encoder hashes.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              |
| `typesOf_enc`                                          | The type nodes the library hashes are those in the bytes Roles' `types` slot reads (`typesOfEnc`), for `EndToEnd.route_types`.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
| `signShapeB_sound`, `shapeOfB_sound` (`FitCheck.lean`) | Decidable checks for `SignShape` and `ShapeOf`, run by the driver's `fit` query (with `shapesOK`) on the shapes the tests pack.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
| `layOf_lay`                                            | `layOf` computes the type tree of a type; the driver's `lay` query compares it with `_toTree` of the tests' `toAbiTypes` output.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |

`SignShape` says nothing about rules. That the trees the call's `types`
build are the permission's `td`, `tm` holds when the rules pin `types` (an
`Equal` on its slot): that is the hypothesis of `sign_digest`; what a pin
gives is `EndToEnd.pinsArg_sound`, and `EndToEnd.only_flagged_typed` puts
the two together.
Without the pin, the library hashes whatever types the caller sends, with
the members Roles checked laid out by them: a permission lint should flag
an unpinned `types`.

A `Word` describes any 32 bytes: an address with nonzero upper bytes passes
the scan. The encoder then hashes that word (`encV` of what it read), and
Roles checked that same word. Argument (not a theorem): unless keccak256
collides, that is the digest of no well-typed message, so no verifier that
hashes typed values accepts the signature. `Atom.Canon` defines the
canonical words.

## Differential tests

`test/formal/eip712-lean.spec.ts` (with the Lean driver built:
`lake build eip712-model`; `EIP712_CASES`, `EIP712_MUTATIONS`,
`EIP712_SEED`). Random typed data: up to four structs, nested and referenced
through `T[]` and `T[k]` (including `T[k][]` and `T[][k]`), every atomic
type, `bytes`, `string`, random domains, `chainId` as number or bigint. The
SDK here does not encode typed data; the test builds the library's inputs
itself (`eip712-lean.ts`), and viem's
`hashTypedData` is the oracle.

1. Three independent digests agree: viem, the Lean spec (`es`), and the
   contract (`MockEIP712Encoder`) on the test's encodings; the test's
   `typeHash` is the Lean `typeHash`; `_toTree` of its type nodes is the
   type tree (`lay`). The Lean encoder (`eh`) returns what the contract
   returns, hash or revert, on those inputs, on mutated bytes and type nodes
   (including encodings 4 and 5, which the enum check rejects), and on
   directed inputs for the checks mutations rarely reach and for the enum check on a node the
   hash never visits.
2. evaluator-next permissions shaped like `allowSignTypedMessage`: the
   shape of the call, with captures on every member; rules pinning `types`
   (`Equal` on its slot), and a random subset of members pinned (`Equal`),
   windowed (`Slice` of a `Word` or `Buffer`, then `Equal`), and arrays
   scoped with `Some` or `Every` over their elements. `Evaluator.pack`
   (Integrity) accepts them; the driver's `fit` (`shapesOK`, `signShapeB`)
   accepts their shapes; `EvaluatorNext` (through `MockCore`) accepts the
   call under a random selector and rejects it when a type node or a pinned
   member changes. Shapes outside the theorem (leading bytes on `message`,
   `domain` and `message` swapped, `types` as an array of words, an atom
   member as a `Buffer`) fail `fit`.

Default run (seed 1, 300 messages): 2,400 mutated encoder inputs (1,480
hashed by the contract), 300 permissions (409 `Slice`s, 196 `Some` /
`Every`), 453 changed calls rejected, 1,095 shapes outside the theorem; 0
differences. Five seeds of 500 messages: 0 differences (one permission,
nested `T[3][3]` arrays, ran `pack` out of memory in one `eth_call` and was
skipped). What the scanner reads is tested against `MockAbiScanner` by
`DecoderFaithfulness`'s `scanner.spec.ts`.

Planted bugs: an encoder enum check accepting code 4 is caught by the
mutation and directed inputs. Model changes on the Roles side (dropping a
bound in `_locateArgument`, accepting a `Buffer` for an atom in `shapeOfB`)
break the proofs themselves (`fallback_canonical`, `shapeOfB_sound`), so
they cannot reach the tests.

`NonVacuity.lean` (built with the library) checks that the hypotheses of
`hashTypedMessage_spec` hold on a concrete message, and that those of
`sign_agree` / `sign_digest` hold together on a concrete shape (`shapesOK`,
`signShapeB` by kernel evaluation), a concrete call the scan accepts (via
`strict_reading`) and its `types`.

## Not covered

- What the rules decide is not part of these theorems: they say what each
  slot reads. That rules read only slots, and what each operator computes,
  is [`Evaluate`](../Evaluate/README.md); a pin's consequence is
  `EndToEnd.pinsArg_sound`.
- `signTypedMessage` called by its own selector: solc's ABI decoder computes
  the same arguments on canonical calldata (by reading the code; for one
  `bytes` argument, proven in `EndToEnd.route_bytes_reads`); the SafeSigning
  test checks both routes store the same key.
- The tests' `toAbiTypes` / `encodeStruct` are tested against viem and the
  Lean spec, not proven.
- `primaryType = "EIP712Domain"` (a digest without a message hash): the
  library always hashes a message struct (node 1); such requests cannot be
  signed through it.
- Empty structs and `T[0]`: the encoder reverts (fails closed).
- What the signature authorizes elsewhere (Permit, orders, `RoleTx` of
  another Roles instance): that is the permission's intent.

## Files

| File              | Contents                                                                    |
| ----------------- | --------------------------------------------------------------------------- |
| `Bytes.lean`      | `DecoderFaithfulness`'s bytes, plus big-endian and zero-filled-read helpers |
| `Abi.lean`        | `DecoderFaithfulness`'s ABI spec encoding, placement lemmas                 |
| `Spec.lean`       | EIP-712, transcribed: types, values, `encodeType`, `encodeData`, the digest |
| `Encoder.lean`    | Transcription of `EIP712Encoder.sol`                                        |
| `Lib.lean`        | Transcription of `SignTypedMessageLib`'s fallback                           |
| `Read.lean`       | The encoder's walk returning values (`readV`), type trees (`Lay`)           |
| `Hash.lean`       | `hashField_spec`                                                            |
| `Decode.lean`     | `readV_enc`, `inlineSize_lay`                                               |
| `Digest.lean`     | `hashTypedMessage_spec`, `layOf`                                            |
| `Shape.lean`      | `ShapeOf`, `toV`, `readV_desc`                                              |
| `Canonical.lean`  | The fallback on canonical calldata (`fallback_canonical`)                   |
| `Agree.lean`      | `SignShape`, `sign_agree`, `sign_digest`, members, elements, slices         |
| `FitCheck.lean`   | Decidable checks for `ShapeOf` and `SignShape`                              |
| `NonVacuity.lean` | Concrete instances of the hypotheses                                        |
| `Keccak.lean`     | Executable keccak256 for the driver (no theorem uses it)                    |
