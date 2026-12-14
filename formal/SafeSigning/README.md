# Signing through the Safe

`SignTypedMessageLib` (delegatecalled by the Safe) marks messages as signed
in the Safe's `signedMessages`; the Safe's `CompatibilityFallbackHandler`
answers EIP-1271 `isValidSignature` with an empty signature by looking the
mapping up. This library proves that each signing function makes exactly
the intended hash valid, and what `signMessage` implies.

```
cd formal
lake build SafeSigning
```

Transcribed from `periphery/signing/SignTypedMessageLib.sol` (branch
`contracts-v3-next`, commit `cad7518b`): `uintToString`, `safeMessagePreimage`
and the key each signing function stores (`Basic.lean`); `signTypedMessage`
through the fallback with `EIP712.fallbackDigest` (`Agree.lean`). The handler's empty-signature path is transcribed
from Safe 1.3.0 / 1.4.1.

## The reference

EIP-191 itself: the `personal_sign` hash of a message `m` is
`keccak256("\x19Ethereum Signed Message:\n" ++ decimal(len m) ++ m)`
(`personalHash`), with `decimal` the base-10 digits, most significant
first. `keccak256` is a parameter `K`.

## What is proven

| Theorem                                     | Statement                                                                                                                                                                                                                                                                                                                                   |
| ------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `uintToString_eq` (`Agree.lean`)            | The library's `uintToString` is the decimal representation, for every value.                                                                                                                                                                                                                                                                |
| `personalSign_valid`                        | After `personalSign(m)`, `isValidSignature(personalHash m, "")` finds the stored key.                                                                                                                                                                                                                                                       |
| `personalSign_exact`                        | If a hash (or, for the `bytes` form of `isValidSignature`, data) is valid because of that key, it is `personalHash m`, unless keccak256 collides on the inputs of the two keys (`CollisionIn`).                                                                                                                                             |
| `signTyped_valid`, `signTyped_exact`        | The same for `signTypedMessage` and its digest.                                                                                                                                                                                                                                                                                             |
| `signTyped_digest`                          | `signTypedMessage` through the fallback (`signTypedLibKey`: `EIP712.fallbackDigest`, then the key) stores the key of the **EIP-712 digest** of the typed message, when the `domain` and `message` arguments the fallback decodes are ABI encodings of typed values and its `types` build their type trees (`EIP712.hashTypedMessage_spec`). |
| `signMessage_raw`                           | `signMessage(m)` with a 32-byte `m` makes `isValidSignature(m, "")` valid: the Safe signs the raw hash `m`.                                                                                                                                                                                                                                 |
| `signMessage_personal`, `signMessage_typed` | `signMessage` of the EIP-191 hash of a text stores the key of `personalSign` of that text; of an EIP-712 digest, the key of `signTypedMessage` of that message.                                                                                                                                                                             |

So a permission that lets the role call `signMessage` with a 32-byte
message it does not pin lets the role sign any personal message and any
EIP-712 message (permits, orders, …), whatever the `personalSign` /
`signTypedMessage` permissions say.

`signMessage_typed` is `rfl` and `signTyped_valid` nearly so: their content
is the transcription `signTypedKey`. `signTyped_digest` ties the key the library
stores to the EIP-712 digest, and the test compares it with the contract's.

The model uses one domain separator `ds` for the library and the handler.
In the contracts the library reads `ISafe(address(this)).domainSeparator()`
and the handler `Safe(msg.sender).domainSeparator()`; they are equal for the
same Safe (the library runs in the Safe by delegatecall, and the Safe calls
its handler).

The handler's constant `SAFE_MSG_TYPEHASH` is a hypothesis of the theorems
(`hTH`: it is `keccak256("SafeMessage(bytes message)")`); the test checks it
with the executable keccak256.

## Tests

`test/formal/safe-signing-lean.spec.ts` (with the Lean driver built;
`SAFE_SIGNING_CASES`, `U2S_CASES`), against `SignTypedMessageLib`
delegatecalled by `MockSafeSigning`: a stand-in Safe with the Safe storage
layout (`SafeStorage`), a random domain separator, and the empty-signature
path of the 1.3.0 / 1.4.1 handler transcribed in Solidity.

- `uintToString` on chain (`MockUintToString`), the Lean transcription and
  JavaScript's decimal agree on 500 values (powers of ten and their
  neighbours, `2^256 - 1`, random).
- For random messages: the keys `personalSign` and `signMessage` store (the
  `SignMsg` event) are the Lean keys; the Lean EIP-191 hash is viem's
  `hashMessage`; the handler accepts it after `personalSign` and rejects a
  random hash; `signMessage(h)` makes `h` valid; `signMessage` of an
  EIP-191 hash stores `personalSign`'s key; the handler's message hash is
  the Lean `safeMessageHash`; the library called directly reverts.
- For random typed messages: `signTypedMessage` under a random selector (the
  fallback) and under its own selector stores the key the Lean model
  computes from the calldata (`sk call`), which is the key of viem's
  EIP-712 digest, and the handler then accepts the digest. On calldata with
  a changed head word, length word or byte, or cut short, the fallback
  reverts exactly when the Lean model does, and otherwise stores the Lean
  key.
- `signMessage(bytes)` calldata, canonical and changed: Solidity's decoder
  model (`EndToEnd.solDecodeBytes`, query `sdb`) reverts exactly when the
  library does, and otherwise the library stores the key of the message the
  model decodes.

Default run: 60 messages, 120 `signMessage` calls (98 signed), 60 typed
messages, 180 changed calls (48 signed): 0 differences. Planted changes in
the decoder model's length bound and in the encoder's enum check were
caught.

## Not covered

- A real Safe. Its storage layout (`SafeStorage`) and the
  handler (transcribed in `MockSafeSigning`) are checked by inspection.
- `isValidSignature` with a non-empty signature (owners' signatures).
- What the Roles permission on `personalSign` / `signMessage` admits: with
  a pinned message, `EndToEnd.route_bytes`; which permissions can reach a
  `RoleTx`, `EndToEnd.only_flagged_message` / `_personal` / `_typed`.
