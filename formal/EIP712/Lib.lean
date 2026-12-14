import EIP712.Encoder

/-!
# `SignTypedMessageLib.sol` fallback — transcription

Transcribed from `contracts/periphery/signing/SignTypedMessageLib.sol`
(branch `contracts-v3-next`, commit `cad7518b`): `fallback()`,
`_locateArgument`, and the `TypeNodeFlat[] calldata` it hands to
`signTypedMessage`. `D` is `msg.data`. `none` is a revert.

* `fallback` decodes `(bytes domain, bytes message, TypeNodeFlat[] types)`
  from the head words at `0x04`, `0x24`, `0x44`, and calls
  `signTypedMessage`, which hashes them with
  `EIP712Encoder.hashTypedMessage` (`Encoder.lean`). Its
  `OnlyDelegateCall` check and the storage write are not modeled here (see
  `SafeSigning`).
* `_locateArgument` requires the length word and the content (`length *
  itemSize` bytes) to lie inside `msg.data`, so the library reads its
  arguments from calldata.
* `types[i]` is three words at `offset + 0x60 * i`: `parent`, the raw
  `encoding` word (validated when read, `Encoder.lean`), `typeHash`.
* Arithmetic on `Nat`: `msg.data.length - 0x24` cannot underflow after the
  `0x64` check, nor `msg.data.length - offset` after the pointer check.

`signTypedMessage(bytes, bytes, TypeNodeFlat[])` called by its own selector
gets its arguments from solc's ABI decoder instead, which reads the same
head words and the same places (with stricter checks of its own); the
differential test checks that both routes sign the same digest.
-/

namespace EIP712
open DecoderFaithfulness

/-- `_locateArgument(head, itemSize)`: the content offset and the length. -/
def locateArgument (D : Bytes) (head itemSize : Nat) : Option (Nat × Nat) :=
  let pointer := load D head
  -- selector, pointer, length word
  if pointer > D.length - 0x24 then none
  else
    let offset := pointer + 0x24
    let length := load D (pointer + 0x04)
    if length > (D.length - offset) / itemSize then none else some (offset, length)

/-- The `bytes calldata` at `offset` of length `length`. -/
def argBytes (D : Bytes) (offset length : Nat) : Bytes := (D.drop offset).take length

/-- `TypeNodeFlat[] calldata` at `offset` with `length` elements. -/
def typesAt (D : Bytes) (offset length : Nat) : List TNF :=
  (List.range length).map fun i =>
    ⟨load D (offset + 0x60 * i), load D (offset + 0x60 * i + 0x20),
     (D.drop (offset + 0x60 * i + 0x40)).take 32⟩

/-- The arguments `fallback` decodes: `(domain, message)` locations and the
    `types` array. -/
def fallbackArgs (D : Bytes) : Option ((Nat × Nat) × (Nat × Nat) × List TNF) :=
  -- selector and three head words
  if D.length < 0x64 then none
  else
    match locateArgument D 0x04 1, locateArgument D 0x24 1, locateArgument D 0x44 0x60 with
    | some a0, some a1, some (t, n) => some (a0, a1, typesAt D t n)
    | _, _, _ => none

/-- The digest `fallback()` → `signTypedMessage` signs (`none`: revert). -/
def fallbackDigest (K : Bytes → Bytes) (D : Bytes) : Option Bytes :=
  match fallbackArgs D with
  | none => none
  | some ((d, dl), (m, ml), types) =>
    hashTypedMessage K (argBytes D d dl) (argBytes D m ml) types

end EIP712
