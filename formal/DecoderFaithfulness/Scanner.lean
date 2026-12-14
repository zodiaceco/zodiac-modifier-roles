import DecoderFaithfulness.Bytes

/-!
# `AbiScanner` — transcription

Transcribed from `contracts/evaluator-next` (branch
`contracts-v3-next`, commit cad7518b):

* `serialize/Packer.sol` `_layoutShapes` → `Sh.dyn`, `Sh.headWords`,
  `Sh.inlineSize` (the `IS_INLINE` flag and `headWords` field the scanner
  reads through `Shape.inlineSize`)
* `AbiScanner.sol` → `walk` (`_walk`, `_word`, `_bytes`, `_tuple`,
  `_array`), `tail` (`_tail`), `buffer` (`_buffer`), `clear` (`_clear`),
  `scan`, `scanElement` (`scanArrayElement`)
* `packed/Location.sol` → `Slot`, `Loc`

This file does not import the ABI spec. Each definition follows the Solidity
control flow. Deviations:

* The shape is the tree `Packer` flattens, not the packed BFS array. Each
  node carries its BFS index (`id`), which is the index of its location
  slot. `Packer.lean` proves that the child blocks and layout fields
  `Packer` computes describe this tree (`packed_children`, `packed_layout`);
  their byte encoding is tested.
* Arithmetic is on `Nat`. No operation in `AbiScanner` overflows a `uint256`
  for calldata shorter than `2^255` bytes: every sum is bounded by the
  calldata size, `length + 31` is guarded by `length ≤ body.length`, and
  `count * stride` by `count ≤ body.length / stride`.
* Calldata slices are pairs `(off, len)` of absolute positions. Slicing out
  of bounds reverts in Solidity; `AbiScanner` only slices inside its region
  (checked before each slice), so the model does not model reverts.
* `Location` packs offsets and lengths into 40 bits. Calldata is far
  shorter than `2^40` bytes (gas), so `Slot` keeps them as `Nat`.
-/

namespace DecoderFaithfulness.Scan

/-- A shape node, with its BFS index `id` (its location slot). The
    `Encoding` is the constructor. `Array` has exactly one child (Integrity),
    the template of every element. -/
inductive Sh where
  | word (id : Nat)
  | buffer (id : Nat) (lead : Nat) (kids : List Sh)
  | tuple (id : Nat) (kids : List Sh)
  | array (id : Nat) (elem : Sh)
  deriving Inhabited, Repr

def Sh.id : Sh → Nat
  | .word i | .buffer i _ _ | .tuple i _ | .array i _ => i

/-! ## `Packer._layoutShapes`

`Word` is inline; `Buffer` and `Array` are dynamic; a `Tuple` is dynamic if
any field is. A `Tuple`'s `headWords` is the sum of its fields' slots
(inline fields whole, dynamic ones one offset word); every other shape has
`headWords = 1`. `Shape.inlineSize` is `headWords * 32` if inline, else 0. -/

mutual
  def Sh.dyn : Sh → Bool
    | .word _ => false
    | .buffer .. => true
    | .array .. => true
    | .tuple _ ks => anyDyn ks
  def anyDyn : List Sh → Bool
    | [] => false
    | k :: ks => k.dyn || anyDyn ks
end

mutual
  def Sh.headWords : Sh → Nat
    | .tuple _ ks => sumHead ks
    | _ => 1
  def sumHead : List Sh → Nat
    | [] => 0
    | k :: ks => (if k.dyn then 1 else k.headWords) + sumHead ks
end

/-- `Shape.inlineSize`. -/
def Sh.inlineSize (s : Sh) : Nat := if s.dyn then 0 else s.headWords * 32

/-! ## Locations -/

/-- A location slot (`Location.sol`). `unset` is the zero word; a set slot
    holds the calldata region (`dataOffset`, `dataLength`), the active range
    `[start, stop)` (elements for an `Array`, bytes for every other shape)
    and the `IS_SLICED` bit. -/
inductive Slot where
  | unset
  | set (off len start stop : Nat) (sliced : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- `LocationLib.mstore(data, data.length)`: the whole region. -/
@[match_pattern] abbrev Slot.plain (off len : Nat) : Slot := .set off len 0 len false

/-- `LocationLib.mstore(data, count)`: an `Array` over all its elements. -/
@[match_pattern] abbrev Slot.arr (off len count : Nat) : Slot := .set off len 0 count false

abbrev Loc := Nat → Slot

def Loc.set (L : Loc) (i : Nat) (s : Slot) : Loc := fun j => if j = i then s else L j

/-- The zeroed table `LocationLib.allocate` returns. -/
def Loc.empty : Loc := fun _ => .unset

/-! ## Reading calldata -/

/-- `bytes32(data[off : off + len])` for a slice at absolute position `off`:
    its first 32 bytes, zero-filled past the slice's end. -/
def rd (cd : Bytes) (off len : Nat) : Nat :=
  wordVal ((((cd.drop off).take len) ++ zeros 32).take 32)

/-- `~uint256(31)`. -/
def notU31 : Nat := 2 ^ 256 - 32

/-- `Σ (inlineSize or 32)` over a tuple's fields: its head size, the first
    loop of `_tuple`. -/
def headSize : List Sh → Nat
  | [] => 0
  | k :: ks => (if k.inlineSize > 0 then k.inlineSize else 32) + headSize ks

mutual
  /-- `_clear`: zero the slot of every node in the subtree. -/
  def clear : Sh → Loc → Loc
    | .word i, L => L.set i .unset
    | .buffer i _ ks, L => clearAll ks (L.set i .unset)
    | .tuple i ks, L => clearAll ks (L.set i .unset)
    | .array i e, L => clear e (L.set i .unset)
  def clearAll : List Sh → Loc → Loc
    | [], L => L
    | k :: ks, L => clearAll ks (clear k L)
end

/-! ## `AbiScanner`

`walk` returns the encoded size, `0` on a mismatch (every valid encoding is
at least 32 bytes). `fields` and `elems` return `none` where `_tuple` /
`_array` `return 0` from inside their loop. -/

mutual
  /-- `_walk` with `_word`, `_bytes`, `_tuple`, `_array` inlined. -/
  def walk (cd : Bytes) : Sh → (off len : Nat) → Loc → Nat × Loc
    | .word i, off, len, L =>
      if len < 32 then (0, L) else (32, L.set i (.plain off 32))
    | .buffer i lead ks, off, len, L =>
      if len < 32 then (0, L) else
      let length := rd cd off len
      let bodyOff := off + 32
      let bodyLen := len - 32
      if length > bodyLen then (0, L) else
      let padded := (length + 31) &&& notU31
      if padded > bodyLen || rd cd (bodyOff + length) (padded - length) != 0 then (0, L) else
      let r := buffer cd (.buffer i lead ks) bodyOff length L
      (if r.1 then 32 + padded else 0, r.2)
    | .tuple i ks, off, len, L =>
      let cursor := headSize ks
      if cursor > len then (0, L) else
      match fields cd ks off len 0 cursor L with
      | (none, L1) => (0, L1)
      | (some c, L1) => (c, L1.set i (.plain off c))
    | .array i e, off, len, L =>
      if len < 32 then (0, L) else
      let count := rd cd off len
      let bodyOff := off + 32
      let bodyLen := len - 32
      let size := e.inlineSize
      let stride := if size > 0 then size else 32
      if count > bodyLen / stride then (0, L) else
      let r : Option Nat × Loc :=
        if size = 0 then elems cd e bodyOff bodyLen count 0 (count * stride) L
        else (some (count * stride), L)
      match r with
      | (none, L1) => (0, L1)
      | (some en, L1) => (32 + en, L1.set i (.arr off (32 + en) count))
  termination_by s => (sizeOf s, 5)

  /-- The second loop of `_tuple`, from field `ks.head` on: `head` is the
      position of its head slot, `cursor` where the next tail must start. -/
  def fields (cd : Bytes) : List Sh → (off len head cursor : Nat) → Loc → Option Nat × Loc
    | [], _, _, _, cursor, L => (some cursor, L)
    | k :: ks, off, len, head, cursor, L =>
      let size := k.inlineSize
      if size > 0 then
        let r := walk cd k (off + head) size L
        if r.1 = 0 then (none, r.2) else fields cd ks off len (head + size) cursor r.2
      else
        let r := tail cd k off len head cursor L
        if r.1 = 0 then (none, r.2) else fields cd ks off len (head + 32) r.1 r.2
  termination_by ks => (sizeOf ks, 3)

  /-- The dynamic-element loop of `_array`: `n` elements left, from index `i`. -/
  def elems (cd : Bytes) (e : Sh) : (off len n i cursor : Nat) → Loc → Option Nat × Loc
    | _, _, 0, _, c, L => (some c, L)
    | off, len, n + 1, i, c, L =>
      let r := tail cd e off len (i * 32) c L
      if r.1 = 0 then (none, r.2) else elems cd e off len n (i + 1) r.1 r.2
  termination_by _ _ n => (sizeOf e, n + 7)

  /-- `_tail`: the offset word at `head` must equal `cursor` (contiguous,
      in-order tails); then the tail is walked from `cursor`. -/
  def tail (cd : Bytes) (s : Sh) (off len head cursor : Nat) (L : Loc) : Nat × Loc :=
    if rd cd (off + head) (len - head) != cursor then (0, L) else
    let r := walk cd s (off + cursor) (len - cursor) L
    (if r.1 = 0 then 0 else cursor + r.1, r.2)
  termination_by (sizeOf s, 6)

  /-- `_buffer`, on a `Buffer` node and its exact data `(off, len)`. -/
  def buffer (cd : Bytes) : Sh → (off len : Nat) → Loc → Bool × Loc
    | .buffer i lead [k], off, len, L =>
      if lead ≥ len then (false, L) else
      let r := walk cd k (off + lead) (len - lead) L
      if r.1 != len - lead then (false, r.2) else (true, r.2.set i (.plain off len))
    | .buffer i _ ks, off, len, L =>
      (true, (variants cd ks off len L).set i (.plain off len))
    | _, _, _, L => (false, L)
  termination_by s => (sizeOf s, 4)

  /-- The variant loop of `_buffer`: a branch that does not fit is cleared. -/
  def variants (cd : Bytes) : List Sh → (off len : Nat) → Loc → Loc
    | [], _, _, L => L
    | k :: ks, off, len, L =>
      let r := buffer cd k off len L
      variants cd ks off len (if r.1 then r.2 else clear k r.2)
  termination_by ks => (sizeOf ks, 3)
end

/-- `AbiScanner.scan`: the root `Buffer` on the whole calldata. -/
def scan (cd : Bytes) (root : Sh) : Bool × Loc := buffer cd root 0 cd.length Loc.empty

/-- `AbiScanner.scanArrayElement`, for an `Array` node whose slot is
    `.arr off len start _`: element `idx` of the active range. The return
    value of `_walk` is discarded. -/
def scanElement (cd : Bytes) (e : Sh) (off len start idx : Nat) (L : Loc) : Loc :=
  let i := idx + start
  let bodyOff := off + 32
  let bodyLen := len - 32
  let size := e.inlineSize
  let st := if size > 0 then i * size else rd cd (bodyOff + i * 32) (bodyLen - i * 32)
  (walk cd e (bodyOff + st) (bodyLen - st) L).2

end DecoderFaithfulness.Scan
