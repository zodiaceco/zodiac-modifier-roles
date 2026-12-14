import Evaluate.Types

/-!
# `OperandValue`: transcription

Transcribed from `OperandValue.sol` (commit cad7518b), with
`LiteralLib.mload` / `peek` and `LocationLib.asCalldata` / `asLength`.

Every read starts from `asBytes`: the operand's bytes as they are. The other
readers are functions of those bytes:

* `asWord`: the first 32 bytes zero-filled (`bytes32(data)` for a calldata
  slice, `LiteralLib.peek` for a literal, the word itself for the 32-byte
  sources) and the byte length, then `Raw` (exactly 32 bytes), `Uint`
  (1..32 bytes, `SHR`) or `Int` (1..32 bytes, `SAR`).
* `asUint`, `asInt`, `asAddress`: range checks on `asWord`.
* `asBytes4`: exactly 4 bytes. The contract reads `Literal` and `Calldata`
  in place and fails every other source; those are 32-byte words, so the
  length check fails them too.

`asWord` is written as a function of `asBytes` here; in the contract it
reads the same location (`asCalldata`), literal (`peek`) or word. That the
two agree is checked by the differential test (`peek` masks the bytes past a
short literal; `head` zero-fills them).

`rd j` and `ln j` are what the location table holds for shape `j`
(`LocationLib.asCalldata`, `asLength`); `none` is an unset slot. They are
parameters, so the same readers serve the engine (`Engine.lean`) and the
specification it is proven equal to (`Spec.lean`).
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-- What a node's operands read: `Calldata` slots, `Length`s, and the
    return data of the nearest enclosing `Call` (32-byte words). -/
structure Reads where
  rd : Nat → Option Bytes
  ln : Nat → Option Nat
  ret : List Nat

/-- `OperandValue.asBytes`. -/
def asBytes (E : Env) (R : Reads) (o : Operand) : Option Bytes :=
  match o.src with
  | .calldata => R.rd o.index
  | .literal => some o.lit
  | .length => (R.ln o.index).map word
  | .returnData => R.ret[o.index]?.map word
  | .avatar => some (word E.avatar)
  | .to => some (word E.to)
  | .value => some (word E.value)

/-- `OperandValue.asWord` on an operand's bytes. -/
def wordOf (i : Interp) (bs : Bytes) : Option Nat :=
  match i with
  | .raw => if bs.length = 32 then some (head bs) else none
  | .uint =>
    if bs.length = 0 ∨ 32 < bs.length then none
    else some (head bs >>> ((32 - bs.length) * 8))
  | .int =>
    if bs.length = 0 ∨ 32 < bs.length then none
    else some (sar (head bs) ((32 - bs.length) * 8))

/-- `asUint` on bytes: an `Int` operand below zero fails. -/
def uintOf (i : Interp) (bs : Bytes) : Option Nat :=
  match wordOf i bs with
  | none => none
  | some w => if i = .int ∧ 2 ^ 255 ≤ w then none else some w

/-- `asInt` on bytes: a `Uint` or `Raw` operand above `int256.max` fails. -/
def intOf (i : Interp) (bs : Bytes) : Option Int :=
  match wordOf i bs with
  | none => none
  | some w => if i ≠ .int ∧ 2 ^ 255 ≤ w then none else some (toInt w)

/-- `asAddress` on bytes: a word above `uint160.max` fails. -/
def addrOf (i : Interp) (bs : Bytes) : Option Nat :=
  match wordOf i bs with
  | none => none
  | some w => if 2 ^ 160 ≤ w then none else some w

/-- `asBytes4` on bytes. -/
def bytes4Of (bs : Bytes) : Option Bytes := if bs.length = 4 then some bs else none

/-- A node's operand with what `asBytes` read for it. Every operator reads
    its operands through `asBytes` (or a function of it), so a node's
    evaluation is a function of these pairs. -/
abbrev Arg := Operand × Option Bytes

/-- `operands.atIndex(k)`, read. An index past the node's operands
    (excluded by `Integrity`'s operand counts) reads as a failed operand. -/
def nth (xs : List Arg) (k : Nat) : Arg := xs.getD k (default, none)

def Arg.word (x : Arg) : Option Nat := x.2.bind (wordOf x.1.i)
def Arg.uint (x : Arg) : Option Nat := x.2.bind (uintOf x.1.i)
def Arg.int (x : Arg) : Option Int := x.2.bind (intOf x.1.i)
def Arg.addr (x : Arg) : Option Nat := x.2.bind (addrOf x.1.i)
def Arg.bytes4 (x : Arg) : Option Bytes := x.2.bind bytes4Of

/-- A node's operands, read. -/
def args (E : Env) (R : Reads) (ops : List Operand) : List Arg :=
  ops.map fun o => (o, asBytes E R o)

end Evaluate
