import ConditionPacking.Bytes

/-!
# `Packer.pack`, and the readers of its buffer — transcription

From `contracts/evaluator-next` (branch `contracts-v3-next`, commit
cad7518b):

* `serialize/Packer.sol` → `packBuf` (header, shapes, rules, operands,
  literals, each with `abi.encodePacked`, so plain concatenation).
* `serialize/Unpacker.sol` → `hdr*`, section pointers.
* `packed/Shape.sol`, `Rule.sol`, `Operand.sol`, `Literal.sol` → `sh*`,
  `ru*`, `op*`, `lit*`: each `mload`s 32 bytes at an entry and cuts a field
  out with `shr` / `and` / `byte` (`cut`).

Deviations:

* Memory is `buf ++ junk`: the readers `mload` 32 bytes, which can run past
  the last entry into whatever follows the buffer. `junk` is arbitrary (at
  least 32 bytes).
* The shape layout fields come from `layouts` (`DecoderFaithfulness/Packer.lean`,
  a transcription of `_layoutShapes` proven to give the tree's fields).
* Arithmetic on `Nat`; every packed field is in range by `Packable`.
-/

namespace ConditionPacking
open DecoderFaithfulness DecoderFaithfulness.Scan

/-- An entry of `Rule.operands` (`PackTypes.Operand`). `src` is
    `uint8(Source)`: 0 Calldata, 1 Length, 2 ReturnData, 3 Literal,
    4 From, 5 To, 6 Value. -/
structure OpIn where
  src : Nat
  interp : Nat
  index : Nat
  lit : Bytes
  deriving Inhabited

/-- An entry of `Condition.rule` (`PackTypes.Rule`). -/
structure RuleIn where
  parent : Nat
  op : Nat
  ops : List OpIn
  deriving Inhabited

def encNum : Enc → Nat
  | .word => 0
  | .buffer => 1
  | .tuple => 2
  | .array => 3

def b1 (n : Nat) : Bytes := natBE 1 n
def b2 (n : Nat) : Bytes := natBE 2 n

/-! ## Flat lists -/

def allOps (rs : List RuleIn) : List OpIn := rs.flatMap (·.ops)

/-- `operandStart` of rule `r`: operands of earlier rules. -/
def opStart (rs : List RuleIn) (r : Nat) : Nat := (allOps (rs.take r)).length

/-- Literal pool bytes of the operands `os`. -/
def litPool : List OpIn → Bytes
  | [] => []
  | o :: os => (if o.src = 3 then b2 o.lit.length ++ o.lit else []) ++ litPool os

/-- `indexOrOffset` of `o`, `off` being the pool size so far. -/
def iof (o : OpIn) (off : Nat) : Nat :=
  if o.src = 0 ∨ o.src = 1 ∨ o.src = 2 then o.index
  else if o.src = 3 then off else 0

/-- `_packOperands`: the operand section, `off` the literal pool size so far. -/
def opBytes : List OpIn → (off : Nat) → Bytes
  | [], _ => []
  | o :: os, off =>
    b1 (o.src * 16 + o.interp) ++ b2 (iof o off) ++
      opBytes os (off + if o.src = 3 then 2 + o.lit.length else 0)

/-- Rule tree, as for shapes: parents only. -/
def ruleNodes (rs : Array RuleIn) : Array FNode := rs.map fun r => ⟨.word, r.parent, 0⟩

/-- `_packOperands`' `captured[j]`: some `Calldata` or `Length` operand has
    index `j`. -/
def captured (os : List OpIn) (j : Nat) : Bool :=
  os.any fun o => decide ((o.src = 0 ∨ o.src = 1) ∧ o.index = j)

/-- `_packRules`: entry `i`. -/
def ruleEntry (rs : Array RuleIn) (i : Nat) : Bytes :=
  let cc := childCount (ruleNodes rs) i
  let n := rs[i]!.ops.length
  b1 rs[i]!.op ++ b2 cc ++
    b2 (if cc > 0 then nextChild (ruleNodes rs) i - i else 0) ++
    b1 n ++ b2 (if n > 0 then opStart rs.toList i else 0)

/-- The four flag bits of a shape: `IS_INLINE`, `IS_CAPTURED`,
    `HAS_CAPTURED_DESCENDANT`. -/
def shapeFlags (cap : Nat → Bool) (i : Nat) (l : Lay) : Nat :=
  (if l.isDynamic then 0 else 1) + 2 * (if cap i then 1 else 0) + 4 * (if l.inner then 1 else 0)

/-- A shape entry with layout `l`. -/
def shapeEntryOf (ns : Array FNode) (cap : Nat → Bool) (i : Nat) (l : Lay) : Bytes :=
  b1 (shapeFlags cap i l * 16 + encNum (enc' ns i)) ++ b2 ns[i]!.lead ++ b2 l.headWords ++
    b2 l.childCount ++ b2 (if l.childCount > 0 then nextChild ns i - i else 0)

/-- `_packShapes`: entry `i`. -/
def shapeEntry (ns : Array FNode) (cap : Nat → Bool) (i : Nat) : Bytes :=
  shapeEntryOf ns cap i (layouts ns cap i)

/-- Byte 7 of the header: `HAS_FROM`, `HAS_TO`, `HAS_VALUE`,
    `HAS_ALLOWANCE` (some `WithinAllowance`), `HAS_CALL` (some `Call`).
    `Unpacker` reads only `HAS_FROM`. -/
def hdrFlags (rs : List RuleIn) : Nat :=
  let os := allOps rs
  (if os.any (·.src = 4) then 1 else 0) + 2 * (if os.any (·.src = 5) then 1 else 0) +
    4 * (if os.any (·.src = 6) then 1 else 0) + 8 * (if rs.any (·.op = 11) then 1 else 0) +
    16 * (if rs.any (·.op = 9) then 1 else 0)

/-- `Packer.pack`. -/
def packBuf (ns : Array FNode) (rs : Array RuleIn) : Bytes :=
  let os := allOps rs.toList
  b1 1 ++ b2 ns.size ++ b2 rs.size ++ b2 os.length ++ b1 (hdrFlags rs.toList) ++
    (List.range ns.size).flatMap (shapeEntry ns (captured os)) ++
    (List.range rs.size).flatMap (ruleEntry rs) ++
    opBytes os 0 ++ litPool os

/-! ## Readers -/

/-- `mload(p)` on memory `mem`. -/
def mload (mem : Bytes) (p : Nat) : Nat := wordVal (((mem.drop p) ++ zeros 32).take 32)

section
variable (mem : Bytes)

-- Unpacker
def hdrVersion : Nat := mload mem 0 / 2 ^ 248
def hdrShapes : Nat := cut (mload mem 0) 29 2
def hdrRules : Nat := cut (mload mem 0) 27 2
def hdrOperands : Nat := cut (mload mem 0) 25 2
def hdrHasFrom : Bool := cut (mload mem 0) 24 1 % 2 = 1
def shapesPtr : Nat := 8
def rulesPtr : Nat := shapesPtr + 9 * hdrShapes mem
def operandsPtr : Nat := rulesPtr mem + 8 * hdrRules mem
def literalsPtr : Nat := operandsPtr mem + 3 * hdrOperands mem

-- ShapeLib, at entry pointer `p`
def shEncoding (p : Nat) : Nat := cut (mload mem p) 31 1 % 16
def shLeadingBytes (p : Nat) : Nat := cut (mload mem p) 29 2
def shInlineSize (p : Nat) : Nat := (mload mem p / 2 ^ 252 % 2) * (cut (mload mem p) 27 2 * 32)
def shSelfCap (p : Nat) : Bool := mload mem p / 2 ^ 253 % 2 = 1
def shInnerCap (p : Nat) : Bool := mload mem p / 2 ^ 254 % 2 = 1
def shChildCount (p : Nat) : Nat := cut (mload mem p) 25 2
def shChildOffset (p : Nat) : Nat := cut (mload mem p) 23 2

-- RuleLib
def ruOperator (p : Nat) : Nat := mload mem p / 2 ^ 248
def ruChildCount (p : Nat) : Nat := cut (mload mem p) 29 2
def ruChildOffset (p : Nat) : Nat := cut (mload mem p) 27 2
def ruOperandCount (p : Nat) : Nat := cut (mload mem p) 26 1
def ruOperandStart (p : Nat) : Nat := cut (mload mem p) 24 2

-- OperandLib
def opSource (p : Nat) : Nat := mload mem p / 2 ^ 252
def opInterp (p : Nat) : Nat := cut (mload mem p) 31 1 % 16
def opIndex (p : Nat) : Nat := cut (mload mem p) 29 2

-- LiteralLib (`peek` length, `mload` copies the data)
def litLength (p : Nat) : Nat := mload mem p / 2 ^ 240
def litData (p : Nat) : Bytes := ((mem.drop (p + 2)).take (litLength mem p))
end

end ConditionPacking
