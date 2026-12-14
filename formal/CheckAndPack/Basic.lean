import ConditionPacking.Certainty

/-!
# The SDK's `checkAndPack`, `unpack` and `isValidPacked`

The specification `src/` of `@zodiaceco/roles-core` implements:

* `checkAndPack.ts`: `checkAndPack` is `InRange` (which ABI decoding
  enforces for `Evaluator.pack`), then `Integrity.enforce`, then
  `Packer.pack`.
* `unpack.ts`: `unpack` reads a buffer back into the flat condition, packs
  that again and compares; `isValidPacked` is whether `unpack` succeeds. The
  TypeScript stops early on buffers too short for what they declare, which
  the comparison rejects anyway.

Inputs are the raw numbers of the ABI structs in `PackTypes.sol`. The
TypeScript also rejects what is not a non-negative integer or not a hex
string; here numbers are `Nat` and literals bytes. `Main.lean` has the
theorems; `test/formal/sdk.spec.ts` compares the TypeScript with these
definitions and with `Evaluator.pack`.
-/

namespace CheckAndPack
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate ConditionPacking

/-- `PackTypes.Shape`. -/
structure ShapeIn where
  parent : Nat
  encoding : Nat
  leadingBytes : Nat
  deriving Inhabited

/-! `PackTypes.Operand` and `PackTypes.Rule` are `OpIn` and `RuleIn`. -/

/-- The input with its enums decoded, as `Integrity` takes it. -/
def toNode (s : ShapeIn) : FNode := ⟨decEnc s.encoding, s.parent, s.leadingBytes⟩
def ofOpIn (o : OpIn) : Operand := ⟨decSrc o.src, decInterp o.interp, o.index, o.lit⟩
def ofRuleIn (r : RuleIn) : FRule := ⟨r.parent, decOp r.op, r.ops.map ofOpIn⟩
def nodes (ss : Array ShapeIn) : Array FNode := ss.map toNode
def ofRules (rs : Array RuleIn) : Array FRule := rs.map ofRuleIn

/-- Every field fits its ABI type: `uint16`, or an existing enum value. -/
def InRange (ss : Array ShapeIn) (rs : Array RuleIn) : Prop :=
  (∀ s ∈ ss.toList, s.parent < 2 ^ 16 ∧ s.encoding < 4 ∧ s.leadingBytes < 2 ^ 16) ∧
  ∀ r ∈ rs.toList, r.parent < 2 ^ 16 ∧ r.op < 12 ∧
    ∀ o ∈ r.ops, o.src < 7 ∧ o.interp < 3 ∧ o.index < 2 ^ 16

instance (ss : Array ShapeIn) (rs : Array RuleIn) : Decidable (InRange ss rs) := by
  unfold InRange; infer_instance

/-- `checkAndPack`: `none` is a thrown error. -/
def checkAndPack (ss : Array ShapeIn) (rs : Array RuleIn) : Option Bytes :=
  if InRange ss rs ∧ integrityOK (nodes ss) (ofRules rs) then
    some (packBufFast (nodes ss) rs)
  else none

/-- The parents of `n` breadth-first entries from their child counts: the
    children of entry `0` follow the root, then those of entry `1`, ... -/
def parentsOf (cc : Nat → Nat) (n : Nat) : List Nat :=
  0 :: (List.range n).flatMap fun i => List.replicate (cc i) i

section
variable (b : Bytes)

/-- Operand `k`, with only the fields its source has. -/
def unpackOperand (k : Nat) : OpIn :=
  let p := operandsPtr b + 3 * k
  let s := opSource b p
  ⟨s, opInterp b p, if s ≤ 2 then opIndex b p else 0,
    if s = 3 then litData b (literalsPtr b + opIndex b p) else []⟩

def unpackShape (ps : List Nat) (i : Nat) : ShapeIn :=
  let p := shapesPtr + 9 * i
  ⟨ps.getD i 0, shEncoding b p, shLeadingBytes b p⟩

def unpackRule (ps : List Nat) (r : Nat) : RuleIn :=
  let p := rulesPtr b + 8 * r
  let n := ruOperandCount b p
  ⟨ps.getD r 0, ruOperator b p,
    (List.range' (if n > 0 then ruOperandStart b p else 0) n).map (unpackOperand b)⟩

/-- The flat condition in the buffer, `none` for another version or child
    counts that do not add up. Reads past the end give zeros. -/
def decode : Option (Array ShapeIn × Array RuleIn) :=
  let n := hdrShapes b
  let m := hdrRules b
  let ps := parentsOf (fun i => shChildCount b (shapesPtr + 9 * i)) n
  let qs := parentsOf (fun r => ruChildCount b (rulesPtr b + 8 * r)) m
  if hdrVersion b = 1 ∧ ps.length = n ∧ qs.length = m then
    some (((List.range n).map (unpackShape b ps)).toArray,
      ((List.range m).map (unpackRule b qs)).toArray)
  else none

/-- `unpack`: the decoded condition if packing it gives the same bytes;
    `none` is a thrown error. -/
def unpack : Option (Array ShapeIn × Array RuleIn) :=
  match decode b with
  | some (ss, rs) => if checkAndPack ss rs = some b then some (ss, rs) else none
  | none => none

def isValidPacked : Bool := (unpack b).isSome
end

/-! ## The fields the format has -/

/-- An index only for `Calldata`, `Length`, `ReturnData`; bytes only for a
    `Literal`. -/
def normIn (o : OpIn) : OpIn :=
  ⟨o.src, o.interp, if o.src ≤ 2 then o.index else 0, if o.src = 3 then o.lit else []⟩

/-- Root parent `0` (nothing reads it, and it is not stored). -/
def normShapes (ss : Array ShapeIn) : Array ShapeIn :=
  ss.mapIdx fun i s => { s with parent := if i = 0 then 0 else s.parent }

def normRulesIn (rs : Array RuleIn) : Array RuleIn :=
  rs.mapIdx fun i r => ⟨if i = 0 then 0 else r.parent, r.op, r.ops.map normIn⟩

end CheckAndPack
