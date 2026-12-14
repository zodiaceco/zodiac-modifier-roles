import DecoderFaithfulness
import Allowance

/-!
# `evaluator-next`: types

Transcribed from `contracts/evaluator-next/` (branch
`contracts-v3-next`, commit cad7518b):

* `EvaluatorTypes.sol` → `Status`, `Op` (`Operator`), `Src` (`Source`),
  `Interp` (`Interpretation`)
* `PackTypes.sol` → `Operand`, `FRule` (`Rule`, flat)
* the rule tree `Packer._packRules` lays out → `Rule`, `buildR`

Deviations:

* **The rule tree, not the packed bytes.** As for shapes
  (`DecoderFaithfulness.build`), the model takes the tree `Packer` flattens:
  the children of node `i` are the later nodes whose parent is `i`, in
  order (`buildR`). A `Literal` operand carries its bytes; `Packer` puts them
  in the literal pool and `LiteralLib.mload` / `peek` read them back. That
  the packed fields (`childOffset`, `childCount`, `operandStart`, literal
  offsets) describe this tree is not proven here; the differential test runs
  the real `Packer`, `Unpacker` and `Engine`.
* Words are `Nat`s below `2^256`; signed words are read with `toInt`
  (two's complement).
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-- `EvaluatorTypes.Status`, in enum order (`Status.code`). -/
inductive Status where
  | ok | malformed | orViolation | notEqual | notGreaterThan | notLessThan
  | arrayLengthMismatch | someViolation | bitmaskViolation
  | ratioZeroReference | ratioBelowMin | ratioAboveMax
  | pricingAdapterNotAContract | pricingAdapterReverted | pricingAdapterInvalidResult
  | pricingAdapterZeroPrice | allowanceExceeded
  | callNotAContract | callReverted | callInvalidResult
  deriving DecidableEq, Repr, Inhabited

/-- `uint8(status)`. -/
def Status.code : Status → Nat
  | .ok => 0 | .malformed => 1 | .orViolation => 2 | .notEqual => 3
  | .notGreaterThan => 4 | .notLessThan => 5 | .arrayLengthMismatch => 6
  | .someViolation => 7 | .bitmaskViolation => 8 | .ratioZeroReference => 9
  | .ratioBelowMin => 10 | .ratioAboveMax => 11 | .pricingAdapterNotAContract => 12
  | .pricingAdapterReverted => 13 | .pricingAdapterInvalidResult => 14
  | .pricingAdapterZeroPrice => 15 | .allowanceExceeded => 16
  | .callNotAContract => 17 | .callReverted => 18 | .callInvalidResult => 19

/-- The `Allowance` library's statuses are a subset. -/
def Status.ofAllowance : Allowance.Status → Status
  | .notAContract => .pricingAdapterNotAContract
  | .reverted => .pricingAdapterReverted
  | .invalidResult => .pricingAdapterInvalidResult
  | .zeroPrice => .pricingAdapterZeroPrice
  | .exceeded => .allowanceExceeded

/-- `Operator`. -/
inductive Op where
  | equal | greaterThan | lessThan | bitmask
  | and | or | some | every | slice | call
  | withinRatio | withinAllowance
  deriving DecidableEq, Repr, Inhabited

/-- `Source`. `avatar` is `From` (the Roles Core's `avatar()`). -/
inductive Src where
  | calldata | length | returnData | literal | avatar | to | value
  deriving DecidableEq, Repr, Inhabited

/-- `Interpretation`. -/
inductive Interp where
  | raw | uint | int
  deriving DecidableEq, Repr, Inhabited

/-- `PackTypes.Operand`: `index` is a shape index (`Calldata`, `Length`) or a
    return-data word index (`ReturnData`); `lit` the bytes of a `Literal`. -/
structure Operand where
  src : Src
  i : Interp
  index : Nat
  lit : Bytes
  deriving DecidableEq, Repr, Inhabited

/-- A rule node with its operands and children, as `Packer` lays it out. -/
inductive Rule where
  | mk (op : Op) (ops : List Operand) (kids : List Rule)
  deriving Inhabited, Repr

def Rule.op : Rule → Op | .mk op _ _ => op
def Rule.ops : Rule → List Operand | .mk _ ops _ => ops
def Rule.kids : Rule → List Rule | .mk _ _ ks => ks

/-! ## The flat rule array and the tree `Packer` lays out -/

/-- An entry of `Condition.rule` (`PackTypes.Rule`). -/
structure FRule where
  parent : Nat
  op : Op
  ops : List Operand
  deriving Inhabited, Repr

section
variable (rs : Array FRule)

def rpar (j : Nat) : Nat := rs[j]!.parent

/-- The children of rule `i`: later nodes whose parent is `i`, in order. -/
def rkids (i : Nat) : List Nat :=
  (List.range rs.size).filter (fun j => decide (i < j ∧ rpar rs j = i))

theorem mem_rkids {i j : Nat} : j ∈ rkids rs i ↔ j < rs.size ∧ i < j ∧ rpar rs j = i := by
  simp [rkids]

/-- The rule tree rooted at node `i`. -/
def buildR (i : Nat) : Rule :=
  .mk rs[i]!.op rs[i]!.ops ((rkids rs i).attach.map fun ⟨j, _⟩ => buildR j)
termination_by rs.size - i
decreasing_by have := (mem_rkids rs).mp ‹_›; omega

theorem buildR_eq (i : Nat) :
    buildR rs i = .mk rs[i]!.op rs[i]!.ops ((rkids rs i).map (buildR rs)) := by
  rw [buildR]; simp only [List.attach_map_val]

end

/-! ## Words -/

def W : Nat := 2 ^ 256

/-- `int256(uint256(w))`. -/
def toInt (w : Nat) : Int := if w < 2 ^ 255 then (w : Int) else (w : Int) - (W : Int)

/-- `uint256(int256 x)`. -/
def ofInt (x : Int) : Nat := (x % (W : Int)).toNat

/-- The first 32 bytes of `bs`, zero-filled past its end (`bytes32(data)`,
    `LiteralLib.peek`). -/
def head (bs : Bytes) : Nat := wordVal ((bs ++ zeros 32).take 32)

/-- `SAR`: arithmetic shift right of a 256-bit word. -/
def sar (w s : Nat) : Nat := ofInt (toInt w / ((2 : Int) ^ s))

/-! ## The environment -/

/-- What `Engine` reads besides calldata and the condition: the call context
    (`Captures.from`, `.to`, `.value`), keccak256, and the external calls,
    as oracles: the code size check (`code`), `staticcall` (`none`: it
    reverted), and Core's `accruedAllowance` (its balance). -/
structure Env where
  keccak : Bytes → Bytes
  code : Nat → Bool
  staticcall : Nat → Bytes → Option Bytes
  accrued : Nat → Nat
  avatar : Nat
  to : Nat
  value : Nat

/-- What evaluation threads: the consumption records (`Consumption`,
    `Allowance.Entry`). -/
abbrev Entry := Allowance.Entry

end Evaluate
