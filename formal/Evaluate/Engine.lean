import Evaluate.Leaves
import DecoderFaithfulness.Captures

/-!
# `Engine`: transcription

Transcribed from `Engine.sol` (branch `contracts-v3-next`,
commit cad7518b): `evaluate`, `_evaluate`,
`_logical`, `_iterate`, `_call`, `_slice`; with `Slice.narrow`,
`AbiScanner.scanArrayElement`, `LocationLib` and `Evaluator.evaluate`.

The walk over the rule tree (`eval`, `logical`, `iterate`) is written once,
over an abstract location table `Mem σ`: what a `Calldata` operand reads
(`rd`), what a `Length` operand reads (`ln`), and the three writes `Engine`
makes to the table: `Slice` narrows a slot and restores it afterwards,
`Some` / `Every` scan an element (`scanArrayElement`). `engine` is the
contract's table (`Loc`, `DecoderFaithfulness.Captures`); `Spec.lean` gives a
second instance that reads values instead of locations, and
`Faithful.lean` proves the two agree on every condition `Integrity`
accepts.

State threaded through the walk: the table `σ` and the consumption records.
The return data of the nearest enclosing `Call` is a parameter (`_call`
restores it after its child). `none` is a panic, which reverts the whole
evaluation.

Deviations (beyond those of `Leaves.lean` and `DecoderFaithfulness`):

* A node that `Integrity` would reject can make the contract read past its
  operands or children (`firstChild` of a leaf is the node itself, so it
  recurses until it runs out of gas). The model reads a missing operand as
  failed (`nth`) and a missing child as a revert (`none`).
* `scanArrayElement` is `DecoderFaithfulness.Scan.scanElementC` on the slot's
  fields (an unset slot reads as zeros); it is only reached on an `Array`
  slot `scan` recorded (`Integrity`: `Some` / `Every` operands are in-scope
  `Array`s, and an unset slot fails `asLength` first). The slices are unchecked,
  so on an unset slot the contract would read unrelated calldata.
-/

namespace DecoderFaithfulness.Scan

/-! Fields of a slot word (`LocationLib`). -/

def Slot.off : Slot → Nat | .unset => 0 | .set o _ _ _ _ => o
def Slot.len : Slot → Nat | .unset => 0 | .set _ l _ _ _ => l
def Slot.start : Slot → Nat | .unset => 0 | .set _ _ st _ _ => st

/-- `LocationLib.asLength`. -/
def Slot.length : Slot → Option Nat
  | .unset => none
  | .set _ _ st en _ => some (en - st)

/-- `LocationLib.slice`: the range `[start, end)`, counted from the current
    start; elements of an Array, bytes of anything else. -/
def Slot.narrow (sl : Slot) (st en : Nat) : Slot :=
  match sl with
  | .set o l s0 _ _ => .set o l (s0 + st) (s0 + en) true
  | .unset => .unset

end DecoderFaithfulness.Scan

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-- A location table: reads and the writes `Engine` makes. -/
structure Mem (σ : Type) where
  /-- `LocationLib.asCalldata` -/
  rd : σ → Nat → Option Bytes
  /-- `LocationLib.asLength` (also the length `Slice.narrow` reads) -/
  ln : σ → Nat → Option Nat
  /-- `Slice.narrow` then `mstore`: narrow shape `j` to `[start, end)` -/
  narrow : σ → Nat → Nat → Nat → σ
  /-- `mstore(prev)` after a `Slice`: slot `j` as it was in the second table -/
  restore : σ → σ → Nat → σ
  /-- `scanArrayElement` for `Array` shape `j` at index `k` of its range -/
  elem : σ → Nat → Nat → σ

section
variable {σ : Type} (E : Env) (M : Mem σ)

def Mem.reads (s : σ) (ret : List Nat) : Reads := ⟨M.rd s, M.ln s, ret⟩

/-- A node's operands, read on table `s`. -/
def argsAt (ret : List Nat) (s : σ) (ops : List Operand) : List Arg :=
  args E (M.reads s ret) ops

/-- The array-length checks of `_iterate`: every Array has a stored
    location, and all share the first one's length. -/
def lengths (s : σ) : List Operand → Except Status Nat
  | [] => .error .malformed
  | o :: os =>
    match M.ln s o.index with
    | none => .error .malformed
    | some n =>
      let rec go : List Operand → Except Status Nat
        | [] => .ok n
        | o :: os =>
          match M.ln s o.index with
          | none => .error .malformed
          | some m => if m ≠ n then .error .arrayLengthMismatch else go os
      go os

/-- Each iteration of `_iterate` first scans the element at `index` of every
    Array, in operand order. -/
def scanAll (s : σ) (ops : List Operand) (index : Nat) : σ :=
  ops.foldl (fun s o => M.elem s o.index index) s

abbrev Outcome (σ : Type) := Option (Status × σ × List Entry)

mutual
  /-- `Engine._evaluate`. -/
  def eval (ret : List Nat) : Rule → σ → List Entry → Outcome σ
    | .mk op ops kids, s, c =>
      match op with
      | .and => logical ret true c kids s c
      | .or => logical ret false c kids s c
      | .some | .every =>
        match kids with
        | [] => none
        | k :: _ =>
          match lengths M s ops with
          | .error st => some (st, s, c)
          | .ok n => iterate ret (op = .every) ops k c 0 n s c
      | .slice =>
        match kids with
        | [] => none
        | k :: _ =>
          let t := (ops.getD 0 default).index
          match M.ln s t with
          | none => some (.malformed, s, c)
          | some len =>
            let xs := argsAt E M ret s ops
            match bounds (nth xs 1) (if ops.length = 3 then some (nth xs 2) else none) len with
            | none => some (.malformed, s, c)
            | some (st, en) =>
              match eval ret k (M.narrow s t st en) c with
              | none => none
              | some (r, s', c') => some (r, M.restore s' s t, c')
      | .call =>
        match kids with
        | [] => none
        | k :: _ =>
          match callExec E (argsAt E M ret s ops) with
          | .error st => some (st, s, c)
          | .ok ws => eval ws k s c
      | .withinAllowance =>
        (withinAllowance E (argsAt E M ret s ops) c).map fun (r, c') => (r, s, c')
      | .bitmask =>
        let xs := argsAt E M ret s ops
        some (bitmask (nth xs 0) (nth xs 1) (nth xs 2), s, c)
      | .withinRatio => (withinRatio E (argsAt E M ret s ops)).map fun r => (r, s, c)
      | .equal | .greaterThan | .lessThan =>
        let xs := argsAt E M ret s ops
        some (compare E op (nth xs 0) (nth xs 1), s, c)
  termination_by r => (sizeOf r, 0)

  /-- `Engine._logical`: `And` threads the records and stops at the first
      failure; `Or` runs each child from the incoming records `c0` and stops
      at the first pass. -/
  def logical (ret : List Nat) (all : Bool) (c0 : List Entry) :
      List Rule → σ → List Entry → Outcome σ
    | [], s, c => some (if all then .ok else .orViolation, s, c)
    | k :: ks, s, c =>
      match eval ret k s (if all then c else c0) with
      | none => none
      | some (r, s', c') =>
        if decide (r = .ok) != all then some (r, s', c') else logical ret all c0 ks s' c'
  termination_by ks => (sizeOf ks, 0)

  /-- The element loop of `Engine._iterate`, from `index`, `n` elements
      left: `Every` threads the records and stops at the first failure;
      `Some` runs each element from the incoming records `c0` and stops at
      the first pass. -/
  def iterate (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule) (c0 : List Entry) :
      (index n : Nat) → σ → List Entry → Outcome σ
    | _, 0, s, c => some (if every then .ok else .someViolation, s, c)
    | index, n + 1, s, c =>
      match eval ret k (scanAll M s ops index) (if every then c else c0) with
      | none => none
      | some (r, s', c') =>
        if decide (r = .ok) != every then some (r, s', c') else iterate ret every ops k c0 (index + 1) n s' c'
  termination_by _ n => (sizeOf k, n + 1)
end

end

/-! ## The contract's location table -/

/-- The `Array` node with index `j` has element template `e`. -/
def elemOf (shp : Nat → Sh) (j : Nat) : Option Sh :=
  match shp j with
  | .array _ e => some e
  | _ => none

mutual
  /-- The shapes `Packer` flags `IS_CAPTURED`: the index of every `Calldata`
      and `Length` operand in the rule tree. `ConditionPacking` proves the
      flags stored are these. -/
  def captures : Rule → List Nat
    | .mk _ ops kids =>
      (ops.filter fun o => o.src = .calldata ∨ o.src = .length).map (·.index) ++ capturesAll kids
  def capturesAll : List Rule → List Nat
    | [] => []
    | k :: ks => captures k ++ capturesAll ks
end

/-- `IS_CAPTURED` of shape `j`. -/
def capOf (r : Rule) (j : Nat) : Bool := (captures r).contains j

theorem captures_op {op : Op} {ops : List Operand} {kids : List Rule} {o : Operand} (ho : o ∈ ops)
    (hs : o.src = .calldata ∨ o.src = .length) : o.index ∈ captures (.mk op ops kids) := by
  unfold captures
  exact List.mem_append_left _ (List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simpa using hs⟩, rfl⟩)

theorem mem_capturesAll {j : Nat} : ∀ {ks : List Rule}, j ∈ capturesAll ks ↔ ∃ k ∈ ks, j ∈ captures k
  | [] => by simp [capturesAll]
  | k :: ks => by simp [capturesAll, mem_capturesAll (ks := ks)]

theorem captures_kid {op : Op} {ops : List Operand} {kids : List Rule} {k : Rule} (hk : k ∈ kids)
    {j : Nat} (hj : j ∈ captures k) : j ∈ captures (.mk op ops kids) := by
  unfold captures
  exact List.mem_append_right _ (mem_capturesAll.mpr ⟨k, hk, hj⟩)

theorem capOf_iff {r : Rule} {j : Nat} : capOf r j = true ↔ j ∈ captures r := by simp [capOf]

/-- `Engine`'s table: the `Loc` that `AbiScanner.scan` fills. `shp j` is the
    shape node with index `j` (`ctx.rootShape.atIndex(j)`), `cap` the
    `IS_CAPTURED` flags. -/
def engine (cap : Nat → Bool) (cd : Bytes) (shp : Nat → Sh) : Mem Loc where
  rd L j := readSlot cd (L j)
  ln L j := (L j).length
  narrow L j st en := L.set j ((L j).narrow st en)
  restore L' L j := L'.set j (L j)
  elem L j k :=
    match elemOf shp j with
    | some e => scanElementC cap cd e (L j).off (L j).len (L j).start k L
    | none => L

/-- `Engine.evaluate`: scan, then the root rule from an empty return data.
    The returned records are those of the walk, on a failure too. -/
def evaluate (E : Env) (shp : Nat → Sh) (cd : Bytes) (root : Rule) (cons : List Entry) :
    Option (Status × List Entry) :=
  if (scanCap (capOf root) cd (shp 0)).1 = false then some (.malformed, cons) else
  match eval E (engine (capOf root) cd shp) [] root (scanCap (capOf root) cd (shp 0)).2 cons with
  | none => none
  | some (st, _, c) => some (st, c)

/-- `Evaluator.evaluate` after `Unpacker`: the status code, and the records
    on a pass (empty on a failure). `none` is a revert (panic). -/
def evaluator (E : Env) (shp : Nat → Sh) (cd : Bytes) (root : Rule) (cons : List Entry) :
    Option (Nat × List Entry) :=
  (evaluate E shp cd root cons).map fun (st, c) => if st = .ok then (0, c) else (st.code, [])

end Evaluate
