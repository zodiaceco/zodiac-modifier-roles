import Evaluate.Panics

/-!
# The evaluator on values: specification

The same rule walk as `Engine` (`Evaluate.eval`), on a location table that
reads the ABI **value** instead of calldata locations:

* `compAt β j R v`: the component of `v` that shape node `j` of the root
  shape `R` stands for, following `R`'s structure: a tuple's field, a
  normal `Buffer`'s parameters (nested calldata), the branch of a variant
  `Buffer` that fits its bytes (none if no branch value fits: a cleared
  branch), and for an `Array` the element `β a` (the element the enclosing
  `Some` / `Every` is at).
* A `Calldata` operand on `j` reads `bytesOf` that component: its ABI
  encoding (`enc`), or for a `bytes` value its content (nested calldata
  included); cut to the `Slice` window of `j` if one is open. A `Length`
  operand reads its element count or byte length (the window's, under a
  `Slice`).
* `Slice` opens a window (`[start, end)` relative to the current one);
  `Some` / `Every` set `β a` to the absolute element index
  (window start + iteration index).

`Faithful.lean` proves that `Engine.evaluate` on the calldata of `v` is this
evaluation, for every condition `Integrity` accepts.
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-- What a `Calldata` operand reads of a component: its encoding, or the
    content of a `bytes` value. -/
def bytesOf : Val → Bytes
  | .bytes b => b
  | .call pre args => content (.call pre args)
  | v => enc v

/-- What a `Length` operand reads of a component: an array's element count,
    else the byte length of `bytesOf`. -/
def lenOf : Val → Nat
  | .array vs => vs.length
  | v => (bytesOf v).length

/-- `bytesOf` under a `Slice` window. (An Array's window counts elements, so
    as bytes it would be meaningless; `Integrity` forbids reading a sliced
    Array as bytes.) -/
def view (c : Val) (win : Option (Nat × Nat)) : Bytes :=
  match win with
  | none => bytesOf c
  | some (a, b) => ((bytesOf c).drop a).take b

noncomputable section
attribute [local instance] Classical.propDecidable

mutual
  /-- The component of `x` that node `j` of shape `s` stands for, with the
      element `β a` of each `Array` `a` on the way. -/
  def compAt (β : Nat → Nat) (j : Nat) : Sh → Val → Option Val
    | .word i, x => if i = j then some x else none
    | .tuple i ks, x =>
      if i = j then some x else
      match x with
      | .tuple vs => compL β j ks vs
      | _ => none
    | .array i e, x =>
      if i = j then some x else
      match x with
      | .array vs =>
        match vs[β i]? with
        | some y => compAt β j e y
        | none => none
      | _ => none
    | .buffer i _ [k], x =>
      if i = j then some x else
      match x with
      | .call _ args => compAt β j k (paramsVal k args)
      | _ => none
    | .buffer i _ ks, x => if i = j then some x else compV β j ks (content x)
  termination_by s => sizeOf s

  def compL (β : Nat → Nat) (j : Nat) : List Sh → List Val → Option Val
    | k :: ks, y :: ys => (compAt β j k y).or (compL β j ks ys)
    | _, _ => none
  termination_by ks => sizeOf ks

  /-- The branches of a variant `Buffer` on bytes `b`: a branch that fits
      reads the value it describes (unique, `Unique.lean`); one that does
      not fit reads nothing. -/
  def compV (β : Nat → Nat) (j : Nat) : List Sh → Bytes → Option Val
    | [], _ => none
    | k :: ks, b =>
      (if h : ∃ y, Desc k y ∧ content y = b then compAt β j k (Classical.choose h) else none).or
        (compV β j ks b)
  termination_by ks => sizeOf ks
end

/-- The specification's table: element bindings and `Slice` windows. -/
structure SpecSt where
  β : Nat → Nat
  w : Nat → Option (Nat × Nat)

def winStart (w : Nat → Option (Nat × Nat)) (j : Nat) : Nat := ((w j).map Prod.fst).getD 0

/-- Reading the value `v` of root shape `R`. -/
def spec (R : Sh) (v : Val) : Mem SpecSt where
  rd S j := (compAt S.β j R v).map fun c => view c (S.w j)
  ln S j := (compAt S.β j R v).map fun c => ((S.w j).map Prod.snd).getD (lenOf c)
  narrow S j st en :=
    { S with w := fun i => if i = j then some (winStart S.w j + st, en - st) else S.w i }
  restore S' S j := { S' with w := fun i => if i = j then S.w j else S'.w i }
  elem S j k := { S with β := fun i => if i = j then winStart S.w j + k else S.β i }

def SpecSt.init : SpecSt := ⟨fun _ => 0, fun _ => none⟩

/-- The rule on the value `v` of root shape `R`: status and records. -/
def evaluateSpec (E : Env) (R : Sh) (v : Val) (r : Rule) (cons : List Entry) :
    Option (Status × List Entry) :=
  (eval E (spec R v) [] r SpecSt.init cons).map fun (st, _, c) => (st, c)

end

end Evaluate
