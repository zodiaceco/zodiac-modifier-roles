import Evaluate.Types

/-!
# `Integrity._rule`: transcription

Transcribed from `Integrity.sol` (commit cad7518b): `enforce`, `_rule`,
`_node`, `_match`, `_is`, `_inScope`, `_shape`, `_isZeroLiteral`, and the
`ShapeInfo` that `_shapes` computes (`encoding`, the enclosing `Array`s,
the `Array`'s own bit). `integrityOK` is true exactly when `enforce` does
not revert (`shapesOK` is `DecoderFaithfulness`'s transcription of
`_shapes`, see there for its deviations).

Deviations:

* **Sets for bitmasks.** `_shapes` gives the `m`-th `Array` (in index order)
  the bit `1 << m`, and fails beyond 256 Arrays; `ShapeInfo.arrays`,
  `Scope.iterated` and `Scope.sliced` are unions of such bits. Here they are
  lists of `Array` shape indices: `x & bit == 0` is "not a member",
  `arrays & ~iterated == 0` is "every enclosing Array is iterated". The bits
  are distinct, so the two agree (tested against `Evaluator.pack`).
* `keccak256(literal) == keccak256(new bytes(n))` in `_isZeroLiteral` is
  "every byte is zero" (no collision between two inputs of the same length
  matters here; tested).
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

section
variable (ns : Array FNode)

/-- The `Array`s enclosing shape `j` (`ShapeInfo.arrays`), from its parent
    up, with `fuel` steps (parents precede their children, so `j` steps
    reach the root). -/
def enclF : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, j =>
    if j = 0 then [] else
    let p := par ns j
    (if enc' ns p = .array then [p] else []) ++ enclF f p

def encl (j : Nat) : List Nat := enclF ns j j

/-- `_shapes`' Array count check: at most 256 `Array`s. -/
def arraysOK : Prop := ((List.range ns.size).filter fun j => enc' ns j = .array).length ≤ 256

instance : Decidable (arraysOK ns) := by unfold arraysOK; infer_instance

/-- `Integrity._rule`'s `Scope`. -/
structure Scope where
  iterated : List Nat
  sliced : List Nat
  returnData : Bool

/-- `_shape(op).encoding`: the shape of a `Calldata` operand; `Word` (the
    zero `ShapeInfo`) for other sources. -/
def shapeEnc (o : Operand) : Enc := if o.src = .calldata then enc' ns o.index else .word

/-- `_shape(op).bit != 0`: a `Calldata` operand of an `Array`. -/
def isArr (o : Operand) : Bool := o.src = .calldata ∧ enc' ns o.index = .array

/-- `Integrity._is`. -/
def isKind (sc : Scope) (o : Operand) (kind : Char) : Bool :=
  let raw := o.i = .raw
  let isCd := o.src = .calldata
  let isBytes := raw ∧ ¬(isArr ns o ∧ o.index ∈ sc.sliced)
  let isWord := ¬isCd ∨ shapeEnc ns o = .word ∨ shapeEnc ns o = .buffer
  match kind with
  | 'b' => isBytes
  | 'w' => isWord
  | 'u' => isWord ∧ o.i = .uint
  | 'n' => isWord ∧ ¬raw
  | 'v' => if raw then isBytes else isWord
  | 'c' => isCd ∧ raw ∧ ¬(isArr ns o ∧ o.index ∈ sc.iterated)
  | _ => false

/-- `Integrity._match`: one kind per operand, `|` where they may end. -/
def matchK (sc : Scope) : List Operand → List Char → Bool
  | [], [] => true
  | [], '|' :: _ => true
  | o :: os, '|' :: ps => matchK sc (o :: os) ps
  | [], _ :: _ => false
  | o :: os, p :: ps => isKind ns sc o p && matchK sc os ps
  | _ :: _, [] => false

/-- `Integrity._inScope`. -/
def inScope (sc : Scope) (o : Operand) : Bool :=
  match o.src with
  | .calldata | .length =>
    o.index < ns.size ∧
    (o.src = .length → enc' ns o.index = .array ∨ enc' ns o.index = .buffer) ∧
    (encl ns o.index).all (· ∈ sc.iterated)
  | .literal => o.lit.length ≤ 65535
  | .returnData => sc.returnData
  | _ => true

def isZeroLit (o : Operand) : Bool := o.src = .literal ∧ o.lit.all (· = 0)

/-- `Integrity._node`: the checks, and the scope the node hands to its
    children. -/
def nodeOK (sc : Scope) (op : Op) (ops : List Operand) (children : Nat) : Prop :=
  let n := ops.length
  n ≤ 255 ∧ ops.all (inScope ns sc) ∧
  match op with
  | .and | .or => n = 0 ∧ children ≠ 0
  | .some | .every =>
    n ≠ 0 ∧ children = 1 ∧ ops.all fun o => isKind ns sc o 'c' ∧ shapeEnc ns o = .array
  | .slice =>
    children = 1 ∧ matchK ns sc ops "cn|n".toList ∧ shapeEnc ns (ops.getD 0 default) ≠ .tuple
  | .call =>
    children = 1 ∧ 2 ≤ n ∧ isKind ns sc (ops.getD 0 default) 'u' ∧
    isKind ns sc (ops.getD 1 default) 'b' ∧ (ops.drop 2).all fun o => isKind ns sc o 'v'
  | .equal | .greaterThan | .lessThan =>
    children = 0 ∧ matchK ns sc ops "vv".toList ∧
    (ops.getD 0 default).i = (ops.getD 1 default).i ∧
    (op = .equal ∨ (ops.getD 0 default).i ≠ .raw)
  | .bitmask => children = 0 ∧ matchK ns sc ops "bbb".toList
  | .withinRatio =>
    children = 0 ∧ matchK ns sc ops "uuuu|uu|ub|ub".toList ∧
    (¬isZeroLit (ops.getD 2 default) ∨ ¬isZeroLit (ops.getD 3 default))
  | .withinAllowance =>
    children = 0 ∧ matchK ns sc ops "wu|uu|ub".toList ∧ (ops.getD 0 default).i = .raw

instance (sc : Scope) (op : Op) (ops : List Operand) (children : Nat) :
    Decidable (nodeOK ns sc op ops children) := by
  unfold nodeOK; cases op <;> infer_instance

/-- The scope `_node` hands to the children of a node. -/
def nextScope (sc : Scope) (op : Op) (ops : List Operand) : Scope :=
  match op with
  | .some | .every => { sc with iterated := (ops.map (·.index)) ++ sc.iterated }
  | .slice =>
    let t := ops.getD 0 default
    { sc with sliced := (if isArr ns t then [t.index] else []) ++ sc.sliced }
  | .call => { sc with returnData := true }
  | _ => sc

def rootScope : Scope := ⟨[], [], false⟩

end

section
variable (ns : Array FNode) (rs : Array FRule)

/-- `children[i]` in `_rule`: nodes `1..m-1` whose parent is `i`. -/
def rchildCount (i : Nat) : Nat :=
  ((List.range rs.size).filter (fun j => decide (1 ≤ j ∧ rpar rs j = i))).length

/-- `_isBFS` for every rule node after the root. -/
def rbfsOK : Prop :=
  ∀ i, 1 ≤ i → i < rs.size → rpar rs i < i ∧ (i = 1 ∨ rpar rs (i - 1) ≤ rpar rs i)

instance : Decidable (rbfsOK rs) :=
  decidable_of_iff (∀ i < rs.size, 1 ≤ i → rpar rs i < i ∧ (i = 1 ∨ rpar rs (i - 1) ≤ rpar rs i))
    ⟨fun h i h1 hi => h i hi h1, fun h i hi h1 => h i h1 hi⟩

/-- The scope node `i` receives: its parent's next scope (`scopes[parent]`),
    computed down the parent chain with `fuel` steps. -/
def scopeF : Nat → Nat → Scope
  | 0, _ => rootScope
  | f + 1, i =>
    if i = 0 then rootScope else
    let p := rpar rs i
    nextScope ns (scopeF f p) rs[p]!.op rs[p]!.ops

def scopeOf (i : Nat) : Scope := scopeF ns rs i i

/-- The literal offset check of `_rule`: before each `Literal`, the offset
    so far fits a `uint16`. -/
def litOffsetsOK : Prop :=
  let lits := (rs.toList.flatMap (·.ops)).filter (·.src = .literal)
  ∀ k < lits.length, ((lits.take k).map (fun o => 2 + o.lit.length)).sum ≤ 65535

instance : Decidable (litOffsetsOK rs) := by unfold litOffsetsOK; infer_instance

/-- `Integrity._rule` does not revert. -/
def rulesOK : Prop :=
  rs.size ≠ 0 ∧ rs.size ≤ 65535 ∧ rbfsOK rs ∧
  (∀ i < rs.size, nodeOK ns (scopeOf ns rs i) rs[i]!.op rs[i]!.ops (rchildCount rs i)) ∧
  litOffsetsOK rs ∧ (rs.toList.map (·.ops.length)).sum ≤ 65535

instance : Decidable (rulesOK ns rs) := by unfold rulesOK; infer_instance

/-- `Integrity.enforce` does not revert. -/
def integrityOK : Prop :=
  shapesOK ns ∧ ns.size ≤ 65535 ∧ arraysOK ns ∧ rulesOK ns rs

instance : Decidable (integrityOK ns rs) := by unfold integrityOK; infer_instance

end

end Evaluate
