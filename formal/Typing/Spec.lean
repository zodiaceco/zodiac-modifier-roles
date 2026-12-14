import Evaluate

/-!
# `specs/integrity.md`, transcribed

The integrity spec as a predicate on the two flat arrays a condition
consists of (`shapes`, `rule`), written from the spec's text and not from
`Integrity.sol`: sets instead of bitmasks, ancestors instead of a scope
array filled top-down, one clause per row of the operator table, operand
positions instead of pattern strings. `Equiv.lean` proves it equivalent to
`Evaluate.integrityOK`, the transcription of the contract.

Notation shared with the contract model: `FNode` / `FRule` (the entries of
`shapes` / `rule`), `enc' ns j` (encoding of shape `j`), `par ns j`,
`rpar rs i` (parents), `rs[i]!.op`, `rs[i]!.ops`.

Section numbers are the spec's.
-/

namespace Typing
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

/-! ## Trees given by parent indices -/

/-- `a` is a strict ancestor of `i`, following `par`. -/
inductive Anc (par : Nat → Nat) : Nat → Nat → Prop
  | parent {i : Nat} : 0 < i → Anc par (par i) i
  | up {a i : Nat} : 0 < i → Anc par a (par i) → Anc par a i

/-- §1 **Breadth-first order** over `n` nodes: every node `i > 0` has
    `parent < i`, and every node `i > 1` has `parent ≥` the parent of
    node `i - 1`. -/
def BFS (par : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, 0 < i → i < n → par i < i ∧ (1 < i → par (i - 1) ≤ par i)

/-- The children of node `p` among `n` nodes: the nodes `i > 0` whose parent
    is `p`. -/
def children (par : Nat → Nat) (n p : Nat) : List Nat :=
  (List.range n).filter fun i => decide (0 < i ∧ par i = p)

/-! ## §2 Shapes -/

section
variable (ns : Array FNode)

/-- The children of shape `j`. -/
def shKids (j : Nat) : List Nat := children (par ns) ns.size j

/-- §2 **Children by encoding.** `Word`: none; `Tuple`: one or more;
    `Array`: one (the element); `Buffer`: none (opaque), one `Tuple` or
    `Word` (normal), or two or more `Buffer`s each opaque or normal (at
    most one child of their own; a normal one's child is constrained by its
    own row). -/
def ShapeNode (j : Nat) : Prop :=
  match enc' ns j with
  | .word => shKids ns j = []
  | .tuple => shKids ns j ≠ []
  | .array => (shKids ns j).length = 1
  | .buffer =>
    shKids ns j = [] ∨
    ((shKids ns j).length = 1 ∧ ∀ c ∈ shKids ns j, enc' ns c = .tuple ∨ enc' ns c = .word) ∨
    (2 ≤ (shKids ns j).length ∧
      ∀ c ∈ shKids ns j, enc' ns c = .buffer ∧ (shKids ns c).length ≤ 1)

/-- §1 and §2 for `shapes`: `1` to `65,535` nodes in breadth-first order,
    the root a `Buffer`, every node's children as its encoding allows, at
    most `256` `Array`s. -/
def ShapesSpec : Prop :=
  1 ≤ ns.size ∧ ns.size ≤ 65535 ∧ BFS (par ns) ns.size ∧ enc' ns 0 = .buffer ∧
  (∀ j < ns.size, ShapeNode ns j) ∧
  ((List.range ns.size).filter fun j => enc' ns j = .array).length ≤ 256

end

/-! ## §3 Operands -/

section
variable (ns : Array FNode)

/-- A `Calldata` operand of an `Array` shape. -/
def OfArray (o : Operand) : Prop := o.src = .calldata ∧ enc' ns o.index = .array

/-- §3 **Byte operand**: `Raw`, and not a sliced `Array` (`sliced`: the
    Arrays a `Slice` around the node narrows). -/
def ByteOperand (sliced : Nat → Prop) (o : Operand) : Prop :=
  o.i = .raw ∧ ¬(OfArray ns o ∧ sliced o.index)

/-- §3 **Word operand**: not a `Tuple` or an `Array` (other sources are one
    word, or a literal's bytes). -/
def WordOperand (o : Operand) : Prop :=
  o.src = .calldata → enc' ns o.index ≠ .tuple ∧ enc' ns o.index ≠ .array

/-- A `Literal` whose bytes are all zero. -/
def ZeroLiteral (o : Operand) : Prop := o.src = .literal ∧ ∀ b ∈ o.lit, b = 0

end

/-! ## §5 Scope -/

section
variable (ns : Array FNode) (rs : Array FRule)

/-- Array `b` is iterated around rule node `i`: an ancestor of `i` is a
    `Some` / `Every` over it. -/
def Iterated (i b : Nat) : Prop :=
  ∃ a, Anc (rpar rs) a i ∧ (rs[a]!.op = .some ∨ rs[a]!.op = .every) ∧
    ∃ o ∈ rs[a]!.ops, o.index = b

/-- Array `b` is sliced around rule node `i`: an ancestor of `i` is a
    `Slice` whose `target` is a `Calldata` operand of the `Array` `b`. -/
def Sliced (i b : Nat) : Prop :=
  ∃ a, Anc (rpar rs) a i ∧ rs[a]!.op = .slice ∧
    OfArray ns (rs[a]!.ops.getD 0 default) ∧ (rs[a]!.ops.getD 0 default).index = b

/-- Rule node `i` is inside a `Call`'s child subtree. -/
def InCall (i : Nat) : Prop := ∃ a, Anc (rpar rs) a i ∧ rs[a]!.op = .call

/-- §1 literal limit, §3 `Length` operand, §5 shape index, array elements
    and return data, for an operand of rule node `i`. -/
def OperandInScope (i : Nat) (o : Operand) : Prop :=
  ((o.src = .calldata ∨ o.src = .length) →
    o.index < ns.size ∧
    ∀ a, Anc (par ns) a o.index → enc' ns a = .array → Iterated rs i a) ∧
  (o.src = .length → enc' ns o.index = .array ∨ enc' ns o.index = .buffer) ∧
  (o.src = .literal → o.lit.length ≤ 65535) ∧
  (o.src = .returnData → InCall rs i)

/-! ## §4 Operators -/

/-- The number of children of rule node `i`. -/
def ruleKids (i : Nat) : Nat := (children (rpar rs) rs.size i).length

/-- §1 per node (at most `255` operands), §4 (the operator table and its
    bullets) and §5, for rule node `i`. Operand `m` is `arg m`. -/
def NodeSpec (i : Nat) : Prop :=
  let ops := rs[i]!.ops
  let n := ops.length
  let k := ruleKids rs i
  let arg := fun m => ops.getD m default
  let byte := ByteOperand ns (Sliced ns rs i)
  let word := WordOperand ns
  n ≤ 255 ∧ (∀ o ∈ ops, OperandInScope ns rs i o) ∧
  match rs[i]!.op with
  | .and | .or => n = 0 ∧ 1 ≤ k
  | .some | .every =>
    -- each operand a `Calldata` (`Raw`) of an `Array`, not iterated already
    1 ≤ n ∧ k = 1 ∧
    ∀ o ∈ ops, o.src = .calldata ∧ o.i = .raw ∧ enc' ns o.index = .array ∧
      ¬Iterated rs i o.index
  | .slice =>
    -- `[target, start]` or `[target, start, end]`
    k = 1 ∧ (n = 2 ∨ n = 3) ∧
    (arg 0).src = .calldata ∧ (arg 0).i = .raw ∧
    (enc' ns (arg 0).index = .word ∨ enc' ns (arg 0).index = .buffer ∨
      enc' ns (arg 0).index = .array) ∧
    ¬(enc' ns (arg 0).index = .array ∧ Iterated rs i (arg 0).index) ∧
    ∀ m, 1 ≤ m → m < n → word (arg m) ∧ ((arg m).i = .uint ∨ (arg m).i = .int)
  | .equal | .greaterThan | .lessThan =>
    k = 0 ∧ n = 2 ∧ (arg 0).i = (arg 1).i ∧
    (rs[i]!.op ≠ .equal → (arg 0).i = .uint ∨ (arg 0).i = .int) ∧
    ∀ m < 2, ((arg m).i = .raw → byte (arg m)) ∧ ((arg m).i ≠ .raw → word (arg m))
  | .bitmask => k = 0 ∧ n = 3 ∧ ∀ o ∈ ops, byte o
  | .withinRatio =>
    -- `[ref, rel, minRatio, maxRatio | refDecimals, relDecimals |
    --   refAdapter, refParams | relAdapter, relParams]`
    k = 0 ∧ (n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10) ∧
    (∀ m < n, if m = 7 ∨ m = 9 then byte (arg m) else word (arg m) ∧ (arg m).i = .uint) ∧
    ¬(ZeroLiteral (arg 2) ∧ ZeroLiteral (arg 3))
  | .withinAllowance =>
    -- `[allowanceKey, amount | inputDecimals, balanceDecimals | adapter, params]`
    k = 0 ∧ (n = 2 ∨ n = 4 ∨ n = 6) ∧ word (arg 0) ∧ (arg 0).i = .raw ∧
    ∀ m, 1 ≤ m → m < n → if m = 5 then byte (arg m) else word (arg m) ∧ (arg m).i = .uint
  | .call =>
    -- `[target, callData]` or `[target, selector, arg0, ...]`
    k = 1 ∧ 2 ≤ n ∧ word (arg 0) ∧ (arg 0).i = .uint ∧ byte (arg 1) ∧
    ∀ m, 2 ≤ m → m < n → byte (arg m) ∨ (word (arg m) ∧ ((arg m).i = .uint ∨ (arg m).i = .int))

/-- The `Literal` operands, in the order `Packer` pools them (node by node,
    operand by operand). -/
def literals : List Operand := (rs.toList.flatMap (·.ops)).filter (·.src = .literal)

/-- §1 for `rule` and §3 to §5 at every node: `1` to `65,535` nodes in
    breadth-first order, at most `65,535` operands in all, every literal's
    byte offset in the pool (each entry a 2-byte length and the bytes) fits
    in `uint16`. -/
def RulesSpec : Prop :=
  1 ≤ rs.size ∧ rs.size ≤ 65535 ∧ BFS (rpar rs) rs.size ∧
  (∀ i < rs.size, NodeSpec ns rs i) ∧
  (rs.toList.map (·.ops.length)).sum ≤ 65535 ∧
  ∀ k < (literals rs).length, (((literals rs).take k).map fun o => 2 + o.lit.length).sum ≤ 65535

/-- **The integrity spec**: what `Evaluator.pack` must accept. -/
def IntegritySpec : Prop := ShapesSpec ns ∧ RulesSpec ns rs

end

end Typing
