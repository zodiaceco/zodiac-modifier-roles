import Evaluate.Faithful

/-!
# What a permission means: a predicate language over ABI values

`Pred` is a small predicate language for what a condition allows. Its terms
are operands (`Operand`): a `Calldata` operand on shape node `j` names the
component of the call's value at `j` (a path into the decoded ABI value),
at the element each enclosing `all` / `any` is at and in the open `slice`
window; a `Literal` names its bytes; `Length`, `ReturnData` and the call
context name one word.

| `Pred`            | holds when                                                                  |
| ----------------- | --------------------------------------------------------------------------- |
| `eqRaw [l, r]`    | both read, and the same bytes up to a keccak256 collision on the two values read (keccak256 of both agree, as the contract checks) |
| `cmp op [l, r]`   | both read as words (`Uint` / `Int`), and `l = r`, `l > r` or `l < r` (signed for `Int`) |
| `mask [v, m, e]`  | all three read, one non-zero length, `v[i] & m[i] = e[i]` for every byte    |
| `all arrs p`      | the arrays (zipped) have one length `n`, and `p` holds at every index `< n` |
| `any arrs p`      | the same length `n`, and `p` holds at some index `< n`                      |
| `slice [t, s, e?] p` | the window `[s, e)` of `t` is in bounds, and `p` holds in it             |
| `call ops p`      | the call (an oracle, `Env`) returns words `ws`, and `p` holds reading `ws`  |
| `ratio ops`       | an oracle atom: `WithinRatio` on what the operands read passes              |
| `allowance ops`   | an oracle atom: the predicate `A` on what the operands read                 |
| `and ps`, `or ps` | every / some `p`                                                            |
| `ff`              | never (a node without the child its operator needs)                         |

The denotation `sem` is a `Prop`, without statuses, records or evaluation
order. It reads operands through a location table (`Mem`), so it is
defined for the contract's table and for the specification's; on the
specification's (`spec R v`), a `Calldata` operand reads the component of
the value `v` (`compAt`). `denote E A R v p` is the predicate on the value.

`compile` turns a rule tree into a `Pred`, node for node.
-/

namespace Semantics
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

inductive Pred where
  | eqRaw (ops : List Operand)
  | cmp (op : Op) (ops : List Operand)
  | mask (ops : List Operand)
  | all (ops : List Operand) (p : Pred)
  | any (ops : List Operand) (p : Pred)
  | slice (ops : List Operand) (p : Pred)
  | call (ops : List Operand) (p : Pred)
  | ratio (ops : List Operand)
  | allowance (ops : List Operand)
  | and (ps : List Pred)
  | or (ps : List Pred)
  | ff
  deriving Inhabited, Repr

/-- The `Slice` end operand, if there is one. -/
def sliceEnd (xs : List Arg) (ops : List Operand) : Option Arg :=
  if ops.length = 3 then some (nth xs 2) else none

section
variable {σ : Type} (E : Env) (A : List Arg → Prop) (M : Mem σ)

mutual
  /-- **The denotation**, at table `S`, with `ret` the words the nearest
      enclosing `call` returned. -/
  def sem : List Nat → σ → Pred → Prop
    | ret, S, .eqRaw ops =>
      ∃ x y, (nth (argsAt E M ret S ops) 0).2 = some x ∧ (nth (argsAt E M ret S ops) 1).2 = some y ∧
        E.keccak x = E.keccak y
    | ret, S, .cmp op ops =>
      ∃ a b, (nth (argsAt E M ret S ops) 0).word = some a ∧
        (nth (argsAt E M ret S ops) 1).word = some b ∧
        Holds op ((ops.headD default).i = .int) a b
    | ret, S, .mask ops =>
      ∃ x y z, (nth (argsAt E M ret S ops) 0).2 = some x ∧ (nth (argsAt E M ret S ops) 1).2 = some y ∧
        (nth (argsAt E M ret S ops) 2).2 = some z ∧
        x.length ≠ 0 ∧ y.length = x.length ∧ z.length = x.length ∧
        ∀ i < x.length, (x.getD i 0).val &&& (y.getD i 0).val = (z.getD i 0).val
    | ret, S, .all ops p => ∃ n, lengths M S ops = .ok n ∧ ∀ i < n, sem ret (scanAll M S ops i) p
    | ret, S, .any ops p => ∃ n, lengths M S ops = .ok n ∧ ∃ i < n, sem ret (scanAll M S ops i) p
    | ret, S, .slice ops p =>
      ∃ len st en, M.ln S (ops.headD default).index = some len ∧
        bounds (nth (argsAt E M ret S ops) 1) (sliceEnd (argsAt E M ret S ops) ops) len = some (st, en) ∧
        sem ret (M.narrow S (ops.headD default).index st en) p
    | ret, S, .call ops p => ∃ ws, callExec E (argsAt E M ret S ops) = .ok ws ∧ sem ws S p
    | ret, S, .ratio ops => withinRatio E (argsAt E M ret S ops) = some .ok
    | ret, S, .allowance ops => A (argsAt E M ret S ops)
    | ret, S, .and ps => semAll ret S ps
    | ret, S, .or ps => semAny ret S ps
    | _, _, .ff => False
  def semAll : List Nat → σ → List Pred → Prop
    | _, _, [] => True
    | ret, S, p :: ps => sem ret S p ∧ semAll ret S ps
  def semAny : List Nat → σ → List Pred → Prop
    | _, _, [] => False
    | ret, S, p :: ps => sem ret S p ∨ semAny ret S ps
end

theorem semAll_iff (ret : List Nat) (S : σ) : ∀ ps : List Pred,
    semAll E A M ret S ps ↔ ∀ p ∈ ps, sem E A M ret S p
  | [] => by simp [semAll]
  | p :: ps => by simp [semAll, semAll_iff ret S ps]

theorem semAny_iff (ret : List Nat) (S : σ) : ∀ ps : List Pred,
    semAny E A M ret S ps ↔ ∃ p ∈ ps, sem E A M ret S p
  | [] => by simp [semAny]
  | p :: ps => by simp [semAny, semAny_iff ret S ps]

end

/-- The predicate on the value `v` of root shape `R`. -/
def denote (E : Env) (A : List Arg → Prop) (R : Sh) (v : Val) (p : Pred) : Prop :=
  sem E A (spec R v) [] SpecSt.init p

/-! ## From rules -/

mutual
  /-- A rule tree as a predicate, node for node. `Equal` / `GreaterThan` /
      `LessThan` compare bytes when the left operand is `Raw` (as
      `Engine._compare` does), words otherwise. -/
  def compile : Rule → Pred
    | .mk op ops kids =>
      match op with
      | .and => .and (compileL kids)
      | .or => .or (compileL kids)
      | .some => match kids with | [] => .ff | k :: _ => .any ops (compile k)
      | .every => match kids with | [] => .ff | k :: _ => .all ops (compile k)
      | .slice => match kids with | [] => .ff | k :: _ => .slice ops (compile k)
      | .call => match kids with | [] => .ff | k :: _ => .call ops (compile k)
      | .withinRatio => .ratio ops
      | .withinAllowance => .allowance ops
      | .bitmask => .mask ops
      | .equal | .greaterThan | .lessThan =>
        if (ops.headD default).i = .raw then .eqRaw ops else .cmp op ops
  def compileL : List Rule → List Pred
    | [] => []
    | k :: ks => compile k :: compileL ks
end

theorem compileL_eq : ∀ ks : List Rule, compileL ks = ks.map compile
  | [] => rfl
  | k :: ks => by simp [compileL, compileL_eq ks]

/-- No `WithinAllowance` node. -/
def AllowFree (r : Rule) : Prop := ∀ r', Sub r' r → r'.op ≠ .withinAllowance

/-- `Allowance` atoms read as "some incoming records make it pass". -/
def allowOK (E : Env) (xs : List Arg) : Prop :=
  ∃ c st c', withinAllowance E xs c = some (st, c') ∧ st = .ok

theorem nth_args_fst (E : Env) (R : Reads) (ops : List Operand) :
    (nth (args E R ops) 0).1 = ops.headD default := by
  cases ops <;> rfl

end Semantics
