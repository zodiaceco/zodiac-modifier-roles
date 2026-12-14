import DecoderFaithfulness.Spec
import DecoderFaithfulness.Scanner

/-!
# Shapes, values and locations

* `WF s`: the structural rules `Integrity._shapes` enforces on a shape tree.
* `Desc s v`: shape `s` describes the value `v` (of `Spec.lean`).
* `Good L s v off`: the location table `L` records, for every node of `s`,
  where the ABI spec puts the component of `v` it stands for, given that
  `enc v` starts at `off`. This is what conditions read.

`Buffer` values: a normal `Buffer` (one child) describes nested calldata
`.call pre args` (`pre` the leading bytes, `args` the parameters its `Tuple`
child describes, or the one word its `Word` child describes). Opaque and
variant `Buffer`s describe any `.bytes b`.
-/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

/-! ## Well-formed shapes (`Integrity._shapes`) -/

def Sh.isBuffer : Sh → Bool
  | .buffer .. => true
  | _ => false

def Sh.isParams : Sh → Bool
  | .tuple .. | .word _ => true
  | _ => false

mutual
  /-- `Integrity._shapes`, per node: a `Tuple` has fields; a `Buffer` has
      either one `Tuple` or `Word` child (normal), or none or 2+ `Buffer`
      children (opaque, variant). (`Word` has no children and `Array` one by
      construction of `Sh`.) -/
  def Sh.WF : Sh → Prop
    | .word _ => True
    | .tuple _ ks => ks ≠ [] ∧ WFAll ks
    | .array _ e => e.WF
    | .buffer _ _ [k] => k.isParams ∧ k.WF
    | .buffer _ _ ks => (∀ k ∈ ks, k.isBuffer) ∧ WFAll ks
  def WFAll : List Sh → Prop
    | [] => True
    | k :: ks => k.WF ∧ WFAll ks
end

mutual
  /-- Slot indices of a subtree. Distinct in a packed shape (BFS indices). -/
  def Sh.ids : Sh → List Nat
    | .word i => [i]
    | .buffer i _ ks => i :: idsAll ks
    | .tuple i ks => i :: idsAll ks
    | .array i e => i :: e.ids
  def idsAll : List Sh → List Nat
    | [] => []
    | k :: ks => k.ids ++ idsAll ks
end

/-! ## Values -/

/-- The bytes of a `bytes` value without length word and padding. For
    nested calldata, `pre ++ enc(args)`. -/
def content : Val → Bytes
  | .bytes b => b
  | .call pre args => pre ++ encTuple args
  | _ => []

mutual
  def Desc : Sh → Val → Prop
    | .word _, .word w => w.length = 32
    | .tuple _ ks, .tuple vs => ks ≠ [] ∧ DescL ks vs
    | .array _ e, .array vs => DescAll e vs
    | .buffer _ lead [.word _], .call pre [.word w] => pre.length = lead ∧ w.length = 32
    | .buffer _ lead [.tuple _ ks], .call pre args => pre.length = lead ∧ ks ≠ [] ∧ DescL ks args
    | .buffer _ _ ks, .bytes _ => ks.length ≠ 1
    | _, _ => False
  termination_by s v => (sizeOf s, sizeOf v)
  def DescL : List Sh → List Val → Prop
    | [], [] => True
    | k :: ks, v :: vs => Desc k v ∧ DescL ks vs
    | _, _ => False
  termination_by ks vs => (sizeOf ks, sizeOf vs)
  def DescAll : Sh → List Val → Prop
    | _, [] => True
    | e, v :: vs => Desc e v ∧ DescAll e vs
  termination_by e vs => (sizeOf e, sizeOf vs + 1)
end

/-- The value a normal `Buffer`'s child stands for. -/
def paramsVal : Sh → List Val → Val
  | .word _, args => args.headD default
  | _, args => .tuple args

/-! ## Locations -/

/-- `L` is zero on every node of the subtree. -/
def Cleared (L : Loc) (s : Sh) : Prop := ∀ i ∈ s.ids, L i = .unset

mutual
  /-- `enc v` starts at `off`. Below an `Array`, the slots hold the element
      last scanned; `Good` says nothing about them (`scanElement` does). -/
  def Good (L : Loc) : Sh → Val → Nat → Prop
    | .word i, _, off => L i = .plain off 32
    | .tuple i ks, .tuple vs, off =>
      L i = .plain off (encTuple vs).length ∧ GoodFields L ks vs off 0 (headLen vs)
    | .array i _, .array vs, off =>
      L i = .arr off (enc (.array vs)).length vs.length
    | .buffer i lead ks, v, off => GoodB L (.buffer i lead ks) v (off + 32)
    | _, _, _ => False
  termination_by s v => (sizeOf s, 2, sizeOf v)

  /-- `content v` of a `Buffer` value starts at `off`. -/
  def GoodB (L : Loc) : Sh → Val → Nat → Prop
    | .buffer i lead [k], v, off =>
      L i = .plain off (content v).length ∧
      match v with
      | .call _ args => Good L k (paramsVal k args) (off + lead)
      | _ => False
    | .buffer i _ ks, v, off =>
      L i = .plain off (content v).length ∧ GoodVariants L ks (content v) off
    | _, _, _ => False
  termination_by s v => (sizeOf s, 1, sizeOf v)

  /-- The fields of a tuple, from `ks.head` on: heads from `head`, tails from
      `cursor` (both relative to `off`), as `encParts` lays them out. -/
  def GoodFields (L : Loc) : List Sh → List Val → (off head cursor : Nat) → Prop
    | [], [], _, _, _ => True
    | k :: ks, v :: vs, off, head, cursor =>
      if v.isStatic then
        Good L k v (off + head) ∧ GoodFields L ks vs off (head + (enc v).length) cursor
      else
        Good L k v (off + cursor) ∧ GoodFields L ks vs off (head + 32) (cursor + (enc v).length)
    | _, _, _, _, _ => False
  termination_by ks vs => (sizeOf ks, 0, sizeOf vs)

  /-- Each branch of a variant `Buffer` on content `b` at `off`: the branch
      fits (some value it describes has content `b`) and its locations are
      those of that value; or it does not fit and is cleared. -/
  def GoodVariants (L : Loc) : List Sh → Bytes → Nat → Prop
    | [], _, _ => True
    | k :: ks, b, off =>
      ((∃ v, Desc k v ∧ content v = b ∧ GoodB L k v off) ∨
        ((∀ v, Desc k v → content v ≠ b) ∧ Cleared L k)) ∧
      GoodVariants L ks b off
  termination_by ks => (sizeOf ks, 0, 0)
end

/-! ## Placement -/

/-- `bs` sits in `cd` at position `l`. -/
def At (cd : Bytes) (l : Nat) (bs : Bytes) : Prop :=
  (cd.drop l).take bs.length = bs ∧ l + bs.length ≤ cd.length

end DecoderFaithfulness.Scan
