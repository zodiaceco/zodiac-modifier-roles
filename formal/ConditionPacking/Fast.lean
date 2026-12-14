import ConditionPacking.Main

/-!
# A fast `packBuf`, for the test driver

`runFrom` transcribes `_layoutShapes`' loop as nested closures, which take
exponential time to evaluate. `packBufFast` reads each entry's layout from
the tree instead; `packBufFast_eq` proves it is the same buffer for every
shape array `Integrity` accepts, so the driver tests `packBuf` itself.
-/

namespace ConditionPacking
open DecoderFaithfulness DecoderFaithfulness.Scan

/-- The layout of every entry, from the tree. -/
def fastLay (ns : Array FNode) (cap : Nat → Bool) (i : Nat) : Lay :=
  let t := build ns i
  ⟨childCount ns i, t.headWords, t.dyn, t.innerCap cap⟩

def packBufFast (ns : Array FNode) (rs : Array RuleIn) : Bytes :=
  let os := allOps rs.toList
  b1 1 ++ b2 ns.size ++ b2 rs.size ++ b2 os.length ++ b1 (hdrFlags rs.toList) ++
    (List.range ns.size).flatMap
      (fun i => shapeEntryOf ns (captured os) i (fastLay ns (captured os) i)) ++
    (List.range rs.size).flatMap (ruleEntry rs) ++
    opBytes os 0 ++ litPool os

theorem packBufFast_eq (ns : Array FNode) (rs : Array RuleIn) (hok : shapesOK ns) :
    packBufFast ns rs = packBuf ns rs := by
  unfold packBufFast packBuf
  have h : (List.range ns.size).map (fun i => shapeEntryOf ns (captured (allOps rs.toList)) i
        (fastLay ns (captured (allOps rs.toList)) i)) =
      (List.range ns.size).map (shapeEntry ns (captured (allOps rs.toList))) := by
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp only [shapeEntry, fastLay, packed_layout ns _ hok i hi]
  simp only [List.flatMap_def, h]

end ConditionPacking
