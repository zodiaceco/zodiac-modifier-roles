import EIP712.Agree

/-!
# Checking the shape against the type trees

`shapeOfB` decides `ShapeOf` and `signShapeB` decides `SignShape`
(`shapeOfB_sound`, `signShapeB_sound`). The driver's `fit` query runs
`shapesOK` (decidable, `DecoderFaithfulness.Integrity`) and `signShapeB` on
the flat shape array the tests pass to `Evaluator.pack`, against the type
trees `layOf` computes, so the fuzz corpus checks that the permissions
satisfy the hypotheses of `sign_agree`.
-/

namespace EIP712
open DecoderFaithfulness
open DecoderFaithfulness.Scan (Sh)

mutual
  def shapeOfB : TN → Sh → Bool
    | ⟨.Word, [], _⟩, .word _ => true
    | ⟨.Buffer, [], _⟩, .buffer _ _ [] => true
    | ⟨.Tuple, cs, _⟩, .tuple _ ks => !cs.isEmpty && shapeOfLB cs ks
    | ⟨.Array, [l], th⟩, .array _ e => th == zeros 32 && shapeOfLB [l] [e]
    | _, _ => false
  def shapeOfLB : List TN → List Sh → Bool
    | [], [] => true
    | t :: ts, s :: ss => shapeOfB t s && shapeOfLB ts ss
    | _, _ => false
end

mutual
  theorem shapeOfB_sound : ∀ (t : TN) (s : Sh), shapeOfB t s = true → ShapeOf t s
    | ⟨.Word, [], _⟩, .word _, _ => .word
    | ⟨.Buffer, [], _⟩, .buffer _ _ [], _ => .bytes
    | ⟨.Tuple, cs, _⟩, .tuple _ ks, h => by
      simp only [shapeOfB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      exact .tuple h.1 (shapeOfLB_sound cs ks h.2)
    | ⟨.Array, [l], th⟩, .array _ e, h => by
      simp only [shapeOfB, Bool.and_eq_true, beq_iff_eq] at h
      have := shapeOfLB_sound [l] [e] h.2
      cases this with
      | cons hl _ => exact .array h.1 hl
    | ⟨.Word, _ :: _, _⟩, _, h | ⟨.Word, [], _⟩, .buffer .., h
    | ⟨.Word, [], _⟩, .tuple .., h | ⟨.Word, [], _⟩, .array .., h => by simp [shapeOfB] at h
    | ⟨.Buffer, _ :: _, _⟩, _, h | ⟨.Buffer, [], _⟩, .word _, h
    | ⟨.Buffer, [], _⟩, .buffer _ _ (_ :: _), h | ⟨.Buffer, [], _⟩, .tuple .., h
    | ⟨.Buffer, [], _⟩, .array .., h => by simp [shapeOfB] at h
    | ⟨.Tuple, _, _⟩, .word _, h | ⟨.Tuple, _, _⟩, .buffer .., h
    | ⟨.Tuple, _, _⟩, .array .., h => by simp [shapeOfB] at h
    | ⟨.Array, [], _⟩, _, h | ⟨.Array, _ :: _ :: _, _⟩, _, h | ⟨.Array, [_], _⟩, .word _, h
    | ⟨.Array, [_], _⟩, .buffer .., h | ⟨.Array, [_], _⟩, .tuple .., h => by simp [shapeOfB] at h
  theorem shapeOfLB_sound : ∀ (ts : List TN) (ss : List Sh), shapeOfLB ts ss = true →
      ShapeOfL ts ss
    | [], [], _ => .nil
    | t :: ts, s :: ss, h => by
      simp only [shapeOfLB, Bool.and_eq_true] at h
      exact .cons (shapeOfB_sound t s h.1) (shapeOfLB_sound ts ss h.2)
    | [], _ :: _, h | _ :: _, [], h => by simp [shapeOfLB] at h
end

/-- Decides `SignShape`. -/
def signShapeB (root : Sh) (td tm : TN) : Bool :=
  match root with
  | .buffer _ 4 [.tuple _ [.buffer _ 0 [.tuple jD ksD], .buffer _ 0 [.tuple jM ksM],
      .array _ (.tuple _ [.word _, .word _, .word _])]] =>
    shapeOfB td (.tuple jD ksD) && shapeOfB tm (.tuple jM ksM)
  | _ => false

theorem signShapeB_sound {root : Sh} {td tm : TN} (h : signShapeB root td tm = true) :
    SignShape root td tm := by
  unfold signShapeB at h
  split at h
  · rename_i i0 i1 iD jD ksD iM jM ksM iT a b c d
    simp only [Bool.and_eq_true] at h
    exact ⟨i0, i1, iD, jD, ksD, iM, jM, ksM, iT, _, rfl, shapeOfB_sound _ _ h.1,
      shapeOfB_sound _ _ h.2, trivial⟩
  · simp at h

end EIP712
