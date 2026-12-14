import EIP712.FitCheck

/-!
# Non-vacuity checks for `EIP712`

1. `hashTypedMessage_spec`: all hypotheses hold on a concrete two-struct
   message with a dynamic (`string`) member. `K` is a constant non-zero
   function here (the theorem is for every `K`; the only fact used about it
   is a non-zero `typeHash`, which keeps kernel evaluation cheap).
2. `sign_agree` / `sign_digest`: their hypotheses hold together on a
   concrete permission shape (`Integrity` accepts it, it fits the type
   trees) and a concrete call the scan accepts, and the conditional of
   `sign_digest` holds (the call's `types` build the trees).
-/

set_option maxRecDepth 100000

namespace EIP712.NonVacuity
open DecoderFaithfulness EIP712
open DecoderFaithfulness.Scan (FNode Enc shapesOK build scan)

def K : Bytes → Bytes := fun _ => word 1

def defs : Defs :=
  [("EIP712Domain", [⟨"chainId", .atom (.uint 256)⟩]),
   ("Mail", [⟨"n", .atom (.uint 8)⟩, ⟨"s", .string⟩])]

def thD : Bytes := typeHash K defs "EIP712Domain"
def thM : Bytes := typeHash K defs "Mail"

/-- `TypeNodeFlat[]` as `toAbiTypes` builds it (encodings: `Word` 0,
    `Buffer` 1, `Tuple` 2; a root is its own parent). -/
def types : List TNF :=
  [⟨0, 2, thD⟩, ⟨1, 2, thM⟩, ⟨0, 0, zeros 32⟩, ⟨1, 0, zeros 32⟩, ⟨1, 1, zeros 32⟩]

def td : TN := ⟨.Tuple, [⟨.Word, [], zeros 32⟩], thD⟩
def tm : TN := ⟨.Tuple, [⟨.Word, [], zeros 32⟩, ⟨.Buffer, [], zeros 32⟩], thM⟩

def dv : V := .list [.atom (word 1)]
def mv : V := .list [.atom (word 42), .dyn [⟨104, by decide⟩, ⟨105, by decide⟩]]

theorem h0 : toTree types (types.length + 1) 0 = some td := rfl
theorem h1 : toTree types (types.length + 1) 1 = some tm := rfl

theorem thD_ne : typeHash K defs "EIP712Domain" ≠ zeros 32 := by decide +kernel
theorem thM_ne : typeHash K defs "Mail" ≠ zeros 32 := by decide +kernel

theorem hl0 : Lay K defs (.struct "EIP712Domain") td :=
  .struct (by decide) (.cons .atom .nil) (by simp) thD_ne

theorem hl1 : Lay K defs (.struct "Mail") tm :=
  .struct (by decide) (.cons .atom (.cons .string .nil)) (by simp) thM_ne

theorem hdv : HasTy defs (.struct "EIP712Domain") dv :=
  .struct (by decide) (.cons (.atom ⟨by decide +kernel, by decide +kernel⟩) .nil)

theorem hmv : HasTy defs (.struct "Mail") mv :=
  .struct (by decide) (.cons (.atom ⟨by decide +kernel, by decide +kernel⟩) (.cons .string .nil))

/-- 1. All hypotheses of `hashTypedMessage_spec` hold. -/
example : hashTypedMessage K (enc (abiOf defs (.struct "EIP712Domain") dv))
    (enc (abiOf defs (.struct "Mail") mv)) types = some (digest K defs "Mail" dv mv) :=
  hashTypedMessage_spec K defs "Mail" types dv mv td tm h0 hl0 h1 hl1 hdv hmv
    (by decide +kernel) (by decide +kernel)

/-! ## 2. The hypotheses of `sign_agree` hold together -/

/-- The permission's shape, flat as `Evaluator.pack` takes it: the calldata
    root, its parameters, `domain` / `message` as nested calldata with their
    members, `types` as an array of three-word tuples. -/
def shapes : Array FNode := #[
  ⟨.buffer, 0, 4⟩, ⟨.tuple, 0, 0⟩,
  ⟨.buffer, 1, 0⟩, ⟨.buffer, 1, 0⟩, ⟨.array, 1, 0⟩,
  ⟨.tuple, 2, 0⟩, ⟨.tuple, 3, 0⟩, ⟨.tuple, 4, 0⟩,
  ⟨.word, 5, 0⟩, ⟨.word, 6, 0⟩, ⟨.buffer, 6, 0⟩,
  ⟨.word, 7, 0⟩, ⟨.word, 7, 0⟩, ⟨.word, 7, 0⟩]

theorem shapes_ok : shapesOK shapes := by decide +kernel

theorem shapes_fit : signShapeB (build shapes 0) td tm = true := by decide +kernel

/-- The call: `domain = (1)`, `message = (42, "hi")`, `types` as above. -/
def ds : List Val := [.word (word 1)]
def ms : List Val := [.word (word 42), .bytes [⟨104, by decide⟩, ⟨105, by decide⟩]]
def tnfVal (n : TNF) : Val := .tuple [.word (word n.parent), .word (word n.encoding), .word n.typeHash]
def ts : List Val := types.map tnfVal

def calldata : Bytes := signCall (zeros 4) ds ms ts

/-- The scan accepts the call (`strict_reading`, completeness half: the
    call is the content of a value the shape describes). -/
theorem scan_ok : (scan calldata (build shapes 0)).1 = true := by
  obtain ⟨i0, i1, iD, jD, ksD, iM, jM, ksM, iT, eT, hroot, hsd, hsm, he⟩ :=
    signShapeB_sound shapes_fit
  refine (Scan.strict_reading shapes shapes_ok calldata (by decide +kernel)).mpr
    ⟨.call (zeros 4) [.call [] ds, .call [] ms, .array ts], ?_, rfl⟩
  rw [hroot]
  simp only [td] at hsd
  simp only [tm] at hsm
  rcases hsd with _ | _ | ⟨_, hD⟩ | _
  rcases hD with _ | ⟨hD1, hD2⟩
  cases hD2
  cases hD1
  rcases hsm with _ | _ | ⟨_, hM⟩ | _
  rcases hM with _ | ⟨hM1, hM2⟩
  rcases hM2 with _ | ⟨hM2, hM3⟩
  cases hM3
  cases hM1
  cases hM2
  unfold TypesElem at he
  split at he
  · simp [Scan.Desc, Scan.DescL, Scan.DescAll, ds, ms, ts, types, tnfVal, zeros, word, natBE,
      thD, thM, typeHash, K]
  · exact absurd he id

theorem types_eq : typesOf ts = types := by decide +kernel

/-- `sign_digest` applies, and its conditional holds: the library signs the
    EIP-712 digest of the values Roles' slots read. -/
example : ∃ sel ds' ms' ts', calldata = signCall sel ds' ms' ts' ∧
      Scan.ReadsB calldata (scan calldata (build shapes 0)).2 (build shapes 0)
        (.call sel [.call [] ds', .call [] ms', .array ts']) ∧
      (toTree (typesOf ts') ((typesOf ts').length + 1) 0 = some td →
        toTree (typesOf ts') ((typesOf ts').length + 1) 1 = some tm →
        fallbackDigest K calldata =
          some (digest K defs "Mail" (toV (.tuple ds')) (toV (.tuple ms')))) :=
  sign_digest K defs "Mail" shapes shapes_ok (signShapeB_sound shapes_fit) calldata
    (by decide +kernel) scan_ok hl0 hl1

end EIP712.NonVacuity
