import MultiSend.Core

/-!
# Non-vacuity of `unwrap_exec` and `checks_exec`

A concrete `multiSend(bytes)` calldata with a two-entry batch (a call with
4 bytes of calldata, then a delegatecall with none) that
`MultiSendUnwrapper.unwrap` accepts. So the hypothesis `h` of `unwrap_parse`
/ `unwrap_exec` holds on a non-trivial input, and the conclusion of
`unwrap_exec` is instantiated on it; likewise `checks_total` and
`checks_exec` with the unwrapper registered for the batch's target. Checked by the kernel (`decide`), no
`native_decide`.
-/

set_option maxRecDepth 100000

namespace MultiSend.NonVacuity
open MultiSend

def b (n : Nat) : Byte := ⟨n % 256, Nat.mod_lt _ (by decide +kernel)⟩

/-- `encodePacked(uint8 op, address to, uint256 value, uint256 len, bytes d)`. -/
def entry (op to value : Nat) (d : Bytes) : Bytes :=
  [b op] ++ natBE 20 to ++ word value ++ word d.length ++ d

def batch : Bytes :=
  entry 0 0xAAAA 7 [b 0xde, b 0xad, b 0xbe, b 0xef] ++ entry 1 0xBBBB 0 []

/-- The calldata: selector, offset `0x20`, length, batch, zero padding. -/
def data : Bytes :=
  selMultiSend ++ word 32 ++ word batch.length ++ batch ++
    zeros (ceil32 batch.length - batch.length)

def us : List Unwrapped :=
  [⟨0, 0xAAAA, 7, 68 + 85, 4⟩, ⟨1, 0xBBBB, 0, 68 + 85 + 4 + 85, 0⟩]

theorem batch_len : batch.length = 174 := by decide +kernel

theorem unwrap_ok : unwrap data 0 1 = some us := by decide +kernel

/-- `unwrap_exec` on this calldata: MultiSend executes the two entries. -/
example (self : Nat) (junk : Bytes) :
    let tx := (data.drop 68).take (load data 36)
    let mem := word tx.length ++ tx ++ junk
    execLoop self mem (mload mem 0) (us.length + 1) 32 = some (us.map (Unwrapped.view data)) :=
  unwrap_exec self data junk 0 1 us unwrap_ok (by decide +kernel)

/-- The entries Roles checks are the intended ones (not degenerate). -/
example : us.map (Unwrapped.view data) =
    [⟨0, 0xAAAA, 7, [b 0xde, b 0xad, b 0xbe, b 0xef]⟩, ⟨1, 0xBBBB, 0, []⟩] := by decide +kernel

/-- Core checks the two entries (`checks_total`), and they are what
    MultiSend executes (`checks_exec`). -/
def reg : Nat → Nat → Option Unwrapper := fun to s =>
  if to = 0xCCCC ∧ s = selector selMultiSend then some multiSendUnwrapper else none

theorem sel_ok : selector data = selector selMultiSend := by decide +kernel

theorem reg_ok : reg 0xCCCC (selector data) = some multiSendUnwrapper := by
  unfold reg; rw [sel_ok, ite_eq_left ⟨rfl, rfl⟩]

theorem checks_ok : checks reg 0xCCCC 0 data 1 = some (.batch (us.map (Unwrapped.view data))) :=
  checks_total reg_ok unwrap_ok

example (self : Nat) (junk : Bytes) :
    let tx := (data.drop 68).take (load data 36)
    let mem := word tx.length ++ tx ++ junk
    execLoop self mem (mload mem 0) ((us.map (Unwrapped.view data)).length + 1) 32 =
      some (us.map (Unwrapped.view data)) :=
  checks_exec reg_ok checks_ok (by decide +kernel)

/-- Three bytes of the selector are one call, not a batch. -/
example : checks reg 0xCCCC 0 (selMultiSend.take 3) 1 =
    some (.single ⟨1, 0xCCCC, 0, selMultiSend.take 3⟩) := checks_short _ _ _ _ _ (by decide)

/-- A mutated batch (operation `2`) is rejected. -/
example : unwrap (data.set 68 (b 2)) 0 1 = none := by decide +kernel

end MultiSend.NonVacuity
