import EndToEnd.Authorize
import EndToEnd.Settle
import EndToEnd.RoleTx
import MultiSend.NonVacuity

/-!
# Non-vacuity of the `EndToEnd` theorems

Concrete inputs on which the hypotheses hold, checked by the kernel
(`decide +kernel`, no `native_decide`):
- `executed_authorized`: the two-entry batch of `MultiSend.NonVacuity`, sent
  to MultiSend under a role that allows both targets, passes `authorize`
  with an evaluator that charges each transaction; the registry holds only
  `MultiSendUnwrapper`.
- `settle_spec`: two consumptions for the same allowance, which has refilled
  for two periods, settle to the accrued balance minus both.
- `relay_ok`, `run_once`: a relay that is accepted, and its replay, refused.
- `digest_binds`: a valid `RoleTx`.
-/

set_option maxRecDepth 100000

namespace EndToEnd.NonVacuity
open MultiSend EndToEnd

/-! ## A batch through `authorize` -/

def reg : Nat → Nat → Option Unwrapper := MultiSend.NonVacuity.reg

theorem reg_only (t s : Nat) (uw : Unwrapper) (h : reg t s = some uw) : uw = multiSendUnwrapper := by
  unfold reg MultiSend.NonVacuity.reg at h
  split at h
  · exact (Option.some.inj h).symm
  · simp at h

/-- Both targets allowed as targets, with both options. -/
def role : Role :=
  ⟨fun t => if t = 0xAAAA ∨ t = 0xBBBB then 1 else 0,
   fun k => if k = targetKey 0xAAAA ∨ k = targetKey 0xBBBB then 3 * 2 ^ 160 + 1 else 0⟩

/-- Charges allowance `7` by the transaction's value plus one. -/
def ev : Evaluator := fun _ e cons => some (0, cons ++ [⟨7, 0, e.value + 1⟩])

theorem authorize_ok :
    authorize reg role ev 0xCCCC 0 MultiSend.NonVacuity.data 1 = some [⟨7, 0, 8⟩, ⟨7, 0, 1⟩] := by
  decide +kernel

example (self : Nat) (junk : Bytes) := executed_authorized (self := self) (junk := junk) reg_only authorize_ok (by decide +kernel)

/-! ## Settlement -/

/-- Balance `10`, refill `5` per `100` seconds up to `100`, last accrued at `0`. -/
def st : Nat → Allow := fun k => if k = 7 then ⟨5, 100, 100, 10, 0⟩ else ⟨0, 0, 0, 0, 0⟩

/-- At time `250`, two periods have elapsed: `20` accrued, `8 + 1` consumed. -/
theorem settle_ok : (settleAll (accrue 250) st [⟨7, 0, 8⟩, ⟨7, 0, 1⟩]).map (· 7) =
    some ⟨5, 100, 100, 11, 200⟩ := by decide +kernel

/-- Over the accrued balance, settlement reverts. -/
example : settleAll (accrue 250) st [⟨7, 0, 15⟩, ⟨7, 0, 6⟩] = none := by decide +kernel

/-! ## A relay -/

def b (n : Nat) : Byte := ⟨n % 256, Nat.mod_lt _ (by decide +kernel)⟩

/-- A stand-in for keccak256 with 32-byte output. -/
def K (x : Bytes) : Bytes := (x.reverse ++ zeros 32).take 32

def r0 : RoleTx := ⟨0xAAAA, 1, [b 0xde, b 0xad, b 0xbe, b 0xef], 0, 1, 0x1111, 5, 1000⟩

theorem r0_valid : r0.Valid := by unfold RoleTx.Valid r0; decide +kernel

def isM : Nat → Bool := fun m => m = 0x1111

theorem relay_accepted :
    (relay K 1 0x2222 999 isM (fun _ _ => false) r0 0x1111).map (·.2) =
      some ⟨0xAAAA, 1, [b 0xde, b 0xad, b 0xbe, b 0xef], 0, 1, 0x1111⟩ := by decide +kernel

/-- Relayed twice, it executes once. -/
example : run K 1 0x2222 (fun _ _ => false) [.relay 999 isM r0 0x1111, .relay 999 isM r0 0x1111] =
    [(0x1111, r0)] := by decide +kernel

/-- After the deadline, refused. -/
example : relay K 1 0x2222 1001 isM (fun _ _ => false) r0 0x1111 = none := by decide +kernel

end EndToEnd.NonVacuity
