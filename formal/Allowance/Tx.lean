import Allowance.Evaluator

/-!
# Allowances: one allowance, transaction by transaction

A summary of what an execution does to one allowance, proven equal to the
transcription (`Allowance.exec_single`, `Allowance.exec_ok`):

* `consumeSeq`: the spends on the allowance, in order, against the balance
  accrued at the first one; each fails `AllowanceExceeded` unless it fits
  what is left.
* `tx`: an execution whose passing path makes these spends at block time
  `now`. Without spends it does not touch the allowance. Otherwise the
  allowance stores the accrued balance minus what was consumed, and the
  accrued timestamp. A failure stores nothing.
* `run`: executions in order; failing ones revert.
-/

namespace Allowance

/-- The spends on one allowance with balance `bal`, `used` so far. -/
def consumeSeq (bal : Nat) : Nat → List Spend → Except Fail Nat
  | used, [] => .ok used
  | used, sp :: rest =>
    match charge sp with
    | .error e => .error e
    | .ok a => if bal - used < a then .error (.status .exceeded) else consumeSeq bal (used + a) rest

/-- An execution that makes the spends `sps` on this allowance at `now`. -/
def tx (c : Config) (s : State) (now : Nat) : List Spend → Except Fail State
  | [] => .ok s
  | sps@(_ :: _) =>
    let a := accrue c s now
    match consumeSeq a.balance 0 sps with
    | .ok used => .ok ⟨a.balance - used, a.timestamp⟩
    | .error e => .error e

/-- Executions in order; a failing one reverts. Returns the final state
    and the spends of the executions that went through. -/
def run (c : Config) : State → List (Nat × List Spend) → State × List Spend
  | s, [] => (s, [])
  | s, (now, sps) :: rest =>
    match tx c s now sps with
    | .ok s' => let r := run c s' rest; (r.1, sps ++ r.2)
    | .error _ => run c s rest

end Allowance
