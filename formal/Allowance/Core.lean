/-!
# Allowances, Core side: transcription

Transcribed from `contracts/core/` at `cad7518b`
(`contracts-v3-next`):

* `accrue`: `Accrual.accrue`, the refill at `block.timestamp`. Also what
  `Settlement.accruedAllowance` returns (`accruedAllowance`), the balance
  the Evaluator reads for an allowance it has not touched yet.
* `setAllowance`, `updateAllowance`: `Setup.setAllowance`,
  `Setup.updateAllowance` (settles the balance accrued under the old
  refill and restarts the clock at `block.timestamp`).
* `settleOne`, `settle`: `Settlement._consume` for each consumption record,
  in order (`Settlement._settle`): re-accrue the stored allowance, revert
  `AllowanceExceeded` if `consumed` exceeds it, store the accrued balance
  minus `consumed` and the accrued timestamp.

Deviations:

* Numbers are `Nat`. The word sizes (`uint128` amounts, `uint64` times) are
  hypotheses where they matter: `Allowance.accrue_bounds` shows that no
  checked operation in `accrue` overflows under them, and that its results
  fit the storage words again.
* `uint64(block.timestamp)`: the model takes `now` as given (a block time
  below `2^64`).
* Allowance keys (`bytes32`) are `Nat`; the store is a function from keys.
* `_settle`'s membership update (uses left) and the events are not
  modelled; neither touches allowances.
* `settleOne` writes the whole `State`; the contract writes the
  balance/timestamp word and keeps `period` (the configuration is unchanged
  either way).
* Failures carry no data: `Fail.settleExceeded` is the revert
  `AllowanceExceeded(key)`.
-/

namespace Allowance

structure Config where
  refill : Nat
  maxRefill : Nat
  period : Nat
deriving DecidableEq, Repr

structure State where
  balance : Nat
  timestamp : Nat
deriving DecidableEq, Repr

/-- `Accrual.accrue`. -/
def accrue (c : Config) (s : State) (now : Nat) : State :=
  if c.period = 0 then s
  else if now ≤ s.timestamp then s
  else
    let k := (now - s.timestamp) / c.period
    if k = 0 then s
    else
      let ts := s.timestamp + k * c.period
      if c.maxRefill ≤ s.balance then ⟨s.balance, ts⟩
      else
        ⟨if s.balance + c.refill * k < c.maxRefill then s.balance + c.refill * k
          else c.maxRefill, ts⟩

/-- `type(uint128).max`. -/
def MAX128 : Nat := 2 ^ 128 - 1

/-- `Setup.setAllowance` at block time `now`: `maxRefill = 0` means no cap,
    `timestamp = 0` means `now`. -/
def setAllowance (now balance maxRefill refill period timestamp : Nat) : Config × State :=
  (⟨refill, if maxRefill = 0 then MAX128 else maxRefill, period⟩,
    ⟨balance, if timestamp = 0 then now else timestamp⟩)

/-- `Setup.updateAllowance` at block time `now`: accrue under the old
    configuration, keep that balance (not clamped to the new cap), restart
    the clock at `now` unless the accrued timestamp is later. -/
def updateAllowance (c : Config) (s : State) (now maxRefill refill period : Nat) :
    Config × State :=
  let a := accrue c s now
  (⟨refill, if maxRefill = 0 then MAX128 else maxRefill, period⟩,
    ⟨a.balance, if a.timestamp < now then now else a.timestamp⟩)

/-- One stored allowance. -/
structure Allow where
  cfg : Config
  st : State

/-- Core's `allowances` mapping. -/
abbrev Store := Nat → Allow

def Store.set (σ : Store) (k : Nat) (a : Allow) : Store := fun k' => if k' = k then a else σ k'

/-- `Settlement.accruedAllowance(key)` at block time `now`. -/
def accruedAllowance (σ : Store) (now k : Nat) : State := accrue (σ k).cfg (σ k).st now

/-- A `Consumption` record: `{allowanceKey, balance, consumed}`. -/
structure Entry where
  key : Nat
  balance : Nat
  consumed : Nat
deriving DecidableEq, Repr

/-- Evaluator statuses that concern allowances (`EvaluatorTypes.Status`). -/
inductive Status where
  | notAContract | reverted | invalidResult | zeroPrice | exceeded
deriving DecidableEq, Repr

inductive Fail where
  /-- The Evaluator returned a failing status: Core reverts with
      `ConditionViolation(status)`. -/
  | status (s : Status)
  /-- A checked-arithmetic panic (`Panic(0x11)`): the whole call reverts. -/
  | panic
  /-- Core's `AllowanceExceeded(key)` revert in `Settlement._consume`. -/
  | settleExceeded
deriving DecidableEq, Repr

/-- `Settlement._consume(key, consumed)` at block time `now`. -/
def settleOne (σ : Store) (now : Nat) (e : Entry) : Except Fail Store :=
  let a := accruedAllowance σ now e.key
  if a.balance < e.consumed then .error .settleExceeded
  else .ok (σ.set e.key ⟨(σ e.key).cfg, ⟨a.balance - e.consumed, a.timestamp⟩⟩)

/-- `Settlement._settle`'s allowance loop. -/
def settle (σ : Store) (now : Nat) : List Entry → Except Fail Store
  | [] => .ok σ
  | e :: rest =>
    match settleOne σ now e with
    | .ok σ' => settle σ' now rest
    | .error f => .error f

end Allowance
