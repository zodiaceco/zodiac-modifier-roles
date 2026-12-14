import Evaluate.Operand

/-!
# Operators: transcription

Transcribed from `evaluator-next` (commit cad7518b):

* `Engine._compare` → `compare`, `Engine._bitmask` → `bitmask`
* `Units.align`, `Units._price` → `align`, `priceOf`
* `WithinRatio.evaluate` → `withinRatio`
* `WithinAllowance.evaluate` → `withinAllowance`, with `_consume` and
  `_ceilDiv` from the `Allowance` library (`Allowance.consume`,
  `Allowance.ceilDiv`; see `Allowance/Evaluator.lean` for their deviations)
* `Call.execute`, `Call._encode`, `Call._concat` → `callExec`, `encodeCall`
* `Slice._bounds` → `bounds`

Each operator is a function of its operands as read (`Arg`, see
`Operand.lean`), in the order the contract reads and checks them. `none`
is a panic: checked arithmetic (`Panic(0x11)`) that reverts the whole
evaluation.

Deviations:

* Pricing adapters and `Call` targets are the oracles of `Env`: `code`
  (`address.code.length != 0`) and `staticcall` (`none` when it reverts).
* `keccak256` is `Env.keccak`.
* `_consume` is `Allowance.consume` (no `uint128` cast or `uint128` addition;
  both exact on a record that fits, `Allowance.consume_words`).
-/

namespace Evaluate
open DecoderFaithfulness DecoderFaithfulness.Scan

/-! ## Comparisons and `Bitmask` -/

/-- `Engine._compare` over `[left, right]`: `Raw` compares `keccak256` of the
    bytes; `Uint` / `Int` compare the widened words (signed for `Int`, from
    the left operand's interpretation). -/
def compare (E : Env) (op : Op) (l r : Arg) : Status :=
  match l.1.i with
  | .raw =>
    match l.2, r.2 with
    | some x, some y => if E.keccak x = E.keccak y then .ok else .notEqual
    | _, _ => .malformed
  | i =>
    match l.word, r.word with
    | some a, some b =>
      if op = .equal then (if a = b then .ok else .notEqual)
      else if op = .greaterThan then
        (if (if i = .int then toInt b < toInt a else b < a) then .ok else .notGreaterThan)
      else
        (if (if i = .int then toInt a < toInt b else a < b) then .ok else .notLessThan)
    | _, _ => .malformed

/-- Bytewise `v & m == e`. -/
def masked : Bytes → Bytes → Bytes → Bool
  | v :: vs, m :: ms, e :: es => (v.val &&& m.val == e.val) && masked vs ms es
  | _, _, _ => true

/-- `Engine._bitmask` over `[value, mask, expected]`. -/
def bitmask (v m e : Arg) : Status :=
  match v.2, m.2, e.2 with
  | some v, some m, some e =>
    if v.length = 0 ∨ m.length ≠ v.length ∨ e.length ≠ v.length then .malformed
    else if masked v m e then .ok else .bitmaskViolation
  | _, _, _ => .malformed

/-! ## `Units` -/

/-- `abi.encodeCall(IPricing.getPrice, (params))`. -/
def getPriceCall (params : Bytes) : Bytes :=
  natBE 4 0x6b4dd158 ++ word 32 ++ encBytes params

/-- The outcome of the adapter call in `Units._price`. -/
def adapterOutcome (E : Env) (a : Nat) (params : Bytes) : Except Allowance.AdapterFail Nat :=
  if !E.code a then .error .notAContract
  else match E.staticcall a (getPriceCall params) with
    | none => .error .reverted
    | some ret => if ret.length ≠ 32 then .error .invalidResult else .ok (wordVal ret)

/-- The adapter operand pair as the `Allowance` library takes it: a
    `Literal` `address(0)` is unpriced. `none`: an operand failed. -/
def adapterOf (E : Env) (ad pa : Arg) : Option Allowance.Adapter :=
  match ad.addr, pa.2 with
  | some a, some params =>
    if a = 0 ∧ ad.1.src = .literal then some .unpriced
    else some (.returns (adapterOutcome E a params))
  | _, _ => none

/-- `Units._price`. -/
def priceOf (E : Env) (ad pa : Arg) : Except Status Nat :=
  match adapterOf E ad pa with
  | none => .error .malformed
  | some x =>
    match Allowance.price x with
    | .ok p => .ok p
    | .error s => .error (.ofAllowance s)

/-- `Units.align(a, b, us, us.length)`: decimals, then a price for each
    side. `none` is a panic. -/
def align (E : Env) (a b : Nat) (us : List Arg) : Option (Except Status (Nat × Nat)) :=
  if us.length = 0 then some (.ok (a, b)) else
  match (nth us 0).uint, (nth us 1).uint with
  | some da, some db =>
    match Allowance.scaleDecimals a b da db with
    | none => none
    | some (a1, b1) =>
      if us.length = 2 then some (.ok (a1, b1)) else
      match priceOf E (nth us 2) (nth us 3) with
      | .error s => some (.error s)
      | .ok p =>
        match Allowance.mul? a1 p with
        | none => none
        | some a2 =>
          if us.length = 4 then (Allowance.mul? b1 Allowance.ONE).map fun b2 => .ok (a2, b2)
          else
            match priceOf E (nth us 4) (nth us 5) with
            | .error s => some (.error s)
            | .ok q => (Allowance.mul? b1 q).map fun b2 => .ok (a2, b2)
  | _, _ => some (.error .malformed)

/-! ## `WithinRatio` -/

def BPS : Nat := 10000

/-- `WithinRatio.evaluate` over
    `[ref, rel, minRatio, maxRatio | units...]`. -/
def withinRatio (E : Env) (xs : List Arg) : Option Status :=
  match (nth xs 0).uint, (nth xs 1).uint, (nth xs 2).uint, (nth xs 3).uint with
  | some ref, some rel, some minR, some maxR =>
    match align E ref rel (xs.drop 4) with
    | none => none
    | some (.error s) => some s
    | some (.ok (ref', rel')) =>
      if ref' = 0 then some .ratioZeroReference else
      let below : Option Bool :=
        if minR = 0 then some false
        else match Allowance.mul? rel' BPS, Allowance.mul? ref' minR with
          | some x, some y => some (decide (x < y))
          | _, _ => none
      match below with
      | none => none
      | some true => some .ratioBelowMin
      | some false =>
        if maxR = 0 then some .ok
        else match Allowance.mul? rel' BPS, Allowance.mul? ref' maxR with
          | some x, some y => some (if y < x then .ratioAboveMax else .ok)
          | _, _ => none
  | _, _, _, _ => some .malformed

/-! ## `WithinAllowance` -/

/-- `WithinAllowance.evaluate` over `[key, amount | units...]`, on the
    incoming records `c`. On a pass, the updated records. -/
def withinAllowance (E : Env) (xs : List Arg) (c : List Entry) :
    Option (Status × List Entry) :=
  match (nth xs 0).word, (nth xs 1).uint with
  | some key, some amount =>
    match align E amount 1 (xs.drop 2) with
    | none => none
    | some (.error s) => some (s, c)
    | some (.ok (a, d)) =>
      match Allowance.consume E.accrued c key (Allowance.ceilDiv a d) with
      | .ok c' => some (.ok, c')
      | .error .panic => none
      | .error (.status s) => some (.ofAllowance s, c)
      | .error .settleExceeded => some (.allowanceExceeded, c)
  | _, _ => some (.malformed, c)

/-! ## `Call` -/

/-- `Call._concat(tail, data)`: length word, data, zero padding. -/
def concatTail (tail data : Bytes) : Bytes :=
  tail ++ word data.length ++ data ++ zeros ((32 - data.length % 32) % 32)

/-- The argument loop of `Call._encode`: head words and the tail so far.
    `count` is the number of arguments. -/
def encodeArgs (count : Nat) : List Arg → List Nat → Bytes → Option (List Nat × Bytes)
  | [], heads, tail => some (heads, tail)
  | x :: xs, heads, tail =>
    if x.1.i = .raw then
      match x.2 with
      | some buf => encodeArgs count xs (heads ++ [count * 32 + tail.length]) (concatTail tail buf)
      | none => none
    else
      match x.word with
      | some w => encodeArgs count xs (heads ++ [w]) tail
      | none => none

/-- `Call._encode`: the target and the calldata. `none`: an operand failed
    (`Malformed`). -/
def encodeCall (xs : List Arg) : Option (Nat × Bytes) :=
  match (nth xs 0).addr with
  | none => none
  | some to =>
    if xs.length = 2 then (nth xs 1).2.map fun data => (to, data)
    else
      match (nth xs 1).bytes4 with
      | none => none
      | some sel =>
        match encodeArgs (xs.length - 2) (xs.drop 2) [] [] with
        | none => none
        | some (heads, tail) => some (to, sel ++ (heads.flatMap word) ++ tail)

/-- The 32-byte words of `bs`. -/
def words (bs : Bytes) : List Nat :=
  (List.range (bs.length / 32)).map fun i => wordVal ((bs.drop (32 * i)).take 32)

/-- `Call.execute`: the return data as words, or the failure. -/
def callExec (E : Env) (xs : List Arg) : Except Status (List Nat) :=
  match encodeCall xs with
  | none => .error .malformed
  | some (to, data) =>
    if !E.code to then .error .callNotAContract
    else match E.staticcall to data with
      | none => .error .callReverted
      | some ret =>
        if ret.length = 0 ∨ ret.length % 32 ≠ 0 then .error .callInvalidResult
        else .ok (words ret)

/-! ## `Slice` -/

/-- An index counting back from `length` when negative. -/
def fromEnd (length : Nat) (x : Int) : Int := if x < 0 then x + length else x

/-- `Slice._bounds`: `[start, end)` against `length`, negative `Int` indices
    counting back from it. `none`: `Malformed`. The additions cannot
    overflow (`length < 2^40`). -/
def bounds (start : Arg) (fin : Option Arg) (length : Nat) : Option (Nat × Nat) :=
  match start.int, fin.elim (some (length : Int)) Arg.int with
  | some s, some e =>
    if 0 ≤ fromEnd length s ∧ fromEnd length e ≤ length ∧ fromEnd length s ≤ fromEnd length e then
      some ((fromEnd length s).toNat, (fromEnd length e).toNat)
    else none
  | _, _ => none

end Evaluate
