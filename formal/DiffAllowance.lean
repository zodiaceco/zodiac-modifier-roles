import Allowance.Evaluator

/-!
# `allowance-model`: differential-testing driver for `Allowance`

Reads one query per line from stdin and prints one answer line.

Spends: `p.<amount>` (plain), `d.<amount>.<di>.<db>` (decimals),
`x.<amount>.<di>.<db>.<adapter>` (priced), with `<adapter>` one of `u`
(`Literal` `address(0)`, unpriced), `n` (not a contract), `r` (reverted),
`i` (invalid result) or the returned word in decimal.

Failures print as `status:<n>` (the `Status` enum value), `panic`, or
`exceeded` (Core's `AllowanceExceeded` revert).

* `wa <accrued> <list> <key> <spend>`: `WithinAllowance.evaluate` on the
  incoming list. `<accrued>` is `key:balance,...` (what `accruedAllowance`
  returns; others `0`) or `-`; `<list>` is `key.balance.consumed,...` or
  `-`. Prints `ok:<list>` or the failure.
* `ex <allowances> <step>...`: Core with allowances
  `key:refill:maxRefill:period:balance:timestamp,...` (others all zero).
  Steps, each printed in order, separated by spaces:
  - `e/<now>/<path>`: an execution through Roles; `<path>` is
    `key@spend,...` or `-`. Prints `ok:<states>` or the failure.
  - `f/<now>/<list>`: an execution whose Evaluator returned `<list>`
    (`key.balance.consumed,...` or `-`): Core settles it.
  - `u/<now>/<key>/<maxRefill>/<refill>/<period>`: `updateAllowance`.
  - `a/<now>/<key>`: `accruedAllowance` (`<balance>:<timestamp>`).
  `<states>` lists `key:balance:timestamp` for the configured keys, `,`
  separated.
-/

open Allowance

def statusCode : Status → Nat
  | .notAContract => 12 | .reverted => 13 | .invalidResult => 14 | .zeroPrice => 15
  | .exceeded => 16

def showFail : Fail → String
  | .status s => s!"status:{statusCode s}"
  | .panic => "panic"
  | .settleExceeded => "exceeded"

def parseAdapter (s : String) : Adapter :=
  match s with
  | "u" => .unpriced
  | "n" => .returns (.error .notAContract)
  | "r" => .returns (.error .reverted)
  | "i" => .returns (.error .invalidResult)
  | w => .returns (.ok w.toNat!)

def parseSpend (s : String) : Option Spend :=
  match s.splitOn "." with
  | ["p", a] => some ⟨a.toNat!, .plain⟩
  | ["d", a, di, db] => some ⟨a.toNat!, .decimals di.toNat! db.toNat!⟩
  | ["x", a, di, db, ad] => some ⟨a.toNat!, .priced di.toNat! db.toNat! (parseAdapter ad)⟩
  | _ => none

def parseList (s : String) : List Entry :=
  if s == "-" then [] else
  (s.splitOn ",").filterMap fun e =>
    match e.splitOn "." with
    | [k, b, c] => some ⟨k.toNat!, b.toNat!, c.toNat!⟩
    | _ => none

def showList (L : List Entry) : String :=
  ",".intercalate (L.map fun e => s!"{e.key}.{e.balance}.{e.consumed}")

def parseAccrued (s : String) : Nat → Nat :=
  let kvs : List (Nat × Nat) :=
    if s == "-" then [] else
    (s.splitOn ",").filterMap fun kv =>
      match kv.splitOn ":" with
      | [k, b] => some (k.toNat!, b.toNat!)
      | _ => none
  fun k => match kvs.find? (·.1 == k) with
    | some (_, b) => b
    | none => 0

def runWa (acc list key spend : String) : String :=
  match parseSpend spend with
  | none => "bad-input"
  | some sp =>
    match withinAllowance (parseAccrued acc) (parseList list) key.toNat! sp with
    | .ok L => s!"ok:{showList L}"
    | .error f => showFail f

def zeroAllow : Allow := ⟨⟨0, 0, 0⟩, ⟨0, 0⟩⟩

def parsePath (s : String) : Option (List (Nat × Spend)) :=
  if s == "-" then some [] else
  (s.splitOn ",").mapM fun x =>
    match x.splitOn "@" with
    | [k, sp] => (parseSpend sp).map (k.toNat!, ·)
    | _ => none

def runEx (allowances : String) (steps : List String) : String :=
  let init : List (Nat × Allow) :=
    if allowances == "-" then [] else
    (allowances.splitOn ",").filterMap fun a =>
      match a.splitOn ":" with
      | [k, r, m, p, b, t] =>
        some (k.toNat!, ⟨⟨r.toNat!, m.toNat!, p.toNat!⟩, ⟨b.toNat!, t.toNat!⟩⟩)
      | _ => none
  let keys := init.map (·.1)
  let σ0 : Store := fun k => match init.find? (·.1 == k) with
    | some (_, a) => a
    | none => zeroAllow
  let states (σ : Store) : String :=
    ",".intercalate (keys.map fun k => s!"{k}:{(σ k).st.balance}:{(σ k).st.timestamp}")
  let step := fun (acc : Store × List String) (t : String) =>
    let (σ, out) := acc
    match t.splitOn "/" with
    | ["e", now, path] =>
      match parsePath path with
      | none => (σ, out ++ ["bad-input"])
      | some P =>
        match exec σ now.toNat! P with
        | .ok σ' => (σ', out ++ [s!"ok:{states σ'}"])
        | .error f => (σ, out ++ [showFail f])
    | ["f", now, list] =>
      match settle σ now.toNat! (parseList list) with
      | .ok σ' => (σ', out ++ [s!"ok:{states σ'}"])
      | .error f => (σ, out ++ [showFail f])
    | ["u", now, k, m, r, p] =>
      let k := k.toNat!
      let (c', s') := updateAllowance (σ k).cfg (σ k).st now.toNat! m.toNat! r.toNat! p.toNat!
      let σ' := σ.set k ⟨c', s'⟩
      (σ', out ++ [s!"ok:{states σ'}"])
    | ["a", now, k] =>
      let a := accruedAllowance σ now.toNat! k.toNat!
      (σ, out ++ [s!"{a.balance}:{a.timestamp}"])
    | _ => (σ, out ++ ["bad-input"])
  let (_, out) := steps.foldl step (σ0, [])
  " ".intercalate out

def runLine (line : String) : String :=
  match (line.splitOn " ").filter (· ≠ "") with
  | ["wa", acc, list, key, spend] => runWa acc list key spend
  | "ex" :: allowances :: steps => runEx allowances steps
  | _ => "bad-input"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := (line.splitOn "\n").headD ""
  stdout.putStrLn (runLine line)
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
