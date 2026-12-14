import MultiSend
import EndToEnd
import EndToEnd.Keccak

/-!
# Differential-testing driver for `MultiSend` and `EndToEnd`

Reads one query per line from stdin and prints one answer per line. Used by
`test/formal/multisend-lean.spec.ts`, `test/formal/core-lean.spec.ts` and
`test/formal/roletx-lean.spec.ts`. Numbers are decimal, bytes `0x`-hex.

- `kk <hex>`: keccak256 (checks the executable `K` against viem).
- `uw <hex>`: `MultiSendUnwrapper.unwrap(_, 0, data, DelegateCall)`.
- `ms <self> <hex>`: what `MultiSend.multiSend` executes on the calldata, a
  zero destination going to `self`.
- `ck <ms> <to> <value> <op> <hex>`: `MultiSend.checks` with
  `MultiSendUnwrapper` registered for `ms` and `multiSend(bytes)`.
- `ex <ms> <spec> <membership> <allows> <now> <to> <value> <op> <hex>`: one
  execution through Roles with `MockScriptedEvaluator` (see `runExec`).
- `rt <chainId> <self> <to> <value> <op> <roleKey> <module> <salt> <deadline> <hex>`:
  type hash, struct hash and digest of a `RoleTx`.
- `rl <chainId> <self> <now> <signer> <isModule> <consumed> <member> <to> <value> <op> <roleKey> <module> <salt> <deadline> <hex>`:
  a relayed execution (`EndToEnd.relay`, then membership and `authorize`).
-/

open MultiSend EndToEnd

def K : Bytes → Bytes := EndToEnd.Keccak.keccak256

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHex (s : String) : Bytes :=
  let s := if s.startsWith "0x" then String.ofList (s.toList.drop 2) else s
  let rec go : List Char → Bytes
    | a :: b :: rest => ⟨(hexVal a * 16 + hexVal b) % 256, Nat.mod_lt _ (by decide)⟩ :: go rest
    | _ => []
  go s.toList

def hexOf (bs : Bytes) : String :=
  let d := "0123456789abcdef".toList
  "0x" ++ String.ofList (bs.flatMap fun b => [d.getD (b.val / 16) '0', d.getD (b.val % 16) '0'])

def fmtEntries (es : List Entry) : String :=
  if es.isEmpty then "-" else
  ";".intercalate (es.map fun e => s!"{e.op}:{e.to}:{e.value}:{hexOf e.data}")

/-! ## MultiSend -/

def runUnwrap (hex : String) : String :=
  match unwrap (parseHex hex) 0 1 with
  | none => "revert"
  | some us => ";".intercalate (us.map fun u => s!"{u.op}:{u.to}:{u.value}:{u.loc}:{u.size}")

/-- What `MultiSend.multiSend` executes on the calldata `data` (the Solidity
    ABI decoder hands it `data[4 + o + 32 : + L]`): `revert`, `decode` (the
    decoder would revert), `junk` (the loop read memory past the batch: the
    result depends on it), or `op:to:value:data` per call. -/
def runMultiSend (self : Nat) (data : Bytes) : String :=
  let o := load data 4
  if (data ++ zeros 4).take 4 ≠ selMultiSend then "decode" else
  if data.length < 36 ∨ data.length < 4 + o + 32 then "decode" else
  let L := load data (4 + o)
  if data.length < 4 + o + 32 + L then "decode" else
  let tx := (data.drop (4 + o + 32)).take L
  -- the loop's header reads, without the data: does any read pass the batch?
  let mem0 := word L ++ tx
  let rec past : Nat → Nat → Bool
    | 0, _ => false
    | f + 1, i =>
      if ¬ i < L then false
      else
        let op := mload mem0 i / 2 ^ 248
        let dl := mload mem0 (i + 53)
        if i + 85 > 32 + L then true
        else if ¬ (op = 0 ∨ op = 1) then false
        else if i + 85 + dl > 32 + L then true
        else past f ((i + (85 + dl)) % 2 ^ 256)
  if past (tx.length + 2) 32 then "junk" else
  let run (junk : Bytes) := execLoop self (word L ++ tx ++ junk) L (tx.length + 2) 32
  let fmt (r : Option (List Entry)) : String :=
    match r with
    | none => "revert"
    | some es => fmtEntries es
  let a := fmt (run (List.replicate 4096 0))
  let b := fmt (run (List.replicate 4096 0xff))
  if a == b then a else "junk"

/-- The registry of the tests: `MultiSendUnwrapper` for `ms` and
    `multiSend(bytes)`. -/
def msReg (ms : Nat) : Nat → Nat → Option Unwrapper := fun to s =>
  if to = ms ∧ s = selector selMultiSend then some multiSendUnwrapper else none

def runChecks (ms to value op : Nat) (data : Bytes) : String :=
  match checks (msReg ms) to value data op with
  | none => "revert"
  | some (.single _) => "single"
  | some (.batch es) => fmtEntries es

/-! ## Core with `MockScriptedEvaluator` -/

/-- `MockScriptedEvaluator.evaluate` with `scripted = true`: status
    `data[4]` if it is `0xF0` or more; else the consumptions so far, a
    record of the transaction (key `keccak256(abi.encode(to, value,
    keccak256(data), operation))`, nothing consumed), and with six bytes
    or more a charge of `data[5] / 3` to allowance `1 + data[5] % 3`. With
    `scripted = false`, only the record. -/
def mockEval (scripted : Bool) : Evaluator := fun _ e cons =>
  let rec_ : Consumption :=
    ⟨wordVal (K (word e.to ++ word e.value ++ K e.data ++ word e.op)), 0, 0⟩
  let d4 := (e.data.getD 4 0).val
  if scripted ∧ e.data.length ≥ 5 ∧ d4 ≥ 0xF0 then some (d4, [])
  else
    let d5 := (e.data.getD 5 0).val
    let ch : List Consumption :=
      if scripted ∧ e.data.length ≥ 6 then [⟨1 + d5 % 3, 0, d5 / 3⟩] else []
    some (0, cons ++ [rec_] ++ ch)

/-- A role from `spec`: `,`-separated, in the order the owner set them:
    `T.<to>.<opt>` (`allowTarget`), `S.<to>` (`scopeTarget`),
    `F.<to>.<sel>.<opt>` (`allowFunction`), `G.<sel>`
    (`allowFunctionGlobally`). The pointer half of a `scopeConfig` is `1`. -/
def parseRole (spec : String) : Role :=
  let upd (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun x => if x = k then v else f x
  (spec.splitOn ",").foldl (init := ⟨fun _ => 0, fun _ => 0⟩) fun r e =>
    match e.splitOn "." with
    | ["T", to, opt] =>
      ⟨upd r.clearance to.toNat! 1, upd r.scope (targetKey to.toNat!) (opt.toNat! * 2 ^ 160 + 1)⟩
    | ["S", to] => ⟨upd r.clearance to.toNat! 2, r.scope⟩
    | ["F", to, sel, opt] =>
      ⟨r.clearance, upd r.scope (fnKey to.toNat! sel.toNat!) (opt.toNat! * 2 ^ 160 + 1)⟩
    | ["G", sel] => ⟨r.clearance, upd r.scope (globalKey sel.toNat!) 1⟩
    | _ => r

/-- Allowances `1..3` from `bal:maxRefill:refill:period:timestamp`, `.`-separated;
    every other key is unset. -/
def parseAllows (spec : String) : Nat → Allow :=
  let as := (spec.splitOn ".").map fun a =>
    match (a.splitOn ":").map String.toNat! with
    | [b, mx, rf, p, ts] => (⟨rf, mx, p, b, ts⟩ : Allow)
    | _ => ⟨0, 0, 0, 0, 0⟩
  fun k => if 1 ≤ k ∧ k ≤ 3 then as.getD (k - 1) ⟨0, 0, 0, 0, 0⟩ else ⟨0, 0, 0, 0, 0⟩

/-- The `ConsumeAllowance(key, consumed, updatedBalance)` events of a
    settlement that succeeds. -/
def events (acc : Accrue) (st : Nat → Allow) : List Consumption → List String
  | [] => []
  | c :: cs =>
    match consume acc st c with
    | none => []
    | some st' => s!"{c.key}:{c.consumed}:{(st' c.key).balance}" :: events acc st' cs

/-- One `execTransactionFromModule(to, value, data, op)` by a module with
    membership `m` (start `0`, end never; its default role) on a Roles
    Modifier whose role is `spec`, with `MultiSendUnwrapper` registered for
    `ms`, `MockScriptedEvaluator`, allowances `1..3` as in `allows`, at
    block time `now`. The avatar is `TestAvatar`; every target other than `ms`
    is a `MockRecorder`, which accepts every call.

    `revert`, `fail` (the avatar's call failed: nothing settles), or `ok`
    with the events, the membership and the allowances (`balance:timestamp`)
    after. -/
def runExec (ms : Nat) (spec : String) (m : Nat) (st : Nat → Allow) (now : Nat) (to value op : Nat)
    (data : Bytes) : String :=
  if m = 0 then "revert" else   -- NoMembership
  match authorize (msReg ms) (parseRole spec) (mockEval true) to value data op with
  | none => "revert"
  | some cons =>
    -- the avatar's call: MultiSend succeeds only delegatecalled with a batch
    let avatarOk : Bool := to != ms || (op == 1 && (unwrap data value op).isSome)
    if !avatarOk then "fail" else
    match settleAll (accrue now) st cons with
    | none => "revert"
    | some st' =>
      let evs := events (accrue now) st cons
      let evs := if evs.isEmpty then "-" else ";".intercalate evs
      let show_ (k : Nat) := s!"{(st' k).balance}:{(st' k).timestamp}"
      s!"ok {evs} {settleMembership m} {show_ 1}.{show_ 2}.{show_ 3}"

/-! ## RoleTx -/

def parseRoleTx (to value op roleKey module salt deadline hex : String) : RoleTx :=
  ⟨to.toNat!, value.toNat!, parseHex hex, op.toNat!, roleKey.toNat!, module.toNat!, salt.toNat!,
    deadline.toNat!⟩

def runRelay (chainId self now signer isModule consumed member : Nat) (r : RoleTx) : String :=
  let cs : Consumed := fun _ _ => consumed = 1
  match relay K chainId self now (fun s => s = signer ∧ isModule = 1) cs r signer with
  | none => "revert"
  | some (_, x) =>
    -- `_authenticate(roleKey)`: the module must hold the role
    if member = 0 ∨ x.roleKey = 0 then "revert" else
    -- `_authorize`: the test's roles allow `to` as a target, with both
    -- options, no unwrapper, the recording evaluator
    let role : Role := ⟨fun t => if t = x.to then 1 else 0,
      fun k => if k = targetKey x.to then 3 * 2 ^ 160 + 1 else 0⟩
    match authorize (fun _ _ => none) role (mockEval false) x.to x.value x.data x.op with
    | none => "revert"
    | some _ => s!"ok {x.to}:{x.value}:{hexOf x.data}:{x.op}:{x.roleKey}:{x.module}"

def runLine (line : String) : String :=
  match (line.trimAscii.toString.splitOn " ").filter (· ≠ "") with
  | ["kk", hex] => hexOf (K (parseHex hex))
  | ["uw", hex] => runUnwrap hex
  | ["ms", self, hex] => runMultiSend self.toNat! (parseHex hex)
  | ["ck", ms, to, value, op, hex] => runChecks ms.toNat! to.toNat! value.toNat! op.toNat! (parseHex hex)
  | ["ex", ms, spec, m, allows, now, to, value, op, hex] =>
    runExec ms.toNat! spec m.toNat! (parseAllows allows) now.toNat! to.toNat! value.toNat!
      op.toNat! (parseHex hex)
  | ["rt", c, self, to, value, op, rk, mod, salt, dl, hex] =>
    let r := parseRoleTx to value op rk mod salt dl hex
    s!"{hexOf (K roleTxType)} {hexOf (structHash K r)} {hexOf (digest K c.toNat! self.toNat! r)}"
  | ["rl", c, self, now, signer, isM, cons, member, to, value, op, rk, mod, salt, dl, hex] =>
    runRelay c.toNat! self.toNat! now.toNat! signer.toNat! isM.toNat! cons.toNat! member.toNat!
      (parseRoleTx to value op rk mod salt dl hex)
  | _ => "bad-input"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (runLine line)
    stdout.flush
