import Access.State
import EndToEnd.Keccak

/-!
# Differential-testing driver for `Access`

Keeps one `Access.World` and applies top-level calls to it with
`Access.stepAct`, the transcription the theorems are about. Used by
`test/formal/access-lean.spec.ts`, which sends the same calls to a deployed
`Roles` and compares the storage. One query per line, one answer per line;
numbers decimal, bytes `0x`-hex.

- `init <owner> <avatar> <target> <evaluator> <unwrapper> <n> <addr>*`: a
  world as the constructor leaves it (`setUp`), with code at the `n`
  addresses (contracts the test deployed) and at `evaluator`;
  `unwrapper` is the address of `MultiSendUnwrapper` (unwrappers at other
  addresses revert). Answers `ok`.
- `act <now> <chainId> <self> <act>`: one top-level call (grammar below).
  Answers `ok <labels>` or `revert`.
- `q <what> <args>`: storage: `owner`, `avatar`, `target`, `evaluator`,
  `mod <a>` (`modules[a]`), `mem <r> <m>`, `clr <r> <t>`, `sc <r> <key>`,
  `alw <k>` (`refill maxRefill period balance timestamp`), `unw <key>`,
  `def <m>`, `cons <m> <hash>` (`0`/`1`), `code <a>` (hex), `ptr <buf>`
  (`ptrOf` of a buffer), `init` (`0`/`1`).

An act is `<sender> <call>`, and for the executions `<n> <act>* <ok>` after
the call: the calls made during the avatar's call and whether it succeeds.
Calls: `own o`, `ava a`, `tgt t`, `en m`, `dis p m`, `inv h`, `sev e`,
`gr m r start end uses`, `rv m r`, `rn r`, `as m nr r* nb b*`, `dr m r`,
`at r t buf opt`, `st r t`, `rt r t`, `af r t sel buf opt`,
`ag r sel buf`, `rf r t sel`, `rg r sel`, `sa k b mx rf p ts`,
`ua k mx rf p`, `su t sel a`, `setup o a t e`, `xm to v data op`,
`xr to v data op r`, and
`xs to v data op r module salt deadline sig <oracle>` where the oracle is
`<hash> <v> <r> <s> <ecrecover> <signer> <rest> <1271ok>`: what the test
read on chain for the digest it computed. The model's `ecrecover` answers
`<ecrecover>` only on exactly `(hash, v, r, s)` (else zero), and its
`isValidSignature` approves only `(signer, hash, rest)` when `1271ok`.

The evaluator is `MockScriptedEvaluator(true)` (`mockEval`, as in
`DiffMultiSend.lean`).
-/

open MultiSend EndToEnd Access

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

/-- `MockScriptedEvaluator.evaluate` with `scripted = true` (a copy of
    `mockEval true` in `DiffMultiSend.lean`). -/
def mockEval : Evaluator := fun _ e cons =>
  let rec_ : Consumption :=
    ⟨wordVal (K (word e.to ++ word e.value ++ K e.data ++ word e.op)), 0, 0⟩
  let d4 := (e.data.getD 4 0).val
  if e.data.length ≥ 5 ∧ d4 ≥ 0xF0 then some (d4, [])
  else
    let d5 := (e.data.getD 5 0).val
    let ch : List Consumption :=
      if e.data.length ≥ 6 then [⟨1 + d5 % 3, 0, d5 / 3⟩] else []
    some (0, cons ++ [rec_] ++ ch)

/-- One signature oracle entry, as read on chain. -/
structure Oracle where
  hash : Bytes
  v : Nat
  r : Nat
  s : Nat
  ecr : Nat
  signer : Nat
  rest : Bytes
  ok1271 : Bool

def mkExt (unwrapper : Nat) (os : List Oracle) : Ext where
  K := K
  ev := fun _ => mockEval
  uw := fun _ a => if a = unwrapper then multiSendUnwrapper else fun _ _ _ _ => none
  ecr := fun h v r s =>
    match os.find? (fun o => o.hash == h && o.v == v && o.r == r && o.s == s) with
    | some o => o.ecr
    | none => 0
  erc := fun _ a h rest => os.any (fun o => o.signer == a && o.hash == h && o.rest == rest && o.ok1271)

abbrev P := StateT (List String × List Oracle) Option

def tok : P String := do
  let (ts, os) ← get
  match ts with
  | t :: rest => set (rest, os); pure t
  | [] => failure

def num : P Nat := do
  let t ← tok
  match t.toNat? with
  | some n => pure n
  | none => failure

def hex : P Bytes := do pure (parseHex (← tok))

partial def nums : Nat → P (List Nat)
  | 0 => pure []
  | n + 1 => do
    let r ← num
    let rs ← nums n
    pure (r :: rs)

mutual
partial def pAct : P Act := do
  let sender ← num
  let name ← tok
  let c : Call ← match name with
    | "own" => pure (.transferOwnership (← num))
    | "ava" => pure (.setAvatar (← num))
    | "tgt" => pure (.setTarget (← num))
    | "en" => pure (.enableModule (← num))
    | "dis" => pure (.disableModule (← num) (← num))
    | "inv" => pure (.invalidate (← hex))
    | "sev" => pure (.setEvaluator (← num))
    | "gr" => pure (.grantRole (← num) (← num) (← num) (← num) (← num))
    | "rv" => pure (.revokeRole (← num) (← num))
    | "rn" => pure (.renounceRole (← num))
    | "as" => do
      let m ← num
      let rs ← nums (← num)
      let bs ← nums (← num)
      pure (.assignRoles m rs (bs.map (· = 1)))
    | "dr" => pure (.setDefaultRole (← num) (← num))
    | "at" => pure (.allowTarget (← num) (← num) (← hex) (← num))
    | "st" => pure (.scopeTarget (← num) (← num))
    | "rt" => pure (.revokeTarget (← num) (← num))
    | "af" => pure (.allowFunction (← num) (← num) (← num) (← hex) (← num))
    | "ag" => pure (.allowFunctionGlobally (← num) (← num) (← hex))
    | "rf" => pure (.revokeFunction (← num) (← num) (← num))
    | "rg" => pure (.revokeFunctionGlobally (← num) (← num))
    | "sa" => pure (.setAllowance (← num) (← num) (← num) (← num) (← num) (← num))
    | "ua" => pure (.updateAllowance (← num) (← num) (← num) (← num))
    | "su" => pure (.setTransactionUnwrapper (← num) (← num) (← num))
    | "setup" => pure (.setUp (← num) (← num) (← num) (← num))
    | "xm" => pure (.execFromModule (← num) (← num) (← hex) (← num))
    | "xr" => pure (.execWithRole (← num) (← num) (← hex) (← num) (← num))
    | "xs" => do
      let rt : RoleTx := ⟨← num, ← num, ← hex, ← num, ← num, ← num, ← num, ← num⟩
      let sig ← hex
      let o : Oracle := ⟨← hex, ← num, ← num, ← num, ← num, ← num, ← hex, (← num) = 1⟩
      modify fun (ts, os) => (ts, o :: os)
      pure (.execSigned rt sig)
    | _ => failure
  if c matches .execFromModule .. | .execWithRole .. | .execSigned .. then
    let n ← num
    let inner ← pActs n
    let ok ← num
    return .call sender c inner (ok = 1)
  else
    return .call sender c [] false

partial def pActs : Nat → P (List Act)
  | 0 => pure []
  | n + 1 => do
    let a ← pAct
    let as ← pActs n
    pure (a :: as)
end

def showLabel : Label → String
  | .owner _ => "O"
  | .setUp => "U"
  | .renounce m _ => s!"R{m}"
  | .invalidate m _ => s!"I{m}"
  | .begin m _ => s!"B{m}"
  | .finish m _ => s!"F{m}"

def emptyWorld : World :=
  ⟨⟨0, 0, 0, 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => ⟨0, 0, 0, 0, 0⟩,
    fun _ => 0, fun _ => 0⟩, false, fun _ _ => false, false, 0, fun _ => []⟩

structure St where
  w : World
  unwrapper : Nat

def query (st : St) (ws : List String) : String :=
  let w := st.w
  let n (i : Nat) := (ws.getD i "0").toNat!
  match ws with
  | "owner" :: _ => toString w.s.owner
  | "avatar" :: _ => toString w.s.avatar
  | "target" :: _ => toString w.s.target
  | "evaluator" :: _ => toString w.s.evaluator
  | "init" :: _ => if w.initialized then "1" else "0"
  | "mod" :: _ => toString (w.s.modules (n 1))
  | "mem" :: _ => toString (w.s.members (n 1) (n 2))
  | "clr" :: _ => toString (w.s.clearance (n 1) (n 2))
  | "sc" :: _ => toString (w.s.scope (n 1) (n 2))
  | "alw" :: _ =>
    let a := w.s.allowances (n 1)
    s!"{a.refill} {a.maxRefill} {a.period} {a.balance} {a.timestamp}"
  | "unw" :: _ => toString (w.s.unwrappers (n 1))
  | "def" :: _ => toString (w.s.defaultRoles (n 1))
  | "cons" :: m :: h :: _ => if w.consumed m.toNat! (parseHex h) then "1" else "0"
  | "code" :: _ => hexOf (w.code (n 1))
  | "ptr" :: b :: _ => toString (ptrOf K (parseHex b))
  | _ => "bad-input"

def handle (st : St) (line : String) : St × String :=
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  match ws with
  | "init" :: o :: a :: t :: e :: u :: cnt :: rest =>
    let addrs := (rest.take cnt.toNat!).map String.toNat!
    let e := e.toNat!
    let code : Nat → Bytes := fun x => if x = e ∨ addrs.contains x then [0xfe] else []
    let w0 := { emptyWorld with code := code }
    match setUpStep w0 o.toNat! a.toNat! t.toNat! e with
    | some w => (⟨w, u.toNat!⟩, "ok")
    | none => (st, "bad-input")
  | "act" :: now :: chainId :: self :: rest =>
    match pAct.run (rest, []) with
    | some (a, ([], os)) =>
      let env : Env := ⟨now.toNat!, chainId.toNat!, self.toNat!⟩
      match stepAct (mkExt st.unwrapper os) env st.w a with
      | some (w', ls) => ({ st with w := w' }, "ok " ++ ",".intercalate (ls.map showLabel))
      | none => (st, "revert")
    | _ => (st, "bad-input")
  | "q" :: rest => (st, query st rest)
  | _ => (st, "bad-input")

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : St := ⟨emptyWorld, 0⟩
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let (st', out) := handle st line
    st := st'
    stdout.putStrLn out
    stdout.flush
