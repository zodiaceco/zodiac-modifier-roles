import Typing
import Evaluate.Integrity

/-!
# `typing-model`: differential-testing driver for `Typing`

Reads one query per line from stdin and prints one answer line
(`test/formal/typing.spec.ts`). Shapes, rules, environment and records are
encoded as for `evaluate-model` (`DiffEvaluate.lean`).

* `sc <shapes> <calldata>`, `se <shapes> <calldata> <array> <idx>`: the scan
  and element scan, as in `evaluate-model` (to draw literals from what the
  calldata holds).
* `st <shapes> <rules>`: prints `<integrityOK> <staticOK>` (`1` / `0`).
* `ft <shapes> <rules> <env> <accrued> <code> <calldata> <records>`: runs
  the rule walk on the contract's table (`engine`), and at every node whose
  own step is `Malformed` (`LocalMal`), the `Fault` disjuncts that hold on
  what it read. Prints `<status> <kinds>`: the evaluator's status code (or
  `panic`), and the kinds found (`unread`, `retidx`, `width`, `addr`,
  `selector`, `bitmask`, `bounds`), one entry per such node joined by `,`,
  `none` for a node where none holds (which `local_fault` excludes), `-`
  when no node was `Malformed`.

The walk here is a copy of `Evaluate.eval` that also collects; it is test
code, not proven equal to `eval`. The test checks its status against the
contract's.
-/

open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate Typing

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHex (s : String) : Bytes :=
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  let rec go : List Char → Bytes
    | a :: b :: rest => ⟨(hexVal a * 16 + hexVal b) % 256, by omega⟩ :: go rest
    | _ => []
  go s.toList

def toEnc : Nat → Enc
  | 0 => .word | 1 => .buffer | 2 => .tuple | _ => .array

def toOp : Nat → Op
  | 0 => .equal | 1 => .greaterThan | 2 => .lessThan | 3 => .bitmask | 4 => .and
  | 5 => .or | 6 => .some | 7 => .every | 8 => .slice | 9 => .call
  | 10 => .withinRatio | _ => .withinAllowance

def toSrc : Nat → Src
  | 0 => .calldata | 1 => .length | 2 => .returnData | 3 => .literal | 4 => .avatar
  | 5 => .to | _ => .value

def toInterp : Nat → Interp
  | 0 => .raw | 1 => .uint | _ => .int

/-- `-` (unset), `p:off:len`, or for an `Array` `a:off:len:start:count`. -/
def showSlot (isArray : Bool) : Slot → String
  | .unset => "-"
  | .set o l st en _ => if isArray then s!"a:{o}:{l}:{st}:{en - st}" else s!"p:{o}:{l}"

def showEntries (c : List Entry) : String :=
  if c.isEmpty then "-" else ",".intercalate (c.map fun e => s!"{e.key}.{e.balance}.{e.consumed}")

def parseEntries (s : String) : List Entry :=
  if s == "-" then [] else
  (s.splitOn ",").filterMap fun t =>
    match t.splitOn "." with
    | [k, b, c] => some ⟨k.toNat!, b.toNat!, c.toNat!⟩
    | _ => none

def parseTable (s : String) : List (Nat × String) :=
  if s == "-" then [] else
  (s.splitOn ",").filterMap fun t =>
    match t.splitOn ":" with
    | [k, v] => some (k.toNat!, v)
    | _ => none

def parseOperand (s : String) : Operand :=
  match s.splitOn "." with
  | [src, i, idx, lit] =>
    { src := toSrc src.toNat!, i := toInterp i.toNat!, index := idx.toNat!,
      lit := if lit == "_" then [] else parseHex lit }
  | _ => default

/-- The mocks behind `code`. -/
def oracle (kind : String) (data : Bytes) : Option Bytes :=
  if kind == "e" then
    if data.head? = some 0xff then none
    else some (if 4 ≤ data.length then data.drop 4 else data)
  else if kind == "r" then none
  else if kind == "w" then
    if data.take 4 = natBE 4 0x6b4dd158 then some (word 123 ++ word 456) else none
  else if kind.startsWith "p" then
    if data.take 4 = natBE 4 0x6b4dd158 then some (word (kind.drop 1).toString.toNat!) else none
  else none

/-- Parses shapes from `ws`, returning the array and the rest. -/
def parseShapes : List String → Array FNode × List String
  | nStr :: rest =>
    let n := nStr.toNat!
    let nums := (rest.take (3 * n)).map String.toNat!
    (((List.range n).map fun i =>
      ({ enc := toEnc nums[3 * i]!, parent := nums[3 * i + 1]!, lead := nums[3 * i + 2]! } : FNode)).toArray,
     rest.drop (3 * n))
  | [] => (#[], [])

partial def parseRules (m : Nat) (acc : Array FRule) : List String → Array FRule × List String
  | ws =>
    if acc.size = m then (acc, ws) else
    match ws with
    | p :: op :: k :: rest =>
      let k := k.toNat!
      let ops := (rest.take k).map parseOperand
      parseRules m (acc.push { parent := p.toNat!, op := toOp op.toNat!, ops := ops }) (rest.drop k)
    | _ => (acc, [])


/-! ## The `Fault` disjuncts, decided -/

def kindsOf (E : Env) (op : Op) (ops : List Operand) (Rd : Reads) : List String :=
  let xs := args E Rd ops
  let rd := fun o => asBytes E Rd o
  let unread := ops.any fun o => (o.src == .calldata || o.src == .length) &&
    ((Rd.rd o.index).isNone || (Rd.ln o.index).isNone)
  let retidx := ops.any fun o => o.src == .returnData && decide (Rd.ret.length ≤ o.index)
  let width := (ops.any fun o => o.i != .raw && match rd o with
      | some bs => decide (bs.length = 0 ∨ 32 < bs.length) | none => false) ||
    (op == .withinAllowance && match (nth xs 0).2 with
      | some bs => decide (bs.length ≠ 32) | none => false)
  let addr := [0, 4, 6, 8].any fun k => decide (AddrPos op ops.length k) &&
    match (nth xs k).word with | some w => decide (2 ^ 160 ≤ w) | none => false
  let selector := op == .call && decide (3 ≤ ops.length) &&
    match (nth xs 1).2 with | some bs => decide (bs.length ≠ 4) | none => false
  let bitmask := op == .bitmask &&
    match (nth xs 0).2, (nth xs 1).2, (nth xs 2).2 with
    | some a, some b, some c => decide (a.length = 0 ∨ b.length ≠ a.length ∨ c.length ≠ a.length)
    | _, _, _ => false
  let bnds := op == .slice && match Rd.ln (ops.getD 0 default).index with
    | some len => (bounds (nth xs 1) (if ops.length = 3 then some (nth xs 2) else none) len).isNone
    | none => false
  [("unread", unread), ("retidx", retidx), ("width", width), ("addr", addr),
    ("selector", selector), ("bitmask", bitmask), ("bounds", bnds)].filterMap
    fun (k, b) => if b then some k else none

/-! ## The walk, collecting -/

section
variable {σ : Type} (E : Env) (M : Mem σ)

abbrev T := StateM (List String)

def note (op : Op) (ops : List Operand) (Rd : Reads) : T Unit :=
  let ks := kindsOf E op ops Rd
  modify (· ++ [if ks.isEmpty then "none" else "+".intercalate ks])

mutual
  partial def evalT (ret : List Nat) : Rule → σ → List Entry → T (Outcome σ)
    | .mk op ops kids, s, c => do
      let Rd := M.reads s ret
      let xs := argsAt E M ret s ops
      match op with
      | .and => logicalT ret true c kids s c
      | .or => logicalT ret false c kids s c
      | .some | .every =>
        match kids with
        | [] => pure none
        | k :: _ =>
          match lengths M s ops with
          | .error st =>
            if st = .malformed then note E op ops Rd
            pure (some (st, s, c))
          | .ok n => iterateT ret (op = .every) ops k c 0 n s c
      | .slice =>
        match kids with
        | [] => pure none
        | k :: _ =>
          let t := (ops.getD 0 default).index
          match M.ln s t with
          | none => note E op ops Rd; pure (some (.malformed, s, c))
          | some len =>
            match bounds (nth xs 1) (if ops.length = 3 then some (nth xs 2) else none) len with
            | none => note E op ops Rd; pure (some (.malformed, s, c))
            | some (st, en) =>
              match ← evalT ret k (M.narrow s t st en) c with
              | none => pure none
              | some (r, s', c') => pure (some (r, M.restore s' s t, c'))
      | .call =>
        match kids with
        | [] => pure none
        | k :: _ =>
          match callExec E xs with
          | .error st =>
            if st = .malformed then note E op ops Rd
            pure (some (st, s, c))
          | .ok ws => evalT ws k s c
      | .withinAllowance =>
        let o := (withinAllowance E xs c).map fun (r, c') => (r, s, c')
        if (o.map (·.1)) = some .malformed then note E op ops Rd
        pure o
      | .bitmask =>
        let st := bitmask (nth xs 0) (nth xs 1) (nth xs 2)
        if st = .malformed then note E op ops Rd
        pure (some (st, s, c))
      | .withinRatio =>
        let o := withinRatio E xs
        if o = some .malformed then note E op ops Rd
        pure (o.map fun r => (r, s, c))
      | .equal | .greaterThan | .lessThan =>
        let st := Evaluate.compare E op (nth xs 0) (nth xs 1)
        if st = .malformed then note E op ops Rd
        pure (some (st, s, c))

  partial def logicalT (ret : List Nat) (all : Bool) (c0 : List Entry) :
      List Rule → σ → List Entry → T (Outcome σ)
    | [], s, c => pure (some (if all then .ok else .orViolation, s, c))
    | k :: ks, s, c => do
      match ← evalT ret k s (if all then c else c0) with
      | none => pure none
      | some (r, s', c') =>
        if decide (r = .ok) != all then pure (some (r, s', c')) else logicalT ret all c0 ks s' c'

  partial def iterateT (ret : List Nat) (every : Bool) (ops : List Operand) (k : Rule)
      (c0 : List Entry) : Nat → Nat → σ → List Entry → T (Outcome σ)
    | _, 0, s, c => pure (some (if every then .ok else .someViolation, s, c))
    | index, n + 1, s, c => do
      match ← evalT ret k (scanAll M s ops index) (if every then c else c0) with
      | none => pure none
      | some (r, s', c') =>
        if decide (r = .ok) != every then pure (some (r, s', c'))
        else iterateT ret every ops k c0 (index + 1) n s' c'
end

end

def envOf (env acc code : String) : Option Env :=
  match env.splitOn "." with
  | [to, value, avatar] =>
    let accT := parseTable acc
    let codeT := parseTable code
    some {
      keccak := id
      code := fun a => (codeT.lookup a).isSome
      staticcall := fun a data => match codeT.lookup a with
        | some k => oracle k data
        | none => some []
      accrued := fun k => ((accT.lookup k).map String.toNat!).getD 0
      avatar := avatar.toNat!, to := to.toNat!, value := value.toNat! }
  | _ => none

def answerScan (ns : Array FNode) (ok : Bool) (L : Loc) : String :=
  " ".intercalate ((if ok then "1" else "0") ::
    (List.range ns.size).map (fun i => showSlot (enc' ns i == .array) (L i)))

def bit (b : Bool) : String := if b then "1" else "0"

def run (line : String) : String :=
  let ws := (line.splitOn " ").filter (· ≠ "")
  match ws with
  | cmd :: rest =>
    let (ns, rest) := parseShapes rest
    let shp := build ns
    if cmd = "sc" || cmd = "se" then
      match rest with
      | hex :: more =>
        let cd := parseHex hex
        let (ok, L) := scan cd (shp 0)
        if cmd = "sc" then answerScan ns ok L else
        match more.map String.toNat! with
        | [a, idx] =>
          match elemOf shp a with
          | some e => answerScan ns ok (scanElement cd e (L a).off (L a).len (L a).start idx L)
          | none => "bad-input"
        | _ => "bad-input"
      | _ => "bad-input"
    else
    match rest with
    | mStr :: rest =>
      let (rs, rest) := parseRules mStr.toNat! #[] rest
      if cmd = "st" then
        s!"{bit (decide (integrityOK ns rs))} {bit (staticOK ns rs)}"
      else
      match rest with
      | env :: acc :: code :: hex :: cons :: _ =>
        match envOf env acc code with
        | none => "bad-input"
        | some E =>
          let cd := parseHex hex
          let status :=
            match evaluator E shp cd (buildR rs 0) (parseEntries cons) with
            | none => "panic"
            | some (st, _) => s!"{st}"
          if (scan cd (shp 0)).1 = false then s!"{status} scan" else
          let (o, ks) := (evalT E (engine (capOf (buildR rs 0)) cd shp) [] (buildR rs 0)
              (scanCap (capOf (buildR rs 0)) cd (shp 0)).2
            (parseEntries cons)).run []
          let walk := match o with
            | none => "panic"
            | some (st, _, _) => s!"{st.code}"
          let kinds := if ks.isEmpty then "-" else ",".intercalate ks
          if walk = status then s!"{status} {kinds}" else s!"mismatch {status} {walk}"
      | _ => "bad-input"
    | _ => "bad-input"
  | _ => "bad-input"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (run ((line.splitOn "\n").headD ""))
    stdout.flush
