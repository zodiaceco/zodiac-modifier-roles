import Semantics
import Evaluate.Integrity

/-!
# `semantics-model`: differential-testing driver for `Semantics`

Reads one query per line from stdin and prints one answer line
(`test/formal/semantics.spec.ts`). Shapes and rules are encoded as for
`evaluate-model` (`DiffEvaluate.lean`).

* `sc`, `se`: the scan and element scan, as in `evaluate-model` (to draw
  literals from what the calldata holds).
* `nw <shapes> <rules1> <rules2>`: prints `<narrows> <ok1> <ok2> <af2>`:
  `narrows (compile r₁) (compile r₂)`, `integrityOK` of each condition, and
  whether `r₂` is allowance-free (each `1` or `0`).
-/

open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate Semantics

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


def bit (b : Bool) : String := if b then "1" else "0"

def hasAllowance : Rule → Bool
  | .mk op _ kids => op == .withinAllowance || kids.attach.any fun ⟨k, _⟩ => hasAllowance k

def runNw (ws : List String) : String :=
  match ws with
  | "nw" :: rest =>
    let (ns, rest) := parseShapes rest
    match rest with
    | m1 :: rest =>
      let (rs1, rest) := parseRules m1.toNat! #[] rest
      match rest with
      | m2 :: rest =>
        let (rs2, _) := parseRules m2.toNat! #[] rest
        let r1 := buildR rs1 0
        let r2 := buildR rs2 0
        s!"{bit (narrows (compile r1) (compile r2))} {bit (decide (integrityOK ns rs1))} {bit (decide (integrityOK ns rs2))} {bit (!hasAllowance r2)}"
      | _ => "bad-input"
    | _ => "bad-input"
  | _ => "bad-input"

def answerScan (ns : Array FNode) (ok : Bool) (L : Loc) : String :=
  " ".intercalate ((if ok then "1" else "0") ::
    (List.range ns.size).map (fun i => showSlot (enc' ns i == .array) (L i)))

def run (line : String) : String :=
  let ws := (line.splitOn " ").filter (· ≠ "")
  match ws with
  | cmd :: rest =>
    if cmd = "sc" || cmd = "se" then
      let (ns, rest) := parseShapes rest
      let shp := build ns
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
    else runNw (cmd :: rest)
  | _ => "bad-input"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (run ((line.splitOn "\n").headD ""))
    stdout.flush
