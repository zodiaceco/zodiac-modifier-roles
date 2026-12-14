import CheckAndPack

/-!
# Differential-testing driver for `checkAndPack` and `unpack`

One query per line, one answer per line, for `test/formal/sdk.spec.ts`.

* `cp <condition>`: `checkAndPack`, as hex, or `none`.
* `up <hex>`: `unpack`, as a condition, or `none`.

A condition is `<n> <shapes> <m> <rules>`: `n` triples `encoding parent
leadingBytes`, then `m` rules `parent operator k` with `k` operands
`source.interpretation.index.literal` (`literal` as hex, `_` when empty).
-/

open DecoderFaithfulness DecoderFaithfulness.Scan ConditionPacking CheckAndPack

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHex (s : String) : Bytes :=
  let rec go : List Char → Bytes
    | a :: b :: rest => ⟨(hexVal a * 16 + hexVal b) % 256, by omega⟩ :: go rest
    | _ => []
  go s.toList

def hexOf (bs : Bytes) : String :=
  let d := "0123456789abcdef".toList
  String.ofList (bs.flatMap fun b => [d.getD (b.val / 16) '0', d.getD (b.val % 16) '0'])

def parseOperand (s : String) : OpIn :=
  match s.splitOn "." with
  | [a, b, c, l] => ⟨a.toNat!, b.toNat!, c.toNat!, if l = "_" then [] else parseHex l⟩
  | _ => panic! "bad operand"

def parseRules : Nat → List String → List RuleIn
  | m + 1, p :: op :: k :: rest =>
    ⟨p.toNat!, op.toNat!, (rest.take k.toNat!).map parseOperand⟩ :: parseRules m (rest.drop k.toNat!)
  | _, _ => []

def parseCondition : List String → Array ShapeIn × Array RuleIn
  | n :: rest =>
    let n := n.toNat!
    let nums := ((rest.take (3 * n)).map String.toNat!).toArray
    let ss := (Array.range n).map fun i =>
      { encoding := nums[3 * i]!, parent := nums[3 * i + 1]!, leadingBytes := nums[3 * i + 2]! }
    match rest.drop (3 * n) with
    | m :: rules => (ss, (parseRules m.toNat! rules).toArray)
    | [] => (ss, #[])
  | [] => (#[], #[])

def showCondition (ss : Array ShapeIn) (rs : Array RuleIn) : String :=
  let shapes := ss.toList.map fun s => s!"{s.encoding} {s.parent} {s.leadingBytes}"
  let rules := rs.toList.map fun r =>
    " ".intercalate (s!"{r.parent} {r.op} {r.ops.length}" :: r.ops.map fun o =>
      s!"{o.src}.{o.interp}.{o.index}.{if o.lit.isEmpty then "_" else hexOf o.lit}")
  " ".intercalate (s!"{ss.size}" :: shapes ++ s!"{rs.size}" :: rules)

def run (line : String) : String :=
  match (line.trimAscii.toString.splitOn " ").filter (· ≠ "") with
  | "cp" :: rest =>
    let (ss, rs) := parseCondition rest
    match checkAndPack ss rs with
    | some b => "0x" ++ hexOf b
    | none => "none"
  | ["up", hex] =>
    match unpack (parseHex (hex.drop 2).toString) with
    | some (ss, rs) => showCondition ss rs
    | none => "none"
  | _ => "error: bad query"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (run line)
    stdout.flush
