import Evaluate.Engine
import Evaluate.Integrity

/-!
# `evaluate-model`: differential-testing driver for `Evaluate`

Reads one query per line from stdin and prints one answer line.
`test/formal/evaluate.spec.ts` sends the same conditions and calldata to the
real `Evaluator` (`EvaluatorNext` through `MockCore`) and compares.

Query parts, separated by spaces:

* shapes: `n`, then `n` triples `encoding parent leadingBytes`
  (`Encoding`: 0 Word, 1 Buffer, 2 Tuple, 3 Array), breadth-first;
* rules: `m`, then per rule `parent operator operandCount` and its operands,
  each `source.interpretation.index.literal` (`literal` in hex without `0x`,
  `_` when empty; enum values as in `EvaluatorTypes.sol`);
* the environment `to.value.avatar`;
* `accruedAllowance`: `key:balance,...` (others 0) or `-`;
* contracts with code: `address:kind,...` or `-`, `kind` one of `e` (echo:
  returns its calldata after the first 4 bytes, reverts if the first byte is
  `0xff`; `MockEvalEcho`), `r` (always reverts), `w` (`MockPricingWrongReturn`: returns 64 bytes to `getPrice`, reverts otherwise),
  `p<price>` (`MockPricing`: returns the word `price` to `getPrice`,
  reverts otherwise);
* calldata in hex; the incoming records `key.balance.consumed,...` or `-`.

Commands:

* `ev <shapes> <rules> <env> <accrued> <code> <calldata> <records>`:
  `Evaluator.evaluate`. Prints `<status> <records>` or `panic`.
* `sc <shapes> <calldata>`: `scan`; prints `<ok> <slot_0> …` (as
  `roles-model`).
* `se <shapes> <calldata> <array> <idx>`: `scanElement` after `scan`.
* `ri <shapes> <rules>`: does `Integrity` accept the condition? `1` or `0`.

Keccak256 is the identity here: `Equal` with `Raw` compares the bytes, which
differs from comparing their keccak256 only on a collision.
-/

open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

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

def answerScan (ns : Array FNode) (ok : Bool) (L : Loc) : String :=
  " ".intercalate ((if ok then "1" else "0") ::
    (List.range ns.size).map (fun i => showSlot (enc' ns i == .array) (L i)))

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
      if cmd = "ri" then (if decide (rulesOK ns rs) then "1" else "0") else
      match rest with
      | env :: acc :: code :: hex :: cons :: _ =>
        match env.splitOn "." with
        | [to, value, avatar] =>
          let accT := parseTable acc
          let codeT := parseTable code
          let E : Env := {
            keccak := id
            code := fun a => (codeT.lookup a).isSome
            staticcall := fun a data => match codeT.lookup a with
              | some k => oracle k data
              | none => some []
            accrued := fun k => ((accT.lookup k).map String.toNat!).getD 0
            avatar := avatar.toNat!, to := to.toNat!, value := value.toNat! }
          match evaluator E shp (parseHex hex) (buildR rs 0) (parseEntries cons) with
          | none => "panic"
          | some (st, c) => s!"{st} {showEntries c}"
        | _ => "bad-input"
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
