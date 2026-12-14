import DecoderFaithfulness

/-!
# Differential-testing driver

Runs the Lean transcription on queries from stdin, one per line, and prints
one answer line per query. `test/formal/*.spec.ts` sends the same queries to
the contracts and compares.

Shapes are given in the flat breadth-first form `Evaluator.pack` takes:
`n` triples `encoding parent leadingBytes` (`Encoding`: 0 Word, 1 Buffer,
2 Tuple, 3 Array).

* `sc <n> <triples> <captures> <hex>`: `scanCap`, with the captured shapes
  (indices joined by `,`, or `-`). Answers `<ok> <slot_0> … <slot_{n-1}>`.
* `se <n> <triples> <captures> <hex> <array> <idx>`: `scanCap`, then
  `scanElementC` on shape `array` at index `idx` of its range, as `scan`
  (every shape captured) recorded it. Answers like `sc`.
* `in <n> <triples>`: `shapesOK` (does `Integrity._shapes` accept?), `1` or `0`.

The shape tree is `build` from `DecoderFaithfulness/Integrity.lean`, the one
the theorems are about.

A slot is `-` (unset), or `r:off:len:start:end`, `s:…` when sliced.
-/

open DecoderFaithfulness DecoderFaithfulness.Scan

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

partial def parseHex (s : String) : Bytes :=
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  let rec go : List Char → Bytes
    | a :: b :: rest => ⟨(hexVal a * 16 + hexVal b) % 256, by omega⟩ :: go rest
    | _ => []
  go s.toList

def toEnc : Nat → Enc
  | 0 => .word
  | 1 => .buffer
  | 2 => .tuple
  | _ => .array

def showSlot : Slot → String
  | .unset => "-"
  | .set o l st en sliced => s!"{if sliced then "s" else "r"}:{o}:{l}:{st}:{en}"

def answer (n : Nat) (ok : Bool) (L : Loc) : String :=
  " ".intercalate ((if ok then "1" else "0") :: (List.range n).map (fun i => showSlot (L i)))

/-- Finds the `Array` node with index `id`. -/
partial def findArray (s : Sh) (id : Nat) : Option Sh :=
  match s with
  | .word _ => none
  | .buffer _ _ ks | .tuple _ ks => ks.findSome? (findArray · id)
  | .array i e => if i = id then some e else findArray e id

def run (line : String) : String :=
  let ws := (line.splitOn " ").filter (· ≠ "")
  match ws with
  | cmd :: nStr :: rest =>
    let n := nStr.toNat!
    let nums := (rest.take (3 * n)).map String.toNat!
    let ns : Array FNode := ((List.range n).map fun i =>
      { enc := toEnc nums[3 * i]!, parent := nums[3 * i + 1]!, lead := nums[3 * i + 2]! }).toArray
    let root := build ns 0
    if cmd = "in" then (if decide (shapesOK ns) then "1" else "0") else
    match rest.drop (3 * n) with
    | caps :: hex :: args =>
      let cd := parseHex hex
      let captured := (caps.splitOn ",").filterMap String.toNat?
      let cap := fun j => captured.contains j
      let (ok, L) := scanCap cap cd root
      if cmd = "sc" then answer n ok L
      else
        match args.map String.toNat! with
        | [a, idx] =>
          match (scan cd root).2 a, findArray root a with
          | .set off len start _ _, some e =>
            answer n ok (scanElementC cap cd e off len start idx L)
          | _, _ => "error: not a scanned array"
        | _ => "error: bad se query"
    | _ => "error: missing data"
  | _ => "error: bad query"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (run ((line.splitOn "\n").headD ""))
    stdout.flush
