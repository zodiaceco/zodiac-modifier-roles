import EIP712
import SafeSigning
import EndToEnd.Library

/-!
Differential-testing driver for the `EIP712` and `SafeSigning` libraries
(exe `eip712-model`). Reads one query per line on stdin, prints one line per
query. Hex arguments may carry a `0x` prefix; `-` is an empty list.

* `eh <domain> <message> <types>`: `EIP712.hashTypedMessage` (keccak256) on
  the two byte strings and the `TypeNodeFlat[]` `types`
  (`parent:encoding:typeHashHex|…`, `encoding` the raw number). Prints the
  digest or `revert`.
* `fd <calldata>`: `EIP712.fallbackDigest`, the digest the library's
  fallback signs for that `msg.data` (or `revert`).
* `es <defs> <primary> <domain value> <message value>`: the EIP-712 spec
  digest, then the spec `typeHash` of `EIP712Domain` and of the primary
  type. `<defs>`: `Name=type:name,type:name;Name2=…`; values: `a<hex>`
  (atom word), `d<hex>` (bytes / string), `l(v,v,…)`.
* `lay <defs> <primary> <types>`: `ok` if `_toTree` of nodes 0 and 1 are
  `layOf` of `EIP712Domain` and the primary type (the hypothesis of
  `hashTypedMessage_spec`), else what differs.
* `fit <defs> <primary> <n> <enc parent lead>…`: `ok` if `Integrity`
  accepts the flat shape array (`shapesOK`) and it fits the type trees of
  `EIP712Domain` and the primary type (`signShapeB`: the hypotheses of
  `EIP712.sign_agree`), `integrity` if `Integrity` rejects it, else
  `no fit`. Encodings as in `evaluator-next`: `Word` 0, `Buffer` 1,
  `Tuple` 2, `Array` 3.
* `u2s <n>`: `SafeSigning.uintToString n` as text.
* `ph <message>`: the EIP-191 hash of the message (`personalHash`).
* `sk msg|personal|typed <ds> <message>`: the key `signMessage` /
  `personalSign` / `signTypedMessage` of a digest stores, for domain
  separator `<ds>`. `sk call <ds> <calldata>`: the key the fallback stores
  for that `msg.data` (`signTypedLibKey`), or `revert`.
* `th`: `keccak256("SafeMessage(bytes message)")`.
* `smh <typeHash> <ds> <message>`: `safeMessageHash`.
* `et <defs> <name>`: the spec `encodeType`.
* `kk <hex>`: keccak256 (checks the executable keccak).
* `sdb <calldata>`: `EndToEnd.solDecodeBytes`, the message Solidity's ABI
  decoder hands `signMessage(bytes)` / `personalSign(bytes)`, or `revert`.
-/

open EIP712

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

def K : Bytes → Bytes := EIP712.Keccak.keccak256

/-! ## Types, definitions and values -/

/-- `parent:encoding:typeHashHex|…` (`TypeNodeFlat[]`, raw encoding). -/
def parseTypes (s : String) : List TNF :=
  if s = "-" then [] else
  (s.splitOn "|").map fun e =>
    match e.splitOn ":" with
    | [p, en, th] => { parent := p.toNat!, encoding := en.toNat!, typeHash := parseHex th }
    | _ => default

def parseTy (s : String) : Ty :=
  let base := (s.splitOn "[").headD s
  let suffixes := ((s.splitOn "[").drop 1).map fun x => (x.dropEnd 1).toString
  let atomOf (b : String) : Ty :=
    if b = "address" then .atom .address
    else if b = "bool" then .atom .bool
    else if b = "bytes" then .bytes
    else if b = "string" then .string
    else if b.startsWith "uint" then .atom (.uint (b.drop 4).toString.toNat!)
    else if b.startsWith "int" then .atom (.int (b.drop 3).toString.toNat!)
    else if b.startsWith "bytes" then .atom (.fbytes (b.drop 5).toString.toNat!)
    else .struct b
  suffixes.foldl (fun t n => if n = "" then .array t else .fixed t n.toNat!) (atomOf base)

/-- `Name=type:name,type:name;Name2=…`. -/
def parseDefs (s : String) : Defs :=
  (s.splitOn ";").map fun d =>
    match d.splitOn "=" with
    | [n, fs] => (n, if fs = "" then [] else (fs.splitOn ",").map fun f =>
        match f.splitOn ":" with
        | [t, nm] => ({ name := nm, ty := parseTy t } : Field)
        | _ => default)
    | _ => ("", [])

/-- Values: `a<hex>` (atom word), `d<hex>` (bytes / string), `l(v,v,…)`. -/
partial def parseV : List Char → Option (V × List Char)
  | 'a' :: rest =>
    let h := rest.takeWhile Char.isHexDigit
    some (.atom (parseHex (String.ofList h)), rest.drop h.length)
  | 'd' :: rest =>
    let h := rest.takeWhile Char.isHexDigit
    some (.dyn (parseHex (String.ofList h)), rest.drop h.length)
  | 'l' :: '(' :: ')' :: rest => some (.list [], rest)
  | 'l' :: '(' :: rest =>
    let rec items (cs : List Char) (acc : List V) : Option (List V × List Char) :=
      match parseV cs with
      | none => none
      | some (v, ',' :: r) => items r (acc ++ [v])
      | some (v, ')' :: r) => some (acc ++ [v], r)
      | _ => none
    (items rest []).map fun (vs, r) => (.list vs, r)
  | _ => none

def parseVal (s : String) : V := ((parseV s.toList).map (·.1)).getD default

partial def tnKey : TN → String
  | ⟨e, cs, th⟩ => s!"({repr e} {hexOf th} {String.intercalate " " (cs.map tnKey)})"

def runLay (defs primary types : String) : String :=
  let ds := parseDefs defs
  let ts := parseTypes types
  let check (i : Nat) (s : String) : Option String :=
    match toTree ts (ts.length + 1) i, layOf K ds 64 (.struct s) with
    | some t, some l => if tnKey t = tnKey l then none else some s!"{s}: {tnKey t} vs {tnKey l}"
    | none, _ => some s!"{s}: toTree fails"
    | _, none => some s!"{s}: no layout"
  match check 0 "EIP712Domain", check 1 primary with
  | none, none => "ok"
  | some e, _ => e
  | _, some e => e

/-! ## Permission shapes (evaluator-next) -/

/-- `Encoding` of `evaluator-next`: `Word` 0, `Buffer` 1, `Tuple` 2, `Array` 3. -/
def encOfNat : Nat → DecoderFaithfulness.Scan.Enc
  | 0 => .word | 1 => .buffer | 2 => .tuple | _ => .array

/-- `n` then `n` triples `encoding parent leadingBytes`, as passed to
    `Evaluator.pack` (`Condition.shapes`). -/
def parseShapes (args : List String) : Option (Array DecoderFaithfulness.Scan.FNode) :=
  match args with
  | n :: rest =>
    let k := n.toNat!
    if rest.length ≠ 3 * k then none
    else some ((List.range k).map fun i =>
      ({ enc := encOfNat (rest.getD (3 * i) "0").toNat!, parent := (rest.getD (3 * i + 1) "0").toNat!,
         lead := (rest.getD (3 * i + 2) "0").toNat! } : DecoderFaithfulness.Scan.FNode)).toArray
  | [] => none

/-- `ok` if `Integrity` accepts the shape array (`shapesOK`) and it fits the
    type trees of `EIP712Domain` and the primary type (`signShapeB`, the
    hypotheses of `EIP712.sign_agree`); else why not. -/
def runFit (defs primary : String) (shape : List String) : String :=
  let ds := parseDefs defs
  match parseShapes shape with
  | none => "bad-input"
  | some ns =>
    if ¬ decide (DecoderFaithfulness.Scan.shapesOK ns) then "integrity"
    else
      match layOf K ds 64 (.struct "EIP712Domain"), layOf K ds 64 (.struct primary) with
      | some td, some tm =>
        if signShapeB (DecoderFaithfulness.Scan.build ns 0) td tm then "ok" else "no fit"
      | _, _ => "no layout"

/-! ## Signing -/

def runSafeKey (kind ds m : String) : String :=
  let ds := parseHex ds
  let m := parseHex m
  match kind with
  | "msg" => hexOf (SafeSigning.signMessageKey K ds m)
  | "personal" => hexOf (SafeSigning.personalSignKey K ds m)
  | "typed" => hexOf (SafeSigning.signTypedKey K ds m)
  | "call" => match SafeSigning.signTypedLibKey K ds m with
    | some k => hexOf k
    | none => "revert"
  | _ => "bad-input"

def orRevert : Option Bytes → String
  | some h => hexOf h
  | none => "revert"

def runLine (line : String) : String :=
  let line := (line.splitOn "\n").headD ""
  match line.splitOn " " with
  | ["eh", dom, msg, types] => orRevert (hashTypedMessage K (parseHex dom) (parseHex msg) (parseTypes types))
  | ["fd", hex] => orRevert (fallbackDigest K (parseHex hex))
  | ["es", defs, primary, dom, msg] =>
    let ds := parseDefs defs
    s!"{hexOf (digest K ds primary (parseVal dom) (parseVal msg))} {hexOf (typeHash K ds "EIP712Domain")} {hexOf (typeHash K ds primary)}"
  | ["lay", defs, primary, types] => runLay defs primary types
  | "fit" :: defs :: primary :: shape => runFit defs primary shape
  | ["u2s", n] => String.ofList ((SafeSigning.uintToString n.toNat!).map fun b => Char.ofNat b.val)
  | ["ph", m] => hexOf (SafeSigning.personalHash K (parseHex m))
  | ["sk", kind, ds, m] => runSafeKey kind ds m
  | ["th"] => hexOf (SafeSigning.safeTypeHash K)
  | ["smh", th, ds, m] => hexOf (SafeSigning.safeMessageHash K (parseHex th) (parseHex ds) (parseHex m))
  | ["et", defs, name] => encodeType (parseDefs defs) name
  | ["kk", hex] => hexOf (K (parseHex hex))
  | ["sdb", hex] => orRevert (EndToEnd.solDecodeBytes (parseHex hex))
  | _ => "bad-input"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (runLine line)
    stdout.flush
