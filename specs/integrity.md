# `Condition` Integrity Specification

*Format version: `FORMAT_VERSION = 1`.*

---

## 1. Introduction

This document specifies the static well-formedness rules enforced by `Integrity.enforce(C)` on an unpacked `Condition` value `C` (`ExternalTypes.sol`) prior to `Packer.pack` serialization in `Evaluator.pack`.

Static validation inspects `C` alone—without transaction calldata, `to`, `value`, `consumptions`, or external contract state—and guarantees every structural, packing-width, ABI-layout, operand-decoding, and scoping invariant assumed by `Packer`, `Unpacker`, `AbiScanner`, `Evaluator`, `Units`, `pointers/*`, and `operators/*`. An unrestricted condition is represented on-chain as empty packed bytes (bypassing `Integrity` and `Packer`) and is outside `Condition`.

### Well-Formedness and Validation Outcome
For strata `P₁, …, Pₙ`, define guarded conjunction `G() ≜ true` and `G(P₁, …, Pₙ) ≜ P₁ ∧ (P₁ ⇒ G(P₂, …, Pₙ))`:

```text
WF_shape(S) ≜ G(S-01,  S-02 ∧ S-03 ∧ S-04,  S-05 ∧ S-06 ∧ S-07)

WF_rule(C)  ≜ G(R-01,
                R-02 ∧ R-03 ∧ R-04 ∧ R-05 ∧ R-06,
                R-07,
                O-01 ∧ O-02 ∧ O-03 ∧ O-04,
                O-05,
                O-06,
                C-01,
                C-02 ∧ C-03 ∧ C-04 ∧ C-05 ∧ C-06 ∧ C-07 ∧ C-08
                  ∧ C-09 ∧ C-10 ∧ C-11 ∧ C-12 ∧ C-13 ∧ C-14)

WF(C)       ⇔ WF_shape(C.shapes) ∧ (WF_shape(C.shapes) ⇒ WF_rule(C))
```

1. If `¬WF_shape(C.shapes)`, `Integrity.enforce(C)` reverts with `IllFormedShape()` (even if `C.rule` is also invalid).
2. If `WF_shape(C.shapes) ∧ ¬WF_rule(C)`, `Integrity.enforce(C)` reverts with `IllFormedRule()`.
3. If `WF(C)`, `Integrity.enforce(C)` succeeds.

Check ordering within each error class is unspecified. On each rule card, `Error` and `Predicate` (together with §2.5 tables) are normative; `Prose` restates `Predicate` using RFC 2119 **MUST** / **MUST NOT**, and `Predicate` prevails on any discrepancy. `Class` distinguishes `safety` (unchecked downstream assumptions), `satisfiability` (statically dead or guaranteed-panicking rules), and `canonical` (normalized representations and type discipline).

### Notation and Derived Definitions
Sequences are 0-indexed (`|A|` = element or byte length, `[a, b)` half-open, `[a, b]` closed, `ℤ≥0 = { k ∈ ℤ | k ≥ 0 }`). Arithmetic operates over unbounded integers `ℤ` (no wraparound); `&` on bytes denotes 8-bit bitwise AND. Stratified composition `G(...)` above guarantees every helper below is invoked within its domain; within a predicate, `P ⇒ Q`, `P ∧ Q`, bounded quantifiers, and conditional branches evaluate lazily (only when their guard/domain holds).

```text
-- Tree structure (for A ∈ {C.shapes, C.rule}; ancestors requires S-01, S-03 on S and R-01, R-03 on R)
children(A, i)          ≜ { c ∈ [1, |A|) | A[c].parent = i }
ancestors(A, 0)         ≜ ∅
ancestors(A, i)         ≜ { A[i].parent } ∪ ancestors(A, A[i].parent)          (i > 0)

-- Shape properties (S = C.shapes; shapeKind is total, others require S-01, S-03)
shapeKind(S, i)         ≜ opaque  if S[i].encoding = Buffer ∧ |children(S, i)| = 0
                        | normal  if S[i].encoding = Buffer ∧ |children(S, i)| = 1
                        | variant if S[i].encoding = Buffer ∧ |children(S, i)| ≥ 2
                        | default otherwise
isDynamic(S, i)         ≜ S[i].encoding ∈ {Buffer, Array}
                          ∨ (S[i].encoding = Tuple ∧ ∃ c ∈ children(S, i): isDynamic(S, c))
headWords(S, i)         ≜ 1                                                     if S[i].encoding ≠ Tuple
                        | Σ_{c ∈ children(S, i)} (isDynamic(S, c) ? 1 : headWords(S, c))  otherwise
arrayAncestors(S, i)    ≜ { a ∈ ancestors(S, i) | S[a].encoding = Array }

-- Operator signatures and readers (R = C.rule; opForm requires R-01; slotSig/slotReader/readerByteLengths require R-01, R-07)
opForm(R, r)            ≜ raw     if R[r].operator = Call ∧ |R[r].operands| = 2
                        | encoded if R[r].operator = Call ∧ |R[r].operands| ≥ 3
                        | ⊥       if R[r].operator = Call ∧ |R[r].operands| < 2
                        | default otherwise
slotKey(op, form, j)    ≜ "i"  if op ∈ {Some, Every}
                        | "2+" if op = Call ∧ form = encoded ∧ j ≥ 2
                        | decimal(j) otherwise
slotSig(R, r, j)        ≜ T-OP(R[r].operator, opForm(R, r), slotKey(R[r].operator, opForm(R, r), j))
slotReader(R, r, j)     ≜ bytes              if slotSig(R, r, j).reader = wordOrBytes ∧ R[r].operands[j].interpretation = Raw
                        | word               if slotSig(R, r, j).reader = wordOrBytes
                        | slotSig(R, r, j).reader  otherwise
readerByteLengths(R,r,j)≜ { 4 }              if slotReader(R, r, j) = bytes4
                        | { 32 }             if slotReader(R, r, j) ∈ {word, uint, int, address} ∧ R[r].operands[j].interpretation = Raw
                        | [1, 32]            if slotReader(R, r, j) ∈ {word, uint, int, address}
                        | ℤ≥0                otherwise

-- Literals (big-endian; (r', j') ≺ (r, j) iff r' < r ∨ (r' = r ∧ j' < j); literalOffset requires R-01; decodeNumeric requires 1 ≤ |o.literal| ≤ 32 via O-05)
literalOffset(R, r, j)  ≜ Σ_{(r', j') ≺ (r, j), R[r'].operands[j'].source = Literal} (2 + |R[r'].operands[j'].literal|)
decodeUint(b)           ≜ Σ_{k=0}^{|b|−1} b[k] · 2^{8·(|b| − 1 − k)}
decodeNumeric(o)        ≜ (o.literal[0] ≥ 128 ? decodeUint(o.literal) − 2^{8·|o.literal|} : decodeUint(o.literal))  if o.interpretation = Int
                        | decodeUint(o.literal)                                                                      otherwise

-- Ancestor scopes (inCallScope requires R-01, R-03; activeIteratedArrays/activeSlicedShapes require R-01, R-03, R-07, O-04; activeSlicedArrays also requires S-01, C-01)
activeIteratedArrays(C,r) ≜ { C.rule[p].operands[j].index | p ∈ ancestors(C.rule, r) ∧ C.rule[p].operator ∈ {Some, Every} ∧ j ∈ [0, |C.rule[p].operands|) }
activeSlicedShapes(C, r)  ≜ { C.rule[p].operands[0].index | p ∈ ancestors(C.rule, r) ∧ C.rule[p].operator = Slice }
activeSlicedArrays(C, r)  ≜ { s ∈ activeSlicedShapes(C, r) | C.shapes[s].encoding = Array }
inCallScope(R, r)         ≜ ∃ p ∈ ancestors(R, r): R[p].operator = Call

-- Conservative superset (overapproximation) of runtime byte lengths (requires WF_shape, R-01, R-03, R-07, O-04, C-01; below o = C.rule[r].operands[j], S = C.shapes)
possibleByteLengths(C,r,j)≜ { |o.literal| }             if o.source = Literal
                          | { 32 }                      if o.source ∈ {Length, ReturnData, From, To, Value}
                          | shapeByteLengths(C, r, o.index)  otherwise
shapeByteLengths(C, r, s) ≜ [0, 32]                                                       if S[s].encoding = Word ∧ s ∈ activeSlicedShapes(C, r)
                          | ℤ≥0                                                           if S[s].encoding = Buffer ∧ s ∈ activeSlicedShapes(C, r)
                          | { 32 · headWords(S, s) }                                      if ¬isDynamic(S, s)
                          | { 32 + 32 · n | n ∈ ℤ≥0 }                                     if S[s].encoding = Array
                          | { 32 · (headWords(S, s) + 1 + n) | n ∈ ℤ≥0 }                  if S[s].encoding = Tuple
                          | { S[s].leadingBytes + 32 · headWords(S, c) }                  if shapeKind(S, s) = normal ∧ ¬isDynamic(S, c)   (with {c} = children(S, s))
                          | { S[s].leadingBytes + 32 · (headWords(S, c) + 1 + n) | n ∈ ℤ≥0 } if shapeKind(S, s) = normal ∧ isDynamic(S, c) (with {c} = children(S, s))
                          | ℤ≥0                                                           otherwise
```

---

## 2. Integrity Rules

### 2.1 Shapes (`S-01`–`S-07`)

#### `S-01` — Non-empty shape table within 16-bit count bound

- **Error:** `IllFormedShape()`
- **Class:** `safety`
- **Predicate:**
  ```text
  1 ≤ |C.shapes| ≤ 65535
  ```
- **Prose:** `C.shapes` MUST contain at least 1 and at most 65,535 `Shape` entries.
- **Relied on by:**
  - `Packer.pack` / `Unpacker.unpack` — 16-bit `Header.shapeCount` sizes the shape and `Location` tables.
  - `Packer._packShapes` — `headWords`, `childCount`, and `childOffset` fit in `uint16` (each bounded by `max(1, |C.shapes| − 1) ≤ 65535` under `S-01`, `S-03`, `S-04`, `S-06`).
  - `AbiScanner.scan` — unconditionally reads shape index `0`.
- **Derives from:** `Header.shapeCount`, `Shape.headWords`, `Shape.childCount`, `Shape.childOffset` (16-bit widths)

#### `S-02` — Root shape parent is zero

- **Error:** `IllFormedShape()`
- **Class:** `canonical`
- **Predicate:**
  ```text
  C.shapes[0].parent = 0
  ```
- **Prose:** The root shape `C.shapes[0]` MUST set `parent` to `0`.
- **Notes:** `Packer._shapeEntries` ignores `C.shapes[0].parent`; fixing `0` yields a unique root representation.

#### `S-03` — Strict backward parent index in shape tree

- **Error:** `IllFormedShape()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ i ∈ [1, |C.shapes|): C.shapes[i].parent < i
  ```
- **Prose:** Every non-root shape MUST reference a parent at a strictly smaller index.
- **Relied on by:**
  - `Packer._shapeEntries` / `Packer._packShapes` — children finish before their parent in backwards order and `nextChild - i` never underflows.
  - `AbiScanner` — shape graph is a finite acyclic rooted tree.

#### `S-04` — Monotonic parent order (BFS layout) in shape tree

- **Error:** `IllFormedShape()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ i ∈ [2, |C.shapes|): C.shapes[i − 1].parent ≤ C.shapes[i].parent
  ```
- **Prose:** Non-root shapes MUST appear in non-decreasing `parent` index order.
- **Relied on by:**
  - `Packer._packShapes` / `ShapeLib.children` / `LocationLib.next` / `AbiScanner` — each parent's children and parallel `Location` slots form one contiguous slice starting at `self + childOffset`.

#### `S-05` — Root shape has `Buffer` encoding

- **Error:** `IllFormedShape()`
- **Class:** `safety`
- **Predicate:**
  ```text
  C.shapes[0].encoding = Buffer
  ```
- **Prose:** The root shape `C.shapes[0]` MUST have `encoding` equal to `Encoding.Buffer`.
- **Relied on by:**
  - `AbiScanner.scan` — unconditionally dispatches shape `0` to `_buffer(data, shapes, locations)`.

#### `S-06` — Per-encoding child count and child encoding conformity

- **Error:** `IllFormedShape()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ i ∈ [0, |C.shapes|):
    let e = C.shapes[i].encoding, k = shapeKind(C.shapes, i):
      |children(C.shapes, i)| ∈ T-ENC(e, k).childCount
      ∧ ∀ c ∈ children(C.shapes, i): C.shapes[c].encoding ∈ T-ENC(e, k).childEncoding
  ```
- **Prose:** Every shape's child count and every direct child's `Encoding` MUST conform to `T-ENC`.
- **Relied on by:**
  - `Packer._shapeEntries` / `ShapeLib.inlineSize` — `Word` has `0` children and `Tuple` has `≥ 1` child so inline shapes always have `inlineSize > 0`.
  - `AbiScanner._buffer` — `normal` (`1`-child) `Buffer` payload is `Word` or `Tuple`; `variant` (`≥ 2`-child) `Buffer` branches are `Buffer`.
  - `AbiScanner._tuple` — `Tuple` has `≥ 1` child so `tail ≥ 32` never collides with malformed sentinel `0`.
  - `AbiScanner._array` / `AbiScanner.scanArrayElement` — `Array` has `1` element child (`0` self-recurses via `childOffset == 0`; `≥ 2` ignored).
- **Notes:** A `variant` `Buffer` admits `opaque`, `normal`, or nested `variant` `Buffer` branches—for instance, pairing a single `normal` ABI branch with an `opaque` branch gives the parent `Buffer` `childCount = 2` (`variant`), preventing `AbiScanner._buffer` from running the `normal` path and rejecting `< 32`-byte calls (such as 0-argument selectors or empty ETH calldata) before `Or` rules evaluate.

#### `S-07` — `leadingBytes` restricted to normal `Buffer` shapes

- **Error:** `IllFormedShape()`
- **Class:** `canonical`
- **Predicate:**
  ```text
  ∀ i ∈ [0, |C.shapes|):
    C.shapes[i].leadingBytes ∈ T-ENC(C.shapes[i].encoding, shapeKind(C.shapes, i)).leadingBytes
  ```
- **Prose:** Every shape other than a single-child (`normal`) `Buffer` MUST set `leadingBytes` to `0`.
- **Notes:** `AbiScanner._buffer` reads `leadingBytes` only when `childCount == 1`.

---

### 2.2 Rule Tree (`R-01`–`R-07`)

#### `R-01` — Non-empty rule table within 16-bit count bound

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  1 ≤ |C.rule| ≤ 65535
  ```
- **Prose:** `C.rule` MUST contain at least 1 and at most 65,535 `Rule` entries.
- **Relied on by:**
  - `Packer.pack` / `Unpacker.unpack` — 16-bit `Header.ruleCount` locates the `operands` section.
  - `Packer._packRules` — `childCount` and `childOffset` fit in `uint16` (bounded by `|C.rule| − 1 ≤ 65534` under `R-01`, `R-03`, `R-04`).
  - `Evaluator.evaluate` — unconditionally invokes `_walk` on rule index `0`.
- **Derives from:** `Header.ruleCount`, `Rule.childCount`, `Rule.childOffset` (16-bit widths)

#### `R-02` — Root rule parent is zero

- **Error:** `IllFormedRule()`
- **Class:** `canonical`
- **Predicate:**
  ```text
  C.rule[0].parent = 0
  ```
- **Prose:** The root rule `C.rule[0]` MUST set `parent` to `0`.

#### `R-03` — Strict backward parent index in rule tree

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [1, |C.rule|): C.rule[r].parent < r
  ```
- **Prose:** Every non-root rule MUST reference a parent at a strictly smaller index.
- **Relied on by:**
  - `Packer._packRules` / `Evaluator._walk` — `childCounts[parent]` is in bounds, `nextChild - i` does not underflow, and recursive evaluation terminates.

#### `R-04` — Monotonic parent order (BFS layout) in rule tree

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [2, |C.rule|): C.rule[r − 1].parent ≤ C.rule[r].parent
  ```
- **Prose:** Non-root rules MUST appear in non-decreasing `parent` index order.
- **Relied on by:**
  - `Packer._packRules` / `RuleLib.firstChild` / `RuleLib.children` / `Logical.evaluate` — each rule's children occupy a contiguous block starting at `self + childOffset`.

#### `R-05` — Total operand count within 16-bit packing bound

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  (Σ_{r ∈ [0, |C.rule|)} |C.rule[r].operands|) ≤ 65535
  ```
- **Prose:** The total number of operands summed across all rules in `C.rule` MUST NOT exceed 65,535.
- **Relied on by:**
  - `Packer.pack` / `Packer._packRules` / `Unpacker.unpack` / `RuleLib.operands` — total count fits `Header.operandCount` and every non-empty block start fits `Rule.operandStart`.
- **Derives from:** `Header.operandCount`, `Rule.operandStart` (16-bit widths)

#### `R-06` — Per-rule operand count within 8-bit packing bound

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|): |C.rule[r].operands| ≤ 255
  ```
- **Prose:** No single rule in `C.rule` MUST contain more than 255 operands.
- **Relied on by:**
  - `Packer._packRules` / `RuleLib.operands` — per-rule operand count fits 8-bit `Rule.operandCount`.
- **Derives from:** `Rule.operandCount` (8-bit width)

#### `R-07` — Operator child-count and operand-count signature conformity

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|):
    let op = C.rule[r].operator, form = opForm(C.rule, r):
      form ≠ ⊥
      ∧ |children(C.rule, r)| ∈ T-OP(op, form).children
      ∧ |C.rule[r].operands| ∈ T-OP(op, form).operands
  ```
- **Prose:** Every rule's child count and operand count MUST match a declared `(operator, form)` signature in `T-OP`.
- **Relied on by:**
  - `Comparison.evaluate` / `Bitmask.evaluate` — leaf operators read fixed `2` or `3` operands without checking `operandCount`.
  - `Logical.evaluate` — `And`/`Or` have `0` operands and `≥ 1` child.
  - `Iteration.evaluate` / `Slice.evaluate` / `Call.evaluate` — unary containers have `1` child (`0` would self-loop `firstChild()`) and valid operand counts.
  - `WithinAllowance.evaluate` / `WithinRatio.evaluate` / `Units.align` — `operandCount - 2 ∈ {0, 2, 4}` and `operandCount - 4 ∈ {0, 2, 4, 6}` without underflow or out-of-bounds reads.

---

### 2.3 Operands and Literals (`O-01`–`O-06`)

#### `O-01` — Literal payload byte length within 16-bit bound

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    C.rule[r].operands[j].source = Literal ⇒ |C.rule[r].operands[j].literal| ≤ 65535
  ```
- **Prose:** Every `Literal` operand's byte payload MUST NOT exceed 65,535 bytes.
- **Relied on by:**
  - `Packer._packOperands` / `LiteralLib.mload` / `LiteralLib.peek` — literal length fits the 16-bit prefix.
- **Derives from:** `Literal.length` (16-bit width)

#### `O-02` — Literal pool starting offset within 16-bit bound

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    C.rule[r].operands[j].source = Literal ⇒ literalOffset(C.rule, r, j) ≤ 65535
  ```
- **Prose:** The packed literal-pool byte offset of every `Literal` operand's length prefix MUST NOT exceed 65,535.
- **Relied on by:**
  - `Packer._packOperands` / `LiteralLib.mload` / `LiteralLib.peek` — entry start offset fits 16-bit `Operand.indexOrOffset`.
- **Derives from:** `Operand.indexOrOffset` (16-bit width)

#### `O-03` — Unused operand fields zeroed

- **Error:** `IllFormedRule()`
- **Class:** `canonical`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    let o = C.rule[r].operands[j]:
      (o.source ∉ {Calldata, Length, ReturnData} ⇒ o.index = 0)
      ∧ (o.source ≠ Literal ⇒ |o.literal| = 0)
  ```
- **Prose:** Every operand MUST set `index` to `0` unless `source` is `Calldata`, `Length`, or `ReturnData`, and MUST leave `literal` empty unless `source` is `Literal`.

#### `O-04` — Operator-slot `Source` and `Interpretation` conformity

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    let row = slotSig(C.rule, r, j), o = C.rule[r].operands[j]:
      (o.source, o.interpretation) ∈ dom(T-SRC)
      ∧ o.source ∈ row.source
      ∧ o.interpretation ∈ row.interpretation
  ```
- **Prose:** Every operand's `source` and `interpretation` MUST be admitted by `T-SRC` and by its `(operator, form, slot)` row in `T-OP`.
- **Relied on by:**
  - `Comparison.evaluate` — `GreaterThan`/`LessThan` disallow `Raw` (which takes the equality path).
  - `Iteration.evaluate` / `Slice._resolve` — `Some`, `Every`, and `Slice` slot `0` use `indexOrOffset` directly as a shape index without checking `source`.
  - `OperandLib.asBytes4` / `Call._encode` — `Call/encoded` selector slot `1` requires `Calldata` or `Literal`.
- **Notes:** In format version 1, `T-SRC` covers all 21 `Source` × `Interpretation` pairs. The domain check therefore always holds for valid enum values. It makes the domain of subsequent `T-SRC` lookups explicit. Slots that ignore `interpretation` (`bytes`, `bytes4`, `location`) canonically fix `Raw`. Word-converting readers (`word`, `uint`, `int`, `address`) admit `{Raw, Uint, Int}`.

#### `O-05` — Literal byte length compatible with `Interpretation` and slot reader

- **Error:** `IllFormedRule()`
- **Class:** `satisfiability`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    let o = C.rule[r].operands[j]:
      o.source = Literal
      ⇒ |o.literal| ∈ T-SRC(Literal, o.interpretation).literalLen ∩ readerByteLengths(C.rule, r, j)
  ```
- **Prose:** Every `Literal` operand MUST have a byte length permitted by `T-SRC` for its `Interpretation` and by `readerByteLengths` for its operator slot.
- **Notes:** Enforces `1..32` bytes for `Uint`/`Int` literals, `32` bytes for `Raw` word/uint/int/address literals, and `4` bytes for `Call/encoded` selector literals. `Raw` literals on `bytes` readers may be empty, subject to operator-specific constraints such as the positive length required by `C-11` for `Bitmask`.

#### `O-06` — Literal numeric conversion and non-zero reference bounds

- **Error:** `IllFormedRule()`
- **Class:** `satisfiability`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    let o = C.rule[r].operands[j], rd = slotReader(C.rule, r, j):
      o.source = Literal ⇒ (
        (rd = uint ⇒ decodeNumeric(o) ≥ 0)
        ∧ (rd = int ⇒ decodeNumeric(o) ≤ 2^{255} − 1)
        ∧ (rd = address ⇒ 0 ≤ decodeNumeric(o) ≤ 2^{160} − 1)
        ∧ (C.rule[r].operator = WithinRatio ∧ j = 0 ⇒ decodeNumeric(o) > 0)
      )
  ```
- **Prose:** Every `Literal` operand on a `uint`, `int`, or `address` slot MUST decode within the target type's range (`≥ 0`, `≤ 2^255 − 1`, and `[0, 2^160 − 1]`, respectively), and a `Literal` `referenceAmount` on `WithinRatio` MUST be strictly positive.
- **Notes:** A `word` reader accepts every bit pattern permitted by `O-05` without additional numeric range restrictions. `Literal(address(0))` is permitted on `Units` adapter slots (`WithinAllowance` slot 4, `WithinRatio` slots 6 and 8), where `Units._price` treats it as an unpriced `1e18` factor.

---

### 2.4 Cross-Tree and Scoping (`C-01`–`C-14`)

#### `C-01` — Referenced shape index in bounds

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    C.rule[r].operands[j].source ∈ {Calldata, Length}
    ⇒ C.rule[r].operands[j].index < |C.shapes|
  ```
- **Prose:** Every `Calldata` or `Length` operand MUST reference a shape index strictly less than `|C.shapes|`.
- **Relied on by:**
  - `Packer._packOperands` / `OperandLib` / `Iteration` / `Slice._resolve` — indexes `captured`, `shapes`, and `locations` without runtime bounds checks.

#### `C-02` — Location-target shape encoding for `Some`, `Every`, and `Slice`

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    let o = C.rule[r].operands[j]:
      (o.source = Calldata ∧ slotReader(C.rule, r, j) = location)
      ⇒ C.shapes[o.index].encoding ∈ slotSig(C.rule, r, j).shapeEncoding
  ```
- **Prose:** Every `Calldata` operand on a `location`-reader slot MUST reference an `Array` shape for `Some` and `Every`, or a `Word`, `Buffer`, or `Array` shape for `Slice` slot `0`.
- **Relied on by:**
  - `Iteration._scan` / `AbiScanner.scanArrayElement` / `LocationLib.asArray` — treats every `Some` and `Every` operand as a length-prefixed `Array` with one element child.
  - `Slice._resolve` / `LocationLib.packSlice` — narrows either byte ranges (`Word`, `Buffer`) or element ranges (`Array`), excluding structured `Tuple` shapes.

#### `C-03` — Scalar, selector, and `Length` shape-encoding discipline

- **Error:** `IllFormedRule()`
- **Class:** `canonical`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    let o = C.rule[r].operands[j], row = slotSig(C.rule, r, j):
      (o.source ∈ {Calldata, Length}
         ⇒ C.shapes[o.index].encoding ∈ T-SRC(o.source, o.interpretation).shapeEncoding)
      ∧ (o.source = Calldata ∧ slotReader(C.rule, r, j) ≠ location
         ⇒ C.shapes[o.index].encoding ∈ row.shapeEncoding)
  ```
- **Prose:** Every `Length` operand MUST reference a `Buffer` or `Array` shape, and every non-`location` `Calldata` operand MUST reference a shape whose `Encoding` is permitted by `T-SRC` and `T-OP` (`{Word, Buffer}` for word and 4-byte selector readers).
- **Notes:** Although `LocationLib.asLength` and `OperandLib.asWord`/`asBytes4` check byte lengths safely at runtime, restricting `Length` to `{Buffer, Array}` and scalar/selector reads (`word`, `uint`, `int`, `address`, `bytes4`) to `{Word, Buffer}` prevents `Tuple` and `Array` containers from being read as scalar words (e.g., reading an empty `Array`'s 32-byte count word as `0` or duplicating a 1-field static `Tuple`'s `Word` child). Whole `Tuple` and unsliced `Array` encodings remain readable as raw bytes on `bytes`-reader slots.

#### `C-04` — Comparison operands share one `Interpretation`

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|):
    C.rule[r].operator ∈ {Equal, NotEqual, GreaterThan, LessThan}
    ⇒ C.rule[r].operands[0].interpretation = C.rule[r].operands[1].interpretation
  ```
- **Prose:** Both operands of an `Equal`, `NotEqual`, `GreaterThan`, or `LessThan` rule MUST have the same `Interpretation`.
- **Relied on by:**
  - `Comparison.evaluate` — inspects only `left.interpretation()` to dispatch both operands.

#### `C-05` — Array-element references require enclosing `Some` / `Every` iteration

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    C.rule[r].operands[j].source ∈ {Calldata, Length}
    ⇒ arrayAncestors(C.shapes, C.rule[r].operands[j].index) ⊆ activeIteratedArrays(C, r)
  ```
- **Prose:** Every `Calldata` or `Length` operand referencing a shape strictly beneath one or more `Array` shapes MUST appear strictly inside an enclosing `Some` or `Every` rule iterating each such ancestor `Array`.
- **Relied on by:**
  - `AbiScanner._array` / `AbiScanner.scanArrayElement` / `Iteration.evaluate` — initial `scan` leaves inline array element `Location` slots unset (`0`) and leaves dynamic array element slots holding stale captures from the final scanned element (or `0` when empty); element and descendant slots cannot be relied upon outside an active `Some`/`Every` over every enclosing `Array`.

#### `C-06` — No nested re-iteration of an actively iterated `Array`

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|):
    C.rule[r].operator ∈ {Some, Every}
    ⇒ ∀ j ∈ [0, |C.rule[r].operands|):
        C.rule[r].operands[j].index ∉ activeIteratedArrays(C, r)
  ```
- **Prose:** A `Some` or `Every` rule MUST NOT iterate an `Array` shape that is already being iterated by an enclosing `Some` or `Every` ancestor.
- **Relied on by:**
  - `Iteration.evaluate` / `AbiScanner.scanArrayElement` / `LocationLib` — shared per-shape `Location` slots have no save/restore across nested iterations of the same `Array`.

#### `C-07` — Distinct `Array` operands within a single `Some` / `Every`

- **Error:** `IllFormedRule()`
- **Class:** `canonical`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|):
    C.rule[r].operator ∈ {Some, Every}
    ⇒ ∀ j₁, j₂ ∈ [0, |C.rule[r].operands|):
        j₁ ≠ j₂ ⇒ C.rule[r].operands[j₁].index ≠ C.rule[r].operands[j₂].index
  ```
- **Prose:** All operands of a single `Some` or `Every` rule MUST reference distinct `Array` shape indices.

#### `C-08` — No byte read of an actively sliced `Array`

- **Error:** `IllFormedRule()`
- **Class:** `safety`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    let o = C.rule[r].operands[j]:
      (o.source = Calldata ∧ o.index ∈ activeSlicedArrays(C, r))
      ⇒ slotReader(C.rule, r, j) = location
  ```
- **Prose:** Inside an enclosing `Slice` over an `Array` shape, `Source.Calldata` references to that `Array` MUST appear only on `location`-reader slots (`Some`, `Every`, or `Slice` slot 0).
- **Relied on by:**
  - `LocationLib.asCalldata` / `OperandLib.asBytes` — `asCalldata` interprets `[start, end)` as byte offsets, whereas sliced `Array` locations store element indices in `[start, end)`.

#### `C-09` — `ReturnData` operands require an enclosing `Call` scope

- **Error:** `IllFormedRule()`
- **Class:** `satisfiability`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    C.rule[r].operands[j].source = ReturnData ⇒ inCallScope(C.rule, r)
  ```
- **Prose:** Every `ReturnData` operand MUST occur strictly inside the child subtree of an enclosing `Call` rule.

#### `C-10` — `Calldata` byte-length compatibility with slot reader

- **Error:** `IllFormedRule()`
- **Class:** `satisfiability`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|), ∀ j ∈ [0, |C.rule[r].operands|):
    (C.rule[r].operands[j].source = Calldata ∧ slotReader(C.rule, r, j) ≠ location)
    ⇒ possibleByteLengths(C, r, j) ∩ readerByteLengths(C.rule, r, j) ≠ ∅
  ```
- **Prose:** Every `Calldata` operand resolved as bytes, a 4-byte selector, or a word MUST have a non-empty intersection between its conservative `possibleByteLengths` set and `readerByteLengths`.
- **Notes:** Because `possibleByteLengths` overapproximates sliced and dynamic shapes, non-empty intersection is a sound necessary condition (actual runtime lengths are still checked by `OperandLib`).

#### `C-11` — `Bitmask` positive common byte-length and literal mask consistency

- **Error:** `IllFormedRule()`
- **Class:** `satisfiability`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|):
    C.rule[r].operator = Bitmask ⇒ (
      (∃ n ∈ ℤ: n ≥ 1 ∧ ∀ j ∈ {0, 1, 2}: n ∈ possibleByteLengths(C, r, j))
      ∧ (C.rule[r].operands[1].source = Literal
         ∧ C.rule[r].operands[2].source = Literal
         ∧ |C.rule[r].operands[1].literal| = |C.rule[r].operands[2].literal|
         ⇒ ∀ k ∈ [0, |C.rule[r].operands[1].literal|):
             (C.rule[r].operands[2].literal[k] & C.rule[r].operands[1].literal[k])
               = C.rule[r].operands[2].literal[k])
    )
  ```
- **Prose:** In every `Bitmask` rule, the `possibleByteLengths` sets of `[value, mask, expected]` MUST share at least one positive byte length, and when both `mask` and `expected` are `Literal`, no bit set in `expected` MUST be `0` in `mask`.

#### `C-12` — `Slice` static bound consistency

- **Error:** `IllFormedRule()`
- **Class:** `satisfiability`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|):
    C.rule[r].operator = Slice ⇒ (
      let m = |C.rule[r].operands|, s1 = C.rule[r].operands[1], W = possibleByteLengths(C, r, 0):
        (m = 3 ∧ s1.source = Literal ∧ C.rule[r].operands[2].source = Literal ⇒
           let a = decodeNumeric(s1), b = decodeNumeric(C.rule[r].operands[2]):
             ((a ≥ 0 ∧ b ≥ 0) ∨ (a < 0 ∧ b < 0)) ⇒ a ≤ b)
        ∧ (∀ L ∈ ℤ: W = { L } ⇒
             (s1.source = Literal ⇒ −L ≤ decodeNumeric(s1) ≤ L)
             ∧ (m = 3 ∧ C.rule[r].operands[2].source = Literal
                ⇒ −L ≤ decodeNumeric(C.rule[r].operands[2]) ≤ L)
             ∧ (m = 3 ∧ s1.source = Literal ∧ C.rule[r].operands[2].source = Literal ⇒
                  let a' = (if decodeNumeric(s1) < 0 then decodeNumeric(s1) + L else decodeNumeric(s1)),
                      b' = (if decodeNumeric(C.rule[r].operands[2]) < 0 then decodeNumeric(C.rule[r].operands[2]) + L else decodeNumeric(C.rule[r].operands[2])):
                    a' ≤ b'))
    )
  ```
- **Prose:** In every `Slice` rule, literal `start` and `end` bounds of the same sign MUST satisfy `start ≤ end`, and when the target has a statically fixed unsliced byte length `L` (`W = { L }`), literal bounds MUST lie within `[−L, L]` and normalize to `start' ≤ end'`.

#### `C-13` — `WithinRatio` static non-inverted ratio bounds

- **Error:** `IllFormedRule()`
- **Class:** `satisfiability`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|):
    (C.rule[r].operator = WithinRatio
     ∧ C.rule[r].operands[2].source = Literal
     ∧ C.rule[r].operands[3].source = Literal)
    ⇒ let lo = decodeNumeric(C.rule[r].operands[2]),
          hi = decodeNumeric(C.rule[r].operands[3]):
        (lo > 0 ∧ hi > 0) ⇒ lo ≤ hi
  ```
- **Prose:** When both `minRatio` and `maxRatio` of a `WithinRatio` rule are positive `Literal`s, `minRatio` MUST NOT exceed `maxRatio`.
- **Notes:** A `0` bound disables that side of the ratio check independently (`WithinRatio.evaluate`), whereas `0 < maxRatio < minRatio` is unsatisfiable whenever `referenceAmount > 0`.

#### `C-14` — `Units` static decimal difference bound

- **Error:** `IllFormedRule()`
- **Class:** `satisfiability`
- **Predicate:**
  ```text
  ∀ r ∈ [0, |C.rule|):
    let op = C.rule[r].operator, m = |C.rule[r].operands|:
      (op = WithinAllowance ∧ m ≥ 4
       ∧ C.rule[r].operands[2].source = Literal ∧ C.rule[r].operands[3].source = Literal
       ⇒ |decodeNumeric(C.rule[r].operands[2]) − decodeNumeric(C.rule[r].operands[3])| ≤ 77)
      ∧ (op = WithinRatio ∧ m ≥ 6
         ∧ C.rule[r].operands[4].source = Literal ∧ C.rule[r].operands[5].source = Literal
         ⇒ |decodeNumeric(C.rule[r].operands[4]) − decodeNumeric(C.rule[r].operands[5])| ≤ 77)
  ```
- **Prose:** When both decimal operands of a `WithinAllowance` or `WithinRatio` rule are `Literal`, their absolute difference MUST NOT exceed `77`.
- **Notes:** Prevents `10 ** |aDecimals − bDecimals|` from overflowing `uint256` in `Units.align`.

---

### 2.5 Reference Tables

All tables are closed-world (omitted combinations evaluate to `false`). Exact values denote singletons, `{v₁, v₂}` finite sets, `a..b` closed integer intervals `[a, b]`, `≥ k` `{ n ∈ ℤ | n ≥ k }`, `*` unconstrained within the field's type, and `—` not applicable. A set `{k₁, k₂}` in a key column expands to one row per member; `T-OP(op, form)` denotes the shared `(children, operands)` signature of `(op, form)`.

#### `T-ENC` — Shape `Encoding` Matrix

| encoding | kind | childCount | childEncoding | leadingBytes |
|---|---|---|---|---|
| `Word` | `default` | `0` | `—` | `0` |
| `Buffer` | `opaque` | `0` | `—` | `0` |
| `Buffer` | `normal` | `1` | `{Word, Tuple}` | `*` |
| `Buffer` | `variant` | `≥ 2` | `{Buffer}` | `0` |
| `Tuple` | `default` | `≥ 1` | `{Word, Buffer, Tuple, Array}` | `0` |
| `Array` | `default` | `1` | `{Word, Buffer, Tuple, Array}` | `0` |

#### `T-SRC` — `Source` × `Interpretation` Matrix

| source | interpretation | index | literalLen | shapeEncoding |
|---|---|---|---|---|
| `Calldata` | `Raw` | `*` *(shape idx)* | `0` | `{Word, Buffer, Tuple, Array}` |
| `Calldata` | `{Uint, Int}` | `*` *(shape idx)* | `0` | `{Word, Buffer}` |
| `Length` | `{Raw, Uint, Int}` | `*` *(shape idx)* | `0` | `{Buffer, Array}` |
| `ReturnData` | `{Raw, Uint, Int}` | `*` *(word idx)* | `0` | `—` |
| `Literal` | `Raw` | `0` | `*` | `—` |
| `Literal` | `{Uint, Int}` | `0` | `1..32` | `—` |
| `{From, To, Value}` | `{Raw, Uint, Int}` | `0` | `0` | `—` |

#### `T-OP` — `Operator` Signatures

*Only rows with `j < |R[r].operands|` apply to a rule's operands. `shapeEncoding` constrains `Source.Calldata` operands (intersected with `T-SRC.shapeEncoding`).*

| operator | form | children | operands | slot | role *(info)* | source | interpretation | shapeEncoding | reader |
|---|---|---|---|---|---|---|---|---|---|
| `Equal` | `default` | `0` | `2` | `0` | `left` | `*` | `{Raw, Uint, Int}` | `*` | `wordOrBytes` |
| `Equal` | `default` | `0` | `2` | `1` | `right` | `*` | `{Raw, Uint, Int}` | `*` | `wordOrBytes` |
| `NotEqual` | `default` | `0` | `2` | `0` | `left` | `*` | `{Raw, Uint, Int}` | `*` | `wordOrBytes` |
| `NotEqual` | `default` | `0` | `2` | `1` | `right` | `*` | `{Raw, Uint, Int}` | `*` | `wordOrBytes` |
| `GreaterThan` | `default` | `0` | `2` | `0` | `left` | `*` | `{Uint, Int}` | `{Word, Buffer}` | `word` |
| `GreaterThan` | `default` | `0` | `2` | `1` | `right` | `*` | `{Uint, Int}` | `{Word, Buffer}` | `word` |
| `LessThan` | `default` | `0` | `2` | `0` | `left` | `*` | `{Uint, Int}` | `{Word, Buffer}` | `word` |
| `LessThan` | `default` | `0` | `2` | `1` | `right` | `*` | `{Uint, Int}` | `{Word, Buffer}` | `word` |
| `Bitmask` | `default` | `0` | `3` | `0` | `value` | `*` | `Raw` | `*` | `bytes` |
| `Bitmask` | `default` | `0` | `3` | `1` | `mask` | `*` | `Raw` | `*` | `bytes` |
| `Bitmask` | `default` | `0` | `3` | `2` | `expected` | `*` | `Raw` | `*` | `bytes` |
| `And` | `default` | `≥ 1` | `0` | `—` | `—` | `—` | `—` | `—` | `—` |
| `Or` | `default` | `≥ 1` | `0` | `—` | `—` | `—` | `—` | `—` | `—` |
| `Some` | `default` | `1` | `1..255` | `i` | `array` | `Calldata` | `Raw` | `Array` | `location` |
| `Every` | `default` | `1` | `1..255` | `i` | `array` | `Calldata` | `Raw` | `Array` | `location` |
| `Slice` | `default` | `1` | `{2, 3}` | `0` | `target` | `Calldata` | `Raw` | `{Word, Buffer, Array}` | `location` |
| `Slice` | `default` | `1` | `{2, 3}` | `1` | `start` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `int` |
| `Slice` | `default` | `1` | `{2, 3}` | `2` | `end` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `int` |
| `Call` | `raw` | `1` | `2` | `0` | `target` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `address` |
| `Call` | `raw` | `1` | `2` | `1` | `callData` | `*` | `Raw` | `*` | `bytes` |
| `Call` | `encoded` | `1` | `3..255` | `0` | `target` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `address` |
| `Call` | `encoded` | `1` | `3..255` | `1` | `selector` | `{Calldata, Literal}` | `Raw` | `{Word, Buffer}` | `bytes4` |
| `Call` | `encoded` | `1` | `3..255` | `2+` | `argument` | `*` | `{Raw, Uint, Int}` | `*` | `wordOrBytes` |
| `WithinAllowance` | `default` | `0` | `{2, 4, 6}` | `0` | `allowanceKey` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `word` |
| `WithinAllowance` | `default` | `0` | `{2, 4, 6}` | `1` | `amount` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinAllowance` | `default` | `0` | `{2, 4, 6}` | `2` | `inputDecimals` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinAllowance` | `default` | `0` | `{2, 4, 6}` | `3` | `balanceDecimals` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinAllowance` | `default` | `0` | `{2, 4, 6}` | `4` | `adapter` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `address` |
| `WithinAllowance` | `default` | `0` | `{2, 4, 6}` | `5` | `params` | `*` | `Raw` | `*` | `bytes` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `0` | `referenceAmount` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `1` | `relativeAmount` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `2` | `minRatio` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `3` | `maxRatio` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `4` | `refDecimals` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `5` | `relDecimals` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `uint` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `6` | `refAdapter` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `address` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `7` | `refParams` | `*` | `Raw` | `*` | `bytes` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `8` | `relAdapter` | `*` | `{Raw, Uint, Int}` | `{Word, Buffer}` | `address` |
| `WithinRatio` | `default` | `0` | `{4, 6, 8, 10}` | `9` | `relParams` | `*` | `Raw` | `*` | `bytes` |
