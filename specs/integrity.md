# `Condition` Integrity Specification

_Format version: `FORMAT_VERSION = 1`._

`Integrity.enforce(C)` checks that an unpacked `Condition` `C` (`ExternalTypes.sol`) is well formed before `Packer` serializes it. The packer, the scanner and the operators rely on these rules. The checks use only `C`, never calldata, the transaction or contract state. An unrestricted condition is stored as empty bytes and never reaches `Integrity`.

## 1. Outcome

1. If `C.shapes` violates any `S` rule, `enforce` reverts with `IllFormedShape()`, even if `C.rule` is also invalid.
2. Otherwise, if `C.rule` violates any `R`, `O` or `C` rule, `enforce` reverts with `IllFormedRule()`.
3. Otherwise, `enforce` succeeds.

Each check assumes its prerequisites hold; if one does not, `C` is already rejected. Check ordering within each step is unspecified.

## 2. Definitions

All arithmetic is on unbounded integers. Entries, children and operands are numbered from 0. Children are ordered by index.

- **Beneath, inside:** a shape is _beneath_ its strict ancestors, and a rule is _inside_ its strict ancestors. An operand is inside whatever its rule is inside, so a container's own operands are not inside that container.
- **Iterated, sliced:** for an operand or rule, an `Array` is _iterated_ if a `Some` or `Every` it is inside has that `Array` as an operand. A shape is _sliced_ if a `Slice` it is inside has that shape as its target.
- **Buffer forms:** a `Buffer` is _opaque_ with no children, _normal_ with one, and _variant_ with two or more.
- **Dynamic, static:** `Buffer` and `Array` are _dynamic_, and so is a `Tuple` with a dynamic child. Every other shape is _static_.
- **Head words:** a `Tuple` has the sum over its children of 1 for each dynamic child and the child's own head words for each static one. Every other shape has 1.
- **Value:** the big-endian integer a literal encodes. It is two's complement at the literal's own byte length for `Int`, and unsigned for `Raw` and `Uint`.
- **Possible lengths:** a conservative superset of an operand's runtime byte lengths. The first matching row applies, and `n` is any integer ≥ 0.

| Operand                            | Possible lengths                 |
| ---------------------------------- | -------------------------------- |
| `Literal`                          | the length of `literal`          |
| Any other source except `Calldata` | 32                               |
| `Calldata`, sliced `Word`          | 0 to 32                          |
| `Calldata`, sliced `Buffer`        | any                              |
| `Calldata`, any other shape        | the encoded lengths of the shape |

| Shape                      | Encoded lengths                                  |
| -------------------------- | ------------------------------------------------ |
| Static                     | 32 · head words                                  |
| `Array`                    | 32 + 32n                                         |
| Dynamic `Tuple`            | 32 · head words + 32 + 32n                       |
| Normal `Buffer`            | `leadingBytes` + any encoded length of its child |
| Opaque or variant `Buffer` | any                                              |

## 3. Both Trees

#### `S-01`–`S-04`, `R-01`–`R-04` — Tree layout

The `S` rules apply to `C.shapes` and the `R` rules to `C.rule`:

- `S-01`, `R-01`: there are 1 to 65,535 entries.
- `S-02`, `R-02`: the first entry has `parent` 0.
- `S-03`, `R-03`: every other entry has a `parent` smaller than its own index.
- `S-04`, `R-04`: no entry has a `parent` smaller than that of the entry before it.

_This is breadth-first order: the children of an entry are contiguous._

## 4. Shapes

#### `S-05`–`S-07` — Shape conformity

The first shape is a `Buffer` (`S-05`). Every shape matches a row of `T-ENC`, in its children (`S-06`) and its `leadingBytes` (`S-07`):

`T-ENC`:

| Encoding          | Children                  | `leadingBytes` |
| ----------------- | ------------------------- | -------------- |
| `Word`            | none                      | 0              |
| `Buffer`, opaque  | none                      | 0              |
| `Buffer`, normal  | one `Word` or `Tuple`     | any            |
| `Buffer`, variant | two or more, all `Buffer` | 0              |
| `Tuple`           | one or more, any encoding | 0              |
| `Array`           | one, any encoding         | 0              |

_To make a single ABI layout optional, pair it with an opaque `Buffer`. The parent is then a variant, and calldata that does not fit the layout is not rejected before the rules run._

## 5. Rules

#### `R-05`, `R-06` — Operand counts

All rules together have at most 65,535 operands (`R-05`), and each rule has at most 255 (`R-06`).

#### `R-07` — Operator signatures

Every rule has the number of children and operands given in `T-OP`. Each operand is read by the reader in its position (`T-SRC`). `×k` repeats a reader, `+` means one or more, and `[ ]` is optional.

`T-OP`:

| Operator                  | Children  | Readers                                                   |
| ------------------------- | --------- | --------------------------------------------------------- |
| `Equal`, `NotEqual`       | 0         | wordOrBytes ×2                                            |
| `GreaterThan`, `LessThan` | 0         | numeric ×2                                                |
| `Bitmask`                 | 0         | bytes ×3                                                  |
| `And`, `Or`               | 1 or more | none                                                      |
| `Some`, `Every`           | 1         | array+                                                    |
| `Slice`                   | 1         | sliceable, int [, int]                                    |
| `Call`, raw               | 1         | address, bytes                                            |
| `Call`, encoded           | 1         | address, bytes4, wordOrBytes+                             |
| `WithinAllowance`         | 0         | word, uint [, uint ×2 [, address, bytes]]                 |
| `WithinRatio`             | 0         | uint ×4 [, uint ×2 [, address, bytes [, address, bytes]]] |

#### `O-01`, `O-02` — Literal packing

Literals are packed in operand order, rule by rule, each as a 2-byte length followed by its bytes. Each literal is at most 65,535 bytes long (`O-01`), and its length prefix starts at most 65,535 bytes from the beginning of the literal pool (`O-02`).

_Only the start is bounded, so the last literal may extend past 65,535._

#### `O-03` — Unused operand fields

`index` is 0 unless the source is `Calldata`, `Length` or `ReturnData`. `literal` is empty unless the source is `Literal`.

#### `O-04`–`O-06`, `C-01`–`C-05` — Reader conformity

Every operand satisfies all columns of its reader in `T-SRC`:

- **Source, Interpretation** (`O-04`).
- **Length:** at least one of the operand's possible lengths is allowed. `O-05` for `Literal`, and `C-05` for `Calldata`.
- **Value**, for `Literal` only (`O-06`).
- **Shape**, for `Calldata` only: `C-02` for array and sliceable, `C-04` for sliced arrays, and `C-03` otherwise.

The `index` of a `Calldata` or `Length` operand is less than the number of shapes (`C-01`). Whatever the reader, the shape of a `Length` operand is a `Buffer` or an `Array` (`C-03`).

`T-SRC`:

| Reader    | Source                | Interpretation | Shape                       | Length      | Value          |
| --------- | --------------------- | -------------- | --------------------------- | ----------- | -------------- |
| array     | `Calldata`            | `Raw`          | `Array`                     | any         | –              |
| sliceable | `Calldata`            | `Raw`          | `Word`, `Buffer`, `Array`   | any         | –              |
| bytes     | any                   | `Raw`          | any except a sliced `Array` | any         | any            |
| bytes4    | `Calldata`, `Literal` | `Raw`          | `Word`, `Buffer`            | 4           | any            |
| word      | any                   | any            | `Word`, `Buffer`            | word length | any            |
| numeric   | any                   | `Uint`, `Int`  | `Word`, `Buffer`            | word length | any            |
| uint      | any                   | any            | `Word`, `Buffer`            | word length | ≥ 0            |
| int       | any                   | any            | `Word`, `Buffer`            | word length | ≤ 2^255 − 1    |
| address   | any                   | any            | `Word`, `Buffer`            | word length | 0 to 2^160 − 1 |

- _Word length_ is exactly 32 for `Raw`, and 1 to 32 for `Uint` and `Int`.
- _wordOrBytes_ is bytes for `Raw`, and word for `Uint` and `Int`.

_A sliced `Array` stores element indices instead of byte offsets, so it cannot be read as bytes._

#### `C-06`, `C-07` — Operand scope

If the shape of a `Calldata` or `Length` operand is beneath one or more `Array` shapes, every one of them is iterated (`C-06`). A `ReturnData` operand is inside a `Call` (`C-07`).

_Outside the iteration, the location of an element is unset or left over from another element._

#### `C-08`, `C-09` — Exclusive array iteration

No operand of a `Some` or `Every` is an `Array` that is already iterated (`C-08`), and all its operands are distinct arrays (`C-09`).

_Nested iterations of one `Array` would overwrite each other's locations._

#### `C-10`, `C-11` — Comparisons

Both operands of `Equal`, `NotEqual`, `GreaterThan` and `LessThan` have the same interpretation (`C-10`). If it is `Raw`, they share a possible length, which may be 0 (`C-11`).

_`Raw` values of different lengths are never equal, so `NotEqual` would always pass._

#### `C-12` — Bitmask consistency

The three operands of a `Bitmask` share a possible length of at least 1. If `mask` (operand 1) and `expected` (operand 2) are both literals, every bit set in `expected` is also set in `mask`.

#### `C-13` — Slice bounds

`start` (operand 1) and `end` (operand 2) are checked when they are literals:

- If the target (operand 0) has exactly one possible length `L`, every literal bound is from −L to L. If both are literals, `start ≤ end` after adding `L` to each negative one.
- Otherwise, if both are literals and either both are negative or neither is, `start ≤ end`.

_Bounds count elements for an `Array`, but an `Array` never has exactly one possible length._

#### `C-14` — Ratio bounds and reference

In a `WithinRatio`, a literal `referenceAmount` (operand 0) is positive. If `minRatio` (operand 2) and `maxRatio` (operand 3) are both literals, at least one is positive, and a positive `maxRatio` is no smaller than `minRatio`.

_A bound of 0 disables that side of the check._

#### `C-15` — Decimal difference

If the two decimals operands of a `WithinAllowance` (operands 2 and 3) or `WithinRatio` (operands 4 and 5) are both literals, they differ by at most 77.

_10^78 overflows `uint256`._
