# Decoder faithfulness and strict reading

Lean: `DecoderFaithfulness/Main.lean`, `Captures.lean`, `Integrity.lean`

What `evaluator-next` reads from calldata, proven against the ABI spec. The
evaluator scans the whole calldata once (`AbiScanner.scan`) before any rule
runs, and rules read only the locations the scan records. So the proof is
about one function: the scan.

## Statements

All theorems assume calldata shorter than $`2^{200}`$ bytes. The shape
hypothesis is what `Integrity._shapes` checks (`shapesOK`), nothing more.

| Theorem                                                | Statement                                                                                                                                                                                                                                                                          |
| ------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `strict_reading`                                       | For every shape array `Integrity` accepts: the scan accepts `cd` **if and only if** `cd` is the content of a value the shape describes.                                                                                                                                            |
| `scan_call_iff`                                        | For a function call (root: `lead` leading bytes, then a `Tuple` of parameters): the scan accepts `cd` iff $`\mathsf{cd} = \mathit{pre} \mathbin{+\!\!+} \mathsf{enc}(\vec a)`$ with $`\lvert\mathit{pre}\rvert = \mathit{lead}`$ and arguments $`\vec a`$ the parameters describe. |
| `faithful_reading`                                     | For every shape array `Integrity` accepts and every value it describes, on that value's calldata every location slot reads exactly the bytes the spec assigns to its component; a variant branch that does not fit is cleared.                                                     |
| `scanElement_good`                                     | What `Some` / `Every` read: after `scanArrayElement` at index $`k`$ of an array whose active range starts at `start`, the element's slots are where the spec puts element `start + k`.                                                                                             |
| `scanCap_accepts`, `scanCap_slot`, `scanElementC_slot` | The contract records only the shapes the rules read, and skips subtrees without any. It accepts the same calldata as a scan that records everything, and records the same location for every shape a rule reads, also after an element scan.                                       |
| `integrity_wf`                                         | Every shape array `Integrity` accepts lays out a tree whose root is a `Buffer`, that is well-formed (`WF`), and whose slot indices are distinct.                                                                                                                                   |
| `packed_children`                                      | For every shape array `Integrity` accepts, the block `Packer` records for each entry (`childOffset`, `childCount`) holds exactly its children, in order.                                                                                                                           |
| `packed_layout`                                        | For every shape array `Integrity` accepts, `Packer` gives each entry the `headWords` and `IS_INLINE` of its subtree, from which the scanner computes `inlineSize`, and sets `HAS_CAPTURED_DESCENDANT` exactly when a shape below it is read.                                       |

Here $`\mathsf{enc}`$ is the encoding of the Solidity ABI spec, transcribed
in `Spec.lean` without reference to Roles. "Describes" (`Desc`) is
structural: a `Word` describes any 32 bytes, a `Tuple` a tuple of values
its fields describe, an `Array` a list of values its element describes, a
normal `Buffer` (one child) nested calldata (leading bytes, then what its
child describes), an opaque or variant `Buffer` any `bytes`.

### What strict means

`strict_reading` is an equivalence, so everything that is not the standard
encoding is rejected. In particular the scan rejects:

- an offset that is not exactly where the previous tail ended (tails out of
  order, shared, or with gaps between them);
- a head shorter or longer than the type's head;
- a `bytes` length that runs past the data, or nonzero padding after it;
- an array count that does not match the elements that follow;
- trailing bytes after the parameters, at the top level and inside nested
  calldata.

Inside a variant `Buffer`, each branch is held to the same rule: it is
recorded only if the bytes are a standard encoding for it, and cleared
otherwise (`GoodVariants`: "set iff it fits").

### What faithful means

`Reads` says, node by node, that a `Calldata` operand on that node reads
`enc` of its component (word, tuple, array including its length word), or
the content of a `bytes` value (nested calldata included). Slots below an
`Array` hold the element last scanned; `scanElement_good` covers them.

## Transcription

`Captures.lean` transcribes `AbiScanner.sol` (`scanCap`), `Scanner.lean` is
the same scan recording every shape, about which the reading theorems are
stated. `Integrity.lean` transcribes
`Integrity._shapes`, and `Packer.lean` transcribes `Packer._layoutShapes` and
the child offsets of `_packShapes`. Deviations are listed in each file. The
ones worth knowing:

- **The shape tree, not the packed bytes.** The scanner model walks the tree
  `Packer` flattens (`build`: children of node `i` are the later nodes whose
  parent is `i`). `packed_children` and `packed_layout` prove that the
  fields `Packer` computes describe that tree, and
  `ConditionPacking.read_shape` that `packed/Shape.sol` reads them back
  from the buffer.
- **Arithmetic on `Nat`.** No operation in `AbiScanner` overflows for
  calldata under $`2^{255}`$ bytes; each bound is noted at the definition.
- **Unchecked reads.** The contract loads words without bounds checks. The
  model loads whatever is at that position; the agreement with the bounded
  scan proves that every load is inside the region.
- **No reverts.** `AbiScanner` only slices inside its region (checked
  before each slice), so reverts are not modeled. The differential test
  would show a revert as a mismatch.
- **40-bit locations.** `Location` packs offsets and lengths into 40 bits;
  calldata is far shorter (gas), so the model keeps `Nat`.

## Tests

- `test/formal/scanner.spec.ts`: `MockAbiScanner` (real `Packer` and
  `AbiScanner`) against the Lean driver on random shapes with none, some or
  all of them captured, their canonical calldata and corruptions of it (bytes flipped, offsets and lengths
  replaced, gaps inserted, trailing bytes, truncation). Compares the verdict
  and every slot, also after a failed scan, and every `scanArrayElement` on
  an accepted array. With `FORMAL_SEEDS=8 FORMAL_CASES=300`: 7,200 scans
  (3,913 accepted) and 1,668 element scans, no mismatch. Also checks that
  canonical calldata is always accepted.
- `test/formal/integrity.spec.ts`: `Evaluator.pack` against `shapesOK` on
  random shape arrays (valid trees, trees with one field changed or children
  added, random arrays). 1,200 arrays over 4 seeds: no mismatch.

A planted change in the Lean model was caught by each test (`scanner`:
accepting any tail offset at or after the cursor; `integrity`: allowing two
children under a variant branch).

```
cd formal && lake build      # proofs and the driver
cd .. && bun test test/formal             # differential tests
```

## Not covered

- **Value ranges within a word.** A `Word` describes any 32 bytes; the shape
  does not say `address`, `bool` or `uint8`. An `address` with nonzero upper
  bytes passes the scan. Solidity's decoder reverts on such input, so the
  target does not execute it. A target that masks instead of reverting
  (hand-written assembly) would read a different value than the rules see.
- **Leading bytes.** A normal `Buffer`'s leading bytes (the selector of
  nested calldata) are any `lead` bytes: the scan checks their length, not
  their value. Two variant branches with the same parameter layout both fit
  the same bytes. Telling functions apart is up to the rules (an `Equal` on
  the first four bytes).
- **Rule evaluation** is not part of this library: its theorems end at the
  location table. What `Engine` and the operators do with the slots is
  [`Evaluate`](../Evaluate/README.md), which builds on these theorems.
- **The packed buffer's bytes** are [`ConditionPacking`](../ConditionPacking/README.md):
  the fields `Packer` computes are proven here (`packed_children`,
  `packed_layout`), their byte encoding and read-back there.
