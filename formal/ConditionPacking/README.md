# Condition packing

Lean: `ConditionPacking/Certainty.lean`, `Main.lean` (and
`DecoderFaithfulness/Packer.lean`)

`Evaluator.pack` runs `Integrity`, then `Packer.pack`; Core stores the bytes
unchecked. At evaluation, `Unpacker` and the `packed/*` libraries read them in
place. These theorems prove that what they read is the condition `Integrity`
accepted, so the evaluation theorems apply to every condition packed this
way. The SDK packs on the client instead; that its `checkAndPack` returns the
same bytes is [`CheckAndPack`](../CheckAndPack/README.md).

## `Evaluator.pack`

`pack` models `Evaluator.pack` on its ABI-decoded argument (`InputOK`: the
`uint16` fields fit; the enums are in range by type).

| Theorem                     | Statement                                                                                                                                                                                                                                                                                                                                                                                                              |
| --------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `pack_certain`              | If `pack` returns bytes `b`, then for any memory after `b`: reading the shapes from the root gives `build ns 0`, reading the rules from the root gives `buildR (normRules rs) 0`, the capture flags are those the rules imply (`capOf`), and `integrityOK ns (normRules rs)`. These are the trees and the hypothesis of `evaluate_faithful`, `strict_reading` and `roles_authorizes_only_permitted` (`Stored.ofPack`). |
| `packable_of_integrity`     | A condition `Integrity` accepts meets every order and width the readers rely on (`Packable`).                                                                                                                                                                                                                                                                                                                          |
| `pack_shapes`, `pack_rules` | The two read-backs, by induction over the trees, from the entry theorems below.                                                                                                                                                                                                                                                                                                                                        |
| `integrity_norm`            | `Integrity` accepts `normRules rs`: `rs` with the fields the format does not store (the index of a `Literal` or context operand, the bytes of a non-`Literal`) set to zero. `Integrity` never reads them.                                                                                                                                                                                                              |

## Entries

For every condition `Packable` describes (`Integrity`'s shape check,
breadth-first rules, and the field widths `Integrity` and ABI decoding of
`pack`'s argument enforce), and any memory after the buffer:

| Theorem           | Statement                                                                                                                                                                                                                   |
| ----------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `read_header`     | The header gives the format version, the three counts and the section pointers. `HAS_FROM` is set exactly when some operand reads `From`, so `Unpacker` fetches the avatar exactly when a rule needs it.                    |
| `read_shape`      | Each shape entry reads back its encoding, leading bytes, `inlineSize` (the subtree's, `packed_layout`), child count, child offset and capture flags. The block it points to holds exactly its children (`packed_children`). |
| `read_rule`       | Each rule entry reads back its operator, a child block that is exactly its children, and an operand block that is exactly its operands.                                                                                     |
| `read_operand`    | Each operand reads back its source, interpretation and index. For a `Literal`, the offset leads `LiteralLib` to exactly its length and bytes.                                                                               |
| `packed_children` | Under `Integrity`'s breadth-first order, the child block `_packShapes` records holds exactly the node's children (also used for rules).                                                                                     |
| `packed_layout`   | `_layoutShapes`' loop gives each shape the child count, `headWords`, `IS_INLINE` and `HAS_CAPTURED_DESCENDANT` of its subtree.                                                                                              |
| `packBufFast_eq`  | The test driver's fast layout gives the same buffer as the transcription (whose loop transcription is exponential to evaluate).                                                                                             |

## Transcription

`Pack.lean` transcribes `Packer.pack` (plain `abi.encodePacked`
concatenation) and the readers: each `mload`s 32 bytes at an entry and cuts a
field out with `shr` / `and` / `byte`. `Bytes.lean` proves that such a cut is
the big-endian value of the bytes at that position (`cut_eq`). Memory after
the buffer is arbitrary (`junk`), since the readers' 32-byte loads run past
the last entries.

The scanner relies on the capture flags (`IS_CAPTURED`,
`HAS_CAPTURED_DESCENDANT`) to decide what to record, so `pack_certain` covers
them. Of the header flags the evaluator reads only `HAS_FROM`; the other four
are transcribed and tested, and no theorem depends on them.

## Tests

`test/formal/sdk.spec.ts` compares `Evaluator.pack` with the Lean packing,
byte for byte (see [`CheckAndPack`](../CheckAndPack/README.md)).
