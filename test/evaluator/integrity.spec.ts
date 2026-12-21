import assert from "node:assert/strict";
import { describe, it } from "node:test";

function unimplemented() {
  assert.fail("Integrity test not implemented");
}

describe("Integrity", () => {
  describe("§1 Validation outcome", () => {
    it(
      "reverts with IllFormedShape for invalid shapes and a valid rule",
      unimplemented,
    );
    it(
      "reverts with IllFormedShape when both shapes and rule are invalid",
      unimplemented,
    );
    it(
      "reverts with IllFormedRule for valid shapes and an invalid rule",
      unimplemented,
    );
    it(
      "accepts a well-formed condition without consulting transaction inputs or external state",
      unimplemented,
    );
    it(
      "rejects empty tables as IllFormedShape even though empty packed bytes mean unrestricted",
      unimplemented,
    );
  });

  describe("§2.1 Shapes (IllFormedShape)", () => {
    describe("S-01 Shape count", () => {
      it("rejects an empty shape table", unimplemented);
      it("accepts a single root", unimplemented);
      it("accepts 65,535 shapes", unimplemented);
      it("rejects 65,536 shapes", unimplemented);
    });

    describe("S-02 Root parent", () => {
      it("accepts parent zero on the root shape", unimplemented);
      it("rejects a nonzero parent on the root shape", unimplemented);
    });

    describe("S-03 Backward parent references", () => {
      it("accepts a parent immediately before its child", unimplemented);
      it("rejects a non-root shape that references itself", unimplemented);
      it("rejects a parent later in the shape table", unimplemented);
      it("rejects a parent outside the shape table", unimplemented);
    });

    describe("S-04 Breadth-first order", () => {
      it(
        "accepts equal and increasing parent indices, including gaps",
        unimplemented,
      );
      it(
        "rejects a decreasing parent index even when all parents precede their children",
        unimplemented,
      );
    });

    describe("S-05 Root encoding", () => {
      it("accepts opaque, normal and variant Buffer roots", unimplemented);
      it("rejects Word, Tuple and Array roots", unimplemented);
    });

    describe("S-06 Children (T-ENC)", () => {
      it("accepts a Word with no children", unimplemented);
      it("rejects a Word with children", unimplemented);
      it("accepts a childless Buffer as opaque", unimplemented);
      it("accepts a normal Buffer with one Word or Tuple", unimplemented);
      it("rejects a Buffer with a single Buffer or Array child", unimplemented);
      it(
        "accepts a variant Buffer with exactly two Buffer branches",
        unimplemented,
      );
      it(
        "accepts opaque, normal and nested variant branches together",
        unimplemented,
      );
      it(
        "rejects a Word, Tuple or Array anywhere among variant branches",
        unimplemented,
      );
      it("rejects an empty Tuple", unimplemented);
      it("accepts a Tuple with a single child", unimplemented);
      it(
        "accepts Word, Buffer, Tuple and Array fields together in a Tuple",
        unimplemented,
      );
      it(
        "accepts one Word, Buffer, Tuple or Array as the element of an Array",
        unimplemented,
      );
      it("rejects an Array with no element shape", unimplemented);
      it("rejects an Array with multiple element shapes", unimplemented);
      it(
        "accepts more than 256 Array shapes within the shape count limit",
        unimplemented,
      );
    });

    describe("S-07 leadingBytes (T-ENC)", () => {
      it(
        "accepts zero leadingBytes on every encoding and Buffer kind",
        unimplemented,
      );
      it(
        "accepts leadingBytes up to 65,535 on root and nested normal Buffers",
        unimplemented,
      );
      it("rejects nonzero leadingBytes on an opaque Buffer", unimplemented);
      it("rejects nonzero leadingBytes on a variant Buffer", unimplemented);
      it(
        "rejects nonzero leadingBytes on a Word, Tuple or Array",
        unimplemented,
      );
    });
  });

  describe("§2.2 Rule tree (IllFormedRule)", () => {
    describe("R-01 Rule count", () => {
      it("rejects an empty rule table", unimplemented);
      it("accepts a single rule", unimplemented);
      it("accepts 65,535 rules", unimplemented);
      it("rejects 65,536 rules", unimplemented);
    });

    describe("R-02 Root parent", () => {
      it("accepts parent zero on the root rule", unimplemented);
      it("rejects a nonzero parent on the root rule", unimplemented);
    });

    describe("R-03 Backward parent references", () => {
      it("accepts a parent immediately before its child", unimplemented);
      it("rejects a non-root rule that references itself", unimplemented);
      it("rejects a parent later in the rule table", unimplemented);
      it("rejects a parent outside the rule table", unimplemented);
    });

    describe("R-04 Breadth-first order", () => {
      it(
        "accepts equal and increasing parent indices, including gaps",
        unimplemented,
      );
      it(
        "rejects a decreasing parent index even when all parents precede their children",
        unimplemented,
      );
    });

    describe("R-05 Total operand count", () => {
      it("accepts 65,535 operands across rules", unimplemented);
      it(
        "rejects 65,536 operands even when each rule has at most 255",
        unimplemented,
      );
    });

    describe("R-06 Per-rule operand count", () => {
      it("accepts 255 operands on one rule", unimplemented);
      it("rejects 256 operands on any one rule", unimplemented);
    });

    describe("R-07 Operator signatures (T-OP)", () => {
      it("accepts Equal and NotEqual leaves with two operands", unimplemented);
      it(
        "accepts GreaterThan and LessThan leaves with two operands",
        unimplemented,
      );
      it(
        "rejects children or a non-binary operand count on any comparison",
        unimplemented,
      );
      it("accepts a Bitmask leaf with three operands", unimplemented);
      it(
        "rejects children or any other operand count on Bitmask",
        unimplemented,
      );
      it(
        "accepts And and Or with one or more children and no operands",
        unimplemented,
      );
      it("rejects And and Or with no children", unimplemented);
      it("rejects operands on And and Or", unimplemented);
      it(
        "accepts Some and Every with one child and 1 to 255 operands",
        unimplemented,
      );
      it("rejects Some and Every with no operands", unimplemented);
      it(
        "accepts Slice with one child and two or three operands",
        unimplemented,
      );
      it(
        "rejects Slice with fewer than two or more than three operands",
        unimplemented,
      );
      it("rejects Call with zero or one operand", unimplemented);
      it(
        "treats Call with one child and exactly two operands as raw",
        unimplemented,
      );
      it(
        "treats Call with one child and 3 to 255 operands as encoded",
        unimplemented,
      );
      it(
        "rejects zero or multiple children on Some, Every and Slice",
        unimplemented,
      );
      it(
        "rejects zero or multiple children on raw and encoded Call",
        unimplemented,
      );
      it(
        "accepts WithinAllowance leaves with 2, 4 or 6 operands",
        unimplemented,
      );
      it(
        "rejects children or any other operand count on WithinAllowance",
        unimplemented,
      );
      it(
        "accepts WithinRatio leaves with 4, 6, 8 or 10 operands",
        unimplemented,
      );
      it(
        "rejects children or any other operand count on WithinRatio",
        unimplemented,
      );
    });
  });

  describe("§2.3 Operands and literals (IllFormedRule)", () => {
    describe("O-01 Literal payload length", () => {
      it("accepts a 65,535-byte Literal", unimplemented);
      it("rejects a 65,536-byte Literal even at offset zero", unimplemented);
    });

    describe("O-02 Literal pool offsets", () => {
      it(
        "starts the first Literal at offset zero and skips non-Literal operands",
        unimplemented,
      );
      it("counts each two-byte prefix even for empty payloads", unimplemented);
      it(
        "accepts a final prefix at offset 65,535 even when the pool ends beyond it",
        unimplemented,
      );
      it(
        "rejects a prefix at offset 65,536 within the same rule",
        unimplemented,
      );
      it(
        "rejects a prefix past 65,535 after accumulating literals across earlier rules",
        unimplemented,
      );
    });

    describe("O-03 Unused fields (T-SRC)", () => {
      it("accepts nonzero shape indices on Calldata and Length", unimplemented);
      it(
        "accepts a ReturnData word index beyond the shape table",
        unimplemented,
      );
      it(
        "rejects a nonzero index on Literal, From, To or Value",
        unimplemented,
      );
      it(
        "rejects nonempty literal bytes on Calldata, Length or ReturnData",
        unimplemented,
      );
      it("rejects nonempty literal bytes on From, To or Value", unimplemented);
    });

    describe("O-04 Sources and interpretations (T-SRC and T-OP)", () => {
      it(
        "admits Raw, Uint and Int for Calldata, Length, ReturnData, Literal, From, To and Value on unrestricted slots",
        unimplemented,
      );
      it(
        "accepts any source as Raw bytes or Uint or Int words on both sides of Equal and NotEqual",
        unimplemented,
      );
      it(
        "accepts any source as Uint or Int words on both sides of GreaterThan and LessThan",
        unimplemented,
      );
      it(
        "rejects Raw on either side of GreaterThan or LessThan",
        unimplemented,
      );
      it(
        "accepts any Raw source for Bitmask value, mask and expected",
        unimplemented,
      );
      it("rejects Uint and Int in each Bitmask slot", unimplemented);
      it("accepts Raw Calldata in every Some and Every slot", unimplemented);
      it(
        "rejects other sources or interpretations even in later Some and Every slots",
        unimplemented,
      );
      it("requires Raw Calldata for the Slice target", unimplemented);
      it(
        "accepts any source as Raw, Uint or Int for Slice start and optional end",
        unimplemented,
      );
      it(
        "accepts any source as Raw, Uint or Int for raw and encoded Call targets",
        unimplemented,
      );
      it("accepts any Raw source as raw Call data", unimplemented);
      it("rejects Uint and Int as raw Call data", unimplemented);
      it(
        "accepts Raw Calldata and Literal selectors on encoded Call",
        unimplemented,
      );
      it(
        "rejects Length, ReturnData, From, To and Value selectors on encoded Call",
        unimplemented,
      );
      it("rejects Uint and Int selectors on encoded Call", unimplemented);
      it(
        "accepts any source as Raw bytes or Uint or Int words for every encoded Call argument from slot 2 onward",
        unimplemented,
      );
      it(
        "accepts any source as Raw, Uint or Int for the WithinAllowance key and amount",
        unimplemented,
      );
      it(
        "accepts any source as Raw, Uint or Int for WithinAllowance inputDecimals, balanceDecimals and adapter",
        unimplemented,
      );
      it(
        "accepts only Raw from any source for WithinAllowance params",
        unimplemented,
      );
      it(
        "accepts any source as Raw, Uint or Int for WithinRatio referenceAmount, relativeAmount, minRatio and maxRatio",
        unimplemented,
      );
      it(
        "accepts any source as Raw, Uint or Int for WithinRatio refDecimals, relDecimals, refAdapter and relAdapter",
        unimplemented,
      );
      it(
        "accepts only Raw from any source for WithinRatio refParams and relParams",
        unimplemented,
      );
    });

    describe("O-05 Literal lengths by interpretation and reader", () => {
      it(
        "accepts empty and multiword Raw literals on bytes readers, including Raw wordOrBytes slots",
        unimplemented,
      );
      it(
        "accepts 1 through 32 bytes for Uint and Int literals, including numeric wordOrBytes slots",
        unimplemented,
      );
      it("rejects empty and 33-byte Uint and Int literals", unimplemented);
      it(
        "requires exactly 32 Raw bytes for a word reader such as allowanceKey",
        unimplemented,
      );
      it(
        "requires exactly 32 Raw bytes for uint readers on amounts, ratios and decimals",
        unimplemented,
      );
      it(
        "requires exactly 32 Raw bytes for int readers on Slice bounds",
        unimplemented,
      );
      it(
        "requires exactly 32 Raw bytes for address readers on Call targets and adapters",
        unimplemented,
      );
      it("accepts a four-byte encoded Call selector", unimplemented);
      it("rejects shorter and longer encoded Call selectors", unimplemented);
    });

    describe("O-06 Literal conversion and reference amount", () => {
      it("decodes Raw and Uint as unsigned big-endian integers", unimplemented);
      it(
        "sign-extends Int from the high bit of the first byte at the actual literal width",
        unimplemented,
      );
      it(
        "accepts negative Int literals on word readers, including numeric comparisons and encoded Call arguments",
        unimplemented,
      );
      it(
        "accepts Raw and Uint literals at or above 2^255 as the WithinAllowance key",
        unimplemented,
      );
      it(
        "accepts zero and the uint256 maximum on uint readers other than referenceAmount",
        unimplemented,
      );
      it("rejects negative Int literals on uint readers", unimplemented);
      it(
        "accepts the int256 minimum and maximum on int readers",
        unimplemented,
      );
      it(
        "rejects Raw and Uint literals at or above 2^255 on int readers",
        unimplemented,
      );
      it(
        "accepts zero and 2^160 - 1 for Call targets and adapter addresses",
        unimplemented,
      );
      it("rejects negative and 2^160 or larger addresses", unimplemented);
      it(
        "rejects a 20-byte Int address with its high bit set but accepts the same bytes prefixed with 0x00",
        unimplemented,
      );
      it(
        "accepts a zero adapter in WithinAllowance slot 4 and WithinRatio slots 6 and 8",
        unimplemented,
      );
      it(
        "rejects a zero WithinRatio referenceAmount in every interpretation and width",
        unimplemented,
      );
      it(
        "accepts a positive WithinRatio referenceAmount with zero relativeAmount",
        unimplemented,
      );
      it("defers non-Literal reference amounts to evaluation", unimplemented);
    });
  });

  describe("§2.4 Cross-tree rules and scoping (IllFormedRule)", () => {
    describe("C-01 Shape indices", () => {
      it(
        "accepts the root and last valid shape index for Calldata and Length",
        unimplemented,
      );
      it(
        "rejects Calldata at or beyond the shape count, including location slots",
        unimplemented,
      );
      it("rejects Length at or beyond the shape count", unimplemented);
    });

    describe("C-02 Location targets", () => {
      it("accepts Array targets in every Some and Every slot", unimplemented);
      it(
        "rejects Word, Buffer and Tuple targets in any Some or Every slot",
        unimplemented,
      );
      it("accepts Word, Buffer and Array targets for Slice", unimplemented);
      it("rejects a Tuple target for Slice", unimplemented);
    });

    describe("C-03 Shape restrictions by source and reader", () => {
      it(
        "accepts Length of Buffer and Array as Raw, Uint or Int",
        unimplemented,
      );
      it(
        "accepts Length(Array) in GreaterThan, Slice bounds and WithinAllowance amount despite their Calldata encoding restrictions",
        unimplemented,
      );
      it(
        "rejects Length of Word and Tuple under every interpretation",
        unimplemented,
      );
      it(
        "accepts Raw bytes from Word, Buffer, Tuple and unsliced Array",
        unimplemented,
      );
      it("accepts Uint and Int Calldata from Word and Buffer", unimplemented);
      it(
        "rejects Uint and Int Calldata from Tuple and Array even on wordOrBytes slots",
        unimplemented,
      );
      it(
        "restricts word, uint, int and address readers to Word and Buffer even for Raw Calldata",
        unimplemented,
      );
      it(
        "rejects a single-word Tuple and an empty Array as scalar sources",
        unimplemented,
      );
      it(
        "allows only Word and Buffer for Calldata selectors subject to the four-byte length check",
        unimplemented,
      );
    });

    describe("C-04 Comparison interpretations", () => {
      it(
        "accepts matching Raw, Uint or Int interpretations for Equal and NotEqual",
        unimplemented,
      );
      it(
        "rejects mixed interpretations for Equal and NotEqual in either order",
        unimplemented,
      );
      it(
        "accepts matching Uint or Int interpretations for GreaterThan and LessThan",
        unimplemented,
      );
      it(
        "rejects mixed Uint and Int for GreaterThan and LessThan in either order",
        unimplemented,
      );
    });

    describe("C-05 Array element scope", () => {
      it(
        "allows references to an Array itself without iterating it",
        unimplemented,
      );
      it(
        "rejects Calldata for an element or deeper descendant outside iteration",
        unimplemented,
      );
      it(
        "rejects Length for a nested Buffer or Array outside iteration",
        unimplemented,
      );
      it(
        "allows Calldata and Length below every Array targeted by an enclosing Some or Every",
        unimplemented,
      );
      it(
        "requires iteration over every Array ancestor of a nested reference",
        unimplemented,
      );
      it(
        "rejects Slice on an element and Some or Every on an inner Array outside iteration of the outer Array",
        unimplemented,
      );
      it(
        "preserves element scope through intervening And, Or, Slice and Call rules",
        unimplemented,
      );
      it(
        "accepts element reads while iterating the 257th Array",
        unimplemented,
      );
      it(
        "rejects element reads from the 257th Array when only the first Array is being iterated",
        unimplemented,
      );
      it(
        "rejects targeting an Array and its descendant in the same iteration without an outer scope",
        unimplemented,
      );
      it(
        "does not extend iteration scope to siblings or grant it through Slice",
        unimplemented,
      );
    });

    describe("C-06 Nested iteration", () => {
      it(
        "rejects Some or Every re-iterating an Array active under either operator",
        unimplemented,
      );
      it(
        "detects overlap in later operands even across intervening rules",
        unimplemented,
      );
      it(
        "accepts nested iteration over distinct Arrays and sibling iterations over the same Array",
        unimplemented,
      );
      it("rejects nested re-iteration of the 257th Array", unimplemented);
      it(
        "allows iteration of the 257th Array inside iteration of the first Array",
        unimplemented,
      );
    });

    describe("C-07 Distinct iteration operands", () => {
      it(
        "accepts distinct Array indices with identical encodings in Some and Every",
        unimplemented,
      );
      it(
        "rejects duplicate Array indices in Some, including nonadjacent duplicates",
        unimplemented,
      );
      it(
        "rejects duplicate Array indices in Every, including nonadjacent duplicates",
        unimplemented,
      );
    });

    describe("C-08 Sliced Array reads", () => {
      it(
        "rejects byte reads of an Array sliced by any enclosing Slice",
        unimplemented,
      );
      it(
        "allows a sliced Array as a Some, Every or nested Slice target",
        unimplemented,
      );
      it("allows Length of an actively sliced Array", unimplemented);
      it(
        "allows byte reads of other Arrays and of the same Array in a sibling subtree",
        unimplemented,
      );
      it("allows byte reads of sliced Words and Buffers", unimplemented);
    });

    describe("C-09 ReturnData scope", () => {
      it(
        "rejects ReturnData outside a Call and in a sibling of a Call",
        unimplemented,
      );
      it(
        "rejects ReturnData in a Call's own operands without an enclosing Call",
        unimplemented,
      );
      it(
        "accepts ReturnData in direct and deeper descendants of raw and encoded Calls",
        unimplemented,
      );
      it(
        "allows a nested Call to use ReturnData from an enclosing Call",
        unimplemented,
      );
    });

    describe("C-10 Calldata length compatibility", () => {
      it(
        "allows arbitrary lengths on bytes readers and exempts location readers",
        unimplemented,
      );
      it(
        "requires a possible 32-byte length on Raw word, uint, int and address slots",
        unimplemented,
      );
      it(
        "requires a possible length from 1 to 32 on Uint and Int word-converting slots",
        unimplemented,
      );
      it(
        "accepts a 32-byte Word for scalar reads and rejects it as an unsliced selector",
        unimplemented,
      );
      it(
        "allows lengths from 0 to 32 for an actively sliced Word, including a four-byte selector",
        unimplemented,
      );
      it(
        "rejects a Word or fixed-size normal Buffer as a selector when only a sibling branch slices it to four bytes",
        unimplemented,
      );
      it(
        "rejects a 36-byte normal Buffer as its own Slice start or end before the slice takes effect",
        unimplemented,
      );
      it(
        "allows any length for opaque, variant and actively sliced Buffers",
        unimplemented,
      );
      it(
        "accepts scalar reads of a normal Buffer with zero leadingBytes wrapping a Word or a one-word static Tuple",
        unimplemented,
      );
      it(
        "rejects scalar reads of a normal Buffer when leading bytes or multiple static words push its size above 32",
        unimplemented,
      );
      it(
        "rejects scalar reads of a normal Buffer with a dynamic Tuple payload",
        unimplemented,
      );
      it(
        "rejects a normal unsliced Buffer as a selector even with four leading bytes",
        unimplemented,
      );
      it(
        "requires just one compatible length even if other runtime lengths would fail",
        unimplemented,
      );
    });

    describe("C-11 Bitmask lengths and literal consistency", () => {
      it(
        "accepts a common length of one byte across value, mask and expected",
        unimplemented,
      );
      it("rejects operands whose only common length is zero", unimplemented);
      it("rejects a length mismatch in any of the three slots", unimplemented);
      it("uses the exact payload length of each Literal", unimplemented);
      it(
        "uses 32 bytes for Length, ReturnData, From, To and Value",
        unimplemented,
      );
      it(
        "uses 32 bytes for an unsliced Word and at most 32 for a sliced Word",
        unimplemented,
      );
      it(
        "counts all inline words recursively for static Tuples",
        unimplemented,
      );
      it(
        "allows Array lengths of 32 plus any nonnegative multiple of 32",
        unimplemented,
      );
      it(
        "rejects a 31-byte or 33-byte literal mask for an Array",
        unimplemented,
      );
      it(
        "counts each dynamic child as one head word and requires at least one tail word for a dynamic Tuple",
        unimplemented,
      );
      it(
        "counts a nested dynamic Tuple as one head word even when its own head spans multiple words",
        unimplemented,
      );
      it(
        "rejects misaligned lengths and lengths below the dynamic Tuple minimum",
        unimplemented,
      );
      it(
        "adds leadingBytes to the exact static payload size of a normal Buffer",
        unimplemented,
      );
      it(
        "adds leadingBytes to the minimum and each possible word increment of a dynamic normal Buffer",
        unimplemented,
      );
      it(
        "rejects a dynamic normal Buffer with 4 leading bytes paired with an Array or dynamic Tuple because their lengths differ modulo 32",
        unimplemented,
      );
      it(
        "rejects dynamic normal Buffers with 4 and 8 leading bytes even when the third operand allows any length",
        unimplemented,
      );
      it(
        "accepts normal Buffers with 4 and 36 leading bytes and one-word dynamic Tuple heads sharing lengths 100, 132 and beyond",
        unimplemented,
      );
      it(
        "accepts arbitrary positive lengths for opaque, variant and actively sliced Buffers",
        unimplemented,
      );
      it(
        "accepts literal expected bits equal to or a subset of the literal mask",
        unimplemented,
      );
      it(
        "rejects an expected bit outside the literal mask in any byte",
        unimplemented,
      );
      it(
        "defers bit consistency when either mask or expected is not a Literal",
        unimplemented,
      );
    });

    describe("C-12 Slice bounds", () => {
      it(
        "accepts equal or increasing same-sign literal bounds on variable-length targets",
        unimplemented,
      );
      it(
        "rejects reversed nonnegative literal bounds, treating zero as nonnegative",
        unimplemented,
      );
      it(
        "rejects reversed negative literal bounds even when the target length is unknown",
        unimplemented,
      );
      it(
        "defers mixed-sign ordering for variable-length targets, including Arrays",
        unimplemented,
      );
      it(
        "accepts literal starts at -L and L with or without an end on a fixed-length target",
        unimplemented,
      );
      it(
        "rejects a literal start below -L or above L even with an omitted or dynamic end",
        unimplemented,
      );
      it(
        "accepts literal ends at -L and L on a fixed-length target",
        unimplemented,
      );
      it(
        "rejects a literal end below -L or above L even with a dynamic start",
        unimplemented,
      );
      it(
        "accepts mixed-sign bounds that normalize to equal or increasing offsets",
        unimplemented,
      );
      it(
        "rejects a negative start that normalizes past a nonnegative end",
        unimplemented,
      );
      it(
        "rejects a nonnegative start past a normalized negative end",
        unimplemented,
      );
      it(
        "uses 32 for an unsliced Word and includes leadingBytes for a fixed-size normal Buffer",
        unimplemented,
      );
      it(
        "uses the full length of a normal Buffer with 65,535 leading bytes and a two-word static Tuple without truncating 65,599 to uint16",
        unimplemented,
      );
      it(
        "defers magnitude and mixed-sign ordering checks for a normal Buffer wrapping a dynamic Tuple",
        unimplemented,
      );
      it(
        "does not assume the original fixed length inside another Slice of the same Word or Buffer",
        unimplemented,
      );
      it(
        "rejects bounds outside [-L, L] on a Word or fixed-size Buffer even when a sibling branch slices the same shape",
        unimplemented,
      );
    });

    describe("C-13 WithinRatio bounds", () => {
      it(
        "accepts equal or increasing positive literal minRatio and maxRatio",
        unimplemented,
      );
      it(
        "rejects a positive literal minRatio above a positive literal maxRatio",
        unimplemented,
      );
      it(
        "rejects an unsigned minRatio at or above 2^255 when maxRatio is 1",
        unimplemented,
      );
      it(
        "compares positive ratio bounds by decoded value across mixed Raw, Uint and Int interpretations",
        unimplemented,
      );
      it(
        "allows zero to disable either bound independently or both together",
        unimplemented,
      );
      it(
        "defers ordering when either ratio bound is not a Literal",
        unimplemented,
      );
    });

    describe("C-14 Units decimal difference", () => {
      it(
        "accepts an absolute difference up to 77 in WithinAllowance slots 2 and 3",
        unimplemented,
      );
      it(
        "rejects a difference of 78 or more in either direction with 4 or 6 WithinAllowance operands",
        unimplemented,
      );
      it(
        "accepts an absolute difference up to 77 in WithinRatio slots 4 and 5",
        unimplemented,
      );
      it(
        "rejects a difference of 78 or more in either direction with 6, 8 or 10 WithinRatio operands",
        unimplemented,
      );
      it(
        "compares the difference without wraparound even at the uint256 maximum",
        unimplemented,
      );
      it(
        "skips the difference check when decimals are absent or either decimal is not a Literal",
        unimplemented,
      );
    });
  });
});
