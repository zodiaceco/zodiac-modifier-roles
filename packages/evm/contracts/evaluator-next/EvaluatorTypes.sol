// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../IEvaluator.sol";

/**
 * @dev A condition, as `Unpacker` builds it and `Engine` evaluates it.
 *
 *      shapes  How calldata is ABI-encoded, one word per shape.
 *      rule    The checks to run over it.
 *
 */
struct Condition {
    bytes32[] shapes;
    Rule rule;
}

enum Encoding {
    Word,
    Buffer,
    Array,
    Tuple
}

enum Operator {
    // Leaves Pure
    Equal,
    GreaterThan,
    LessThan,
    Bitmask,
    // Containers
    And,
    Or,
    Some,
    Every,
    Slice,
    Call,
    // Leaves View
    WithinRatio,
    WithinAllowance
}

/**
 * @dev Node in a rule tree (`operands` = inputs, `children` = child checks).
 *
 *      operator        operands                    children
 *      And, Or         none                        1+ checks
 *      Some, Every     1+ Arrays                   1 element check (zipped in lockstep)
 *      Slice           Calldata, start [, end]     1 check (narrows shape in place)
 *      Call            target, data | sel, args..  1 check (with returnData in scope)
 *      Bitmask         value, mask, expected       none
 *      WithinRatio     4, 6, 8, or 10 operands     none
 *      WithinAllowance 2, 4, or 6 operands         none
 *      Comparisons     2 values                    none
 */
struct Rule {
    Operator operator;
    Operand[] operands;
    Rule[] children;
}

/**
 * @dev An input to a `Rule`'s `Operator`.
 *
 *      `Source` and `Interpretation` together determine how the value is read
 */
struct Operand {
    Source source;
    Interpretation i;
    uint16 index;
    bytes literal;
}

/**
 * @dev Where an `Operand`'s bytes come from:
 *
 *      Evaluated (0..3):
 *        Calldata    `shapes[index]`: unpacks the calldata pointer
 *        Length      `shapes[index]`: unpacks the calldata pointer for its
 *                    length (`Array` element count or `Buffer` byte length)
 *        ReturnData  `returnData[index]`: one 32-byte word of the enclosing `Call`
 *        Literal     fixed bytes copied into the `Operand` struct (.`literal`)
 *
 *      Patched (4..6, patched to `Literal` by `Unpacker`; `Engine` never sees these 3):
 *        From        `avatar()` of the Roles Core
 *        To          destination `to` of the call
 *        Value       `msg.value` of the call
 */
enum Source {
    // Indexed (0..2)
    Calldata,
    Length,
    ReturnData,
    // Inline (3)
    Literal,
    // Patched (4..6)
    From,
    To,
    Value
}

/**
 * @dev How an `Operand`'s bytes are read (`OperandValue`):
 *
 *      Raw   bytes as-is (exact 32 bytes when read as a word)
 *      Uint  1..32 bytes, right-aligned & zero-extended to uint256
 *      Int   1..32 bytes, right-aligned & sign-extended to int256
 */
enum Interpretation {
    Raw,
    Uint,
    Int
}

enum Status {
    Ok,
    /// Calldata does not match the shapes, or a check read a shape without a pointer.
    Malformed,
    /// No child of an `Or` passed.
    OrViolation,
    NotEqual,
    NotGreaterThan,
    NotLessThan,
    /// The Arrays of a `Some` or `Every` differ in length.
    ArrayLengthMismatch,
    /// The child of a `Some` passed for no element.
    SomeViolation,
    /// `(value & mask) != expected` in a `Bitmask`.
    BitmaskViolation,
    /// Reference amount is zero in `WithinRatio`.
    RatioZeroReference,
    /// Ratio below `minBps` in `WithinRatio`.
    RatioBelowMin,
    /// Ratio above `maxBps` in `WithinRatio`.
    RatioAboveMax,
    /// Pricing adapter address has no deployed code.
    PricingAdapterNotAContract,
    /// Pricing adapter staticcall reverted or missing `getPrice`.
    PricingAdapterReverted,
    /// Pricing adapter returned data length != 32 bytes.
    PricingAdapterInvalidResult,
    /// Pricing adapter returned a zero price.
    PricingAdapterZeroPrice,
    /// Allowance balance exceeded in `WithinAllowance`.
    AllowanceExceeded,
    /// `Call` target address has no deployed code.
    CallNotAContract,
    /// `Call` staticcall reverted.
    CallReverted,
    /// `Call` returned no data, or data that is not whole 32-byte words.
    CallInvalidResult
}

/// The shape violates structural rules (see `Condition`).
error IllFormedShape();

/// The rule violates structural rules (see `Rule`).
error IllFormedRule();

/// The `scopeConfig` pointer has no deployed code.
error PointerWithoutCode();

/// The packed condition buffer has an unrecognized format version.
error UnsupportedVersion();

/*//////////////////////////////////////////////////////////////
                              FLAT FORMS
//////////////////////////////////////////////////////////////*/

/// @dev `shapes` and `rule` in breadth-first order, each entry with the
///      index of its parent.
struct ConditionFlat {
    AbiShapeFlat[] shapes;
    RuleFlat[] rule;
}

struct AbiShapeFlat {
    uint16 parent;
    Encoding encoding;
    uint16 leadingBytes;
}

struct RuleFlat {
    uint16 parent;
    Operator operator;
    Operand[] operands;
}

/// @dev Evaluation state threaded through `Engine`: `core` exposes
///      `accruedAllowance`, `consumptions` tracks allowance updates, and
///      `captures` holds the values in scope.
struct Context {
    address core;
    Consumption[] consumptions;
    Captures captures;
}

/// @dev Values in scope for a rule: `shapes` holds the shapes and their
///      pointers into calldata (see `Shape`), and `returnData` holds the
///      nearest enclosing `Call`'s return words.
struct Captures {
    bytes32[] shapes;
    bytes32[] returnData;
}
