// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Consumption} from "../IEvaluator.sol";

/*
 * A condition splits into two trees:
 *
 *   shapes  Describe how calldata is ABI-encoded.
 *   rule    Evaluates checks over operands (calldata, literals, or context).
 *
 * `shapes` holds one word per shape and stays the way `Unpacker` lays it
 * out: the pointer to where a shape is found in calldata is packed into the
 * shape's own word (see `Shape`).
 *
 * Evaluation runs in two passes: `AbiScanner.scan` walks `shapes` over
 * calldata, checking canonical layout and packing the pointer of every
 * top-level shape; `Engine` then walks `rule` over those shapes, calling
 * `AbiScanner.scanArrayElement` on demand to pack the pointers of each
 * iterated Array element.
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
 * @dev A value read by a `Rule` operator, resolved according to `source`:
 *
 *      Calldata    Calldata the shape at `index` points at.
 *      Literal     Fixed bytes configured in the rule (`literal`).
 *      ReturnData  32-byte word `index` of the enclosing `Call`'s returnData.
 *      From        `avatar()` of the Roles Core (32-byte word).
 *      To          Destination `to` of the call (32-byte word).
 *      Value       `msg.value` of the call (32-byte word).
 *
 *      `Unpacker` turns `From`, `To`, and `Value` into `Literal`s, so
 *      `Engine` only sees the first three.
 */
struct Operand {
    Source source;
    uint16 index; /// @dev Source.Calldata shape index or Source.ReturnData word index
    bytes literal; /// @dev only Source.Literal
    Interpretation i;
}

enum Source {
    Calldata,
    ReturnData,
    Literal,
    // Patched to `Literal` during `Unpacker.unpack`; never seen by `Engine`
    From, // the avatar
    To,
    Value
}

enum Interpretation {
    /// Raw bytes as-is.
    Raw,
    /// 1..32 bytes right-aligned & zero-extended to uint256.
    Uint,
    /// 1..32 bytes right-aligned & sign-extended to int256.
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

/*//////////////////////////////////////////////////////////////
                              FLAT FORMS
//////////////////////////////////////////////////////////////*/

/// @dev `shapes` and `rule` in breadth-first order, each entry with the
///      index of its parent. A `Calldata` operand reads the shape at its
///      `index` in `shapes`.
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
