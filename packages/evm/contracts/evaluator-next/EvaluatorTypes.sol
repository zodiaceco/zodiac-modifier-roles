// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Consumption} from "../IEvaluator.sol";

/*
 * A condition splits into two trees:
 *
 *   shape  Describes how calldata is ABI-encoded and which slices to capture.
 *   rule   Evaluates checks over operands (captures, literals, or context).
 *
 * Evaluation runs in two passes: `AbiScanner.scan` walks `shape` over
 * calldata and records top-level `Span`s (plus a shape index for element
 * scans); `Engine` then walks `rule` over those captures, calling
 * `AbiScanner.scanElement` on demand for Array elements.
 */

struct Condition {
    AbiShape shape;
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
 * @dev Node in a calldata shape tree (root is always a lengthless `Buffer`).
 *
 *      encoding  children                             captures
 *      Word      none                                 32-byte word
 *      Tuple     1+ fields                            heads + tails
 *      Array     1 element                            count + heads + tails
 *      Buffer    none (opaque)                        payload (no length/padding)
 *                1 Tuple at [leadingBytes:] (normal)  payload (incl. leadingBytes)
 *                2+ opaque/normal Buffers (variant)   payload
 */
struct AbiShape {
    Encoding encoding;
    uint256 leadingBytes; /// @dev only Encoding.Buffer
    uint8 captureId;
    AbiShape[] children;
}

/**
 * @dev Node in a rule tree (`operands` = inputs, `children` = child checks).
 *
 *      operator        operands                    children
 *      And, Or         none                        1+ checks
 *      Some, Every     1+ captured Arrays          1 element check (zipped in lockstep)
 *      Slice           Capture, start [, end]      1 check (narrows capture in place)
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
 *      Capture     Calldata slice tagged with `captureId` in `shape`.
 *      Literal     Fixed bytes configured in the rule (`literal`).
 *      ReturnData  32-byte word `captureId` of the enclosing `Call`'s returnData.
 *      From        `avatar()` of the Roles Core (32-byte word).
 *      To          Destination `to` of the call (32-byte word).
 *      Value       `msg.value` of the call (32-byte word).
 */
struct Operand {
    Source source;
    uint8 captureId; /// @dev Source.Capture ID or Source.ReturnData word index
    bytes literal; /// @dev only Source.Literal
    Interpretation i;
}

enum Source {
    Capture,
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
    /// Calldata does not match the shape, or a check read an uncaptured span.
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

/// The shape violates structural rules (see `AbiShape` and `Condition`).
error IllFormedShape();

/// The rule violates structural rules (see `Rule`).
error IllFormedRule();

/// The `scopeConfig` pointer has no deployed code.
error PointerWithoutCode();

/*//////////////////////////////////////////////////////////////
                              FLAT FORMS
//////////////////////////////////////////////////////////////*/

struct ConditionFlat {
    AbiShapeFlat[] shape;
    RuleFlat[] rule;
}

struct AbiShapeFlat {
    uint16 parent;
    Encoding encoding;
    uint16 leadingBytes;
    uint8 captureId;
}

struct RuleFlat {
    uint16 parent;
    Operator operator;
    Operand[] operands;
}

/// @dev Packed calldata slice; zero means "not captured" (see `Spans.sol`).
type Span is uint256;

/// @dev Result of `AbiScanner.scan`, indexed by capture ID (slot 0 unused):
///      `spans` holds the captured slices, `shapes` maps each capture ID to
///      its shape node for `AbiScanner.scanElement`, and `returnData` holds
///      the nearest enclosing `Call`'s return words.
struct Captures {
    Span[] spans;
    AbiShape[] shapes;
    bytes32[] returnData;
}

struct Context {
    address core;
    Consumption[] consumptions;
}
