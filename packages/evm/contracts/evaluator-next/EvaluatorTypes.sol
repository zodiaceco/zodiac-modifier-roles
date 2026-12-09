// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../IEvaluator.sol";
import {Literal} from "./packed/Literal.sol";
import {Operand} from "./packed/Operand.sol";
import {Location} from "./packed/Location.sol";
import {Shape} from "./packed/Shape.sol";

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
    WithinAllowance,
    // Values (kept last: `Engine` dispatches on `>= Add`)
    Add,
    Sub,
    Mul,
    DivUp,
    Abs,
    Price
}

/**
 * @dev Operators in a rule tree (`operands` = inputs, `children` = child checks).
 *
 *      operator        operands                    children
 *      And, Or         none                        1+ checks
 *      Some, Every     1+ Arrays                   1 element check (zipped in lockstep)
 *      Slice           Calldata, start [, end]     1 check (narrows pointer in place)
 *      Call            target, data | sel, args..  1 check (with returnData in scope)
 *      Bitmask         value, mask, expected       none
 *      WithinRatio     ref, rel, min, max          none
 *      WithinAllowance allowanceKey, amount        none
 *      Comparisons     2 values                    none
 *      Add, Sub,       a, b                        1 check (with the result in scope)
 *      Mul, DivUp
 *      Abs             value                       1 check (with the result in scope)
 *      Price           adapter, params             1 check (with the price in scope)
 */

/**
 * @dev Where an operand's bytes come from:
 *
 *      Indexed (0..2):
 *        Calldata    `locations[index]`: unpacks the stored calldata location
 *        Length      `locations[index]`: unpacks the stored calldata location
 *                    for its length (`Array` element count or `Buffer` byte length)
 *        ReturnData  `returnData[index]`: one 32-byte word of the enclosing `Call`
 *
 *      Inline (3):
 *        Literal     fixed bytes stored in the packed literal pool
 *
 *      Context (4..6, resolved once into `Captures` by `Unpacker`):
 *        From        `avatar()` of the Roles Core
 *        To          destination `to` of the call
 *        Value       `msg.value` of the call
 *
 *      Bound (7):
 *        Local       `locals[index]`: the 32-byte word bound by a value
 *                    operator around the rule, counted from the outermost
 */
enum Source {
    // Indexed (0..2)
    Calldata,
    Length,
    ReturnData,
    // Inline (3)
    Literal,
    // Context (4..6)
    From,
    To,
    Value,
    // Bound (7)
    Local
}

/**
 * @dev How an operand's bytes are read (`OperandValue`):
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

/// @dev Evaluation state prepared by `Unpacker` and threaded through `Engine`.
struct Context {
    address core;
    Shape rootShape;
    Operand operands;
    Captures captures;
    Consumption[] consumptions;
}

/// @dev Operand values in scope during evaluation (calldata locations,
///      enclosing `Call` return data, values bound by the enclosing value
///      operators, literals, and call context).
struct Captures {
    Location locations;
    bytes32[] returnData;
    bytes32[] locals;
    Literal literals;
    bytes32 from;
    bytes32 to;
    bytes32 value;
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
    CallInvalidResult,
    /// The result of an `Add`, `Sub`, or `Mul` does not fit its type.
    ValueOutOfRange,
    /// The divisor of a `DivUp` is zero.
    DivisionByZero
}

/// The shape violates structural rules (see `Condition`).
error IllFormedShape();

/// The rule violates structural rules (see `Rule`).
error IllFormedRule();

/// The `scopeConfig` pointer has no deployed code.
error PointerWithoutCode();

/// The packed condition buffer has an unrecognized format version.
error UnsupportedVersion();
