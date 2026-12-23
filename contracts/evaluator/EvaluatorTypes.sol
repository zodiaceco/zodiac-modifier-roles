// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Consumption} from "../interfaces/IEvaluator.sol";

import {Literal} from "./pointers/Literal.sol";
import {Location} from "./pointers/Location.sol";
import {Operand} from "./pointers/Operand.sol";
import {Shape} from "./pointers/Shape.sol";

/**
 * @dev Operators in a rule tree:
 *
 *      operator         operands                      children
 *      Comparisons      left, right                   none
 *      Bitmask          value, mask, expected         none
 *      And, Or          none                          1+ checks
 *      Some, Every      1+ arrays                     1 check per shared index
 *      Slice            shape, start [, end]          1 check, on the slice
 *      Call             target, data | selector, ...  1 check, on return data
 *      WithinRatio      4, 6, 8, or 10 operands       none
 *      WithinAllowance  2, 4, or 6 operands           none
 *
 *      `Some` and `Every` traverse equal-length arrays in lockstep.
 */
enum Operator {
    // Pure leaves
    Equal,
    NotEqual,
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
    // View leaves
    WithinRatio,
    WithinAllowance
}

/**
 * @dev Where an operand's bytes come from:
 *
 *      Indexed (0..2):
 *        Calldata    `locations[index]`: the bytes of a captured shape
 *        Length      `locations[index]`: the length of a captured shape
 *                    (`Array` element count or `Buffer` byte length)
 *        ReturnData  `returnData[index]`: a 32-byte word of the enclosing `Call`
 *
 *      Inline (3):
 *        Literal     fixed bytes stored in the packed literal pool
 *
 *      Context (4..6, resolved once into `Captures` by `Unpacker`):
 *        From        `avatar()` of the Roles Core
 *        To          destination `to` of the call
 *        Value       Ether value of the call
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
    Value
}

/**
 * @dev How an operand's bytes are read (`OperandLib.asWord`):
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

/// @dev Evaluation state prepared by `Unpacker` and shared by the operators.
struct Context {
    address core;
    Shape shapes;
    Operand operands;
    Captures captures;
    Consumption[] consumptions;
}

/// @dev Operand values in scope during evaluation (calldata locations,
///      enclosing `Call` return data, literals, and call context).
struct Captures {
    Location locations;
    bytes32[] returnData;
    Literal literals;
    bytes32 from;
    bytes32 to;
    bytes32 value;
}

enum Status {
    /// The condition passed.
    Ok,
    /// Calldata does not match the shapes, or an operand cannot be used.
    Malformed,
    /// No child of an `Or` passed.
    OrViolation,
    /// `Equal` failed because `left != right`.
    NotEqual,
    /// `NotEqual` failed because `left == right`.
    Equal,
    /// `GreaterThan` failed because `left <= right`.
    NotGreaterThan,
    /// `LessThan` failed because `left >= right`.
    NotLessThan,
    /// The arrays passed to `Some` or `Every` differ in length.
    ArrayLengthMismatch,
    /// No index satisfied the child rule of `Some`.
    SomeViolation,
    /// `(value & mask) != expected` in a `Bitmask`.
    BitmaskViolation,
    /// Reference amount is zero in `WithinRatio`.
    RatioZeroReference,
    /// Ratio below `minRatio` in `WithinRatio`.
    RatioBelowMin,
    /// Ratio above `maxRatio` in `WithinRatio`.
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

/// The shape tree is not well formed (see `Integrity`).
error IllFormedShape();

/// The rule tree is not well formed (see `Integrity`).
error IllFormedRule();

/// The condition pointer has no deployed code.
error PointerWithoutCode();

/// The packed condition has an unrecognized format version.
error UnsupportedVersion();
