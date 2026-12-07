// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Captures, Interpretation, Operand, Source} from "./EvaluatorTypes.sol";
import {Shape} from "./Shape.sol";

/**
 * @title OperandValue
 * @notice Reads the value of an `Operand`, as bytes or as one word.
 */
library OperandValue {
    /**
     * @dev Reads the operand's bytes as they are, with no padding or
     *      alignment. `operand.source` determines where they come from.
     *
     *      Returns `ok = false` if the shape has no pointer or the
     *      `ReturnData` index is past the last returned word.
     */
    function asBytes(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (bool, bytes memory) {
        if (operand.source == Source.Calldata) {
            return Shape.unpackPointer(captures.shapes[operand.index]);
        }

        if (operand.source == Source.Literal) {
            return (true, operand.literal);
        }

        if (operand.source == Source.Length) {
            (bool found, uint256 length) = Shape.unpackLength(
                captures.shapes[operand.index]
            );
            return (found, abi.encode(length));
        }

        // Source.ReturnData
        return
            operand.index < captures.returnData.length
                ? (true, abi.encode(captures.returnData[operand.index]))
                : (false, bytes(""));
    }

    /**
     * @dev Converts the operand to one 32-byte word for EVM comparisons.
     *      `operand.i` determines how to read the input bytes.
     *
     *      The EVM has only one word size: `EQ`, `LT`, `GT`, `SLT` and `SGT`
     *      all operate on 32 bytes, and so do ABI slots. Shorter operands
     *      (a `Slice`, a short literal, etc.) are right-aligned and padded:
     *
     *      Raw   Exactly 32 bytes. Keep every byte as supplied.
     *      Uint  1..32 bytes. Pad on the left with 0x00.
     *      Int   1..32 bytes. Pad on the left with 0xff if the input's
     *            highest bit is set (negative), or 0x00 otherwise.
     *
     *      This gives freedom in how a rule slices and composes operands.
     *      The two sides of a comparison need not have the same length: a
     *      short sliced integer can be checked against a longer padded
     *      literal, or the other way round, and both are read as the same
     *      number.
     *
     *      Returns `ok = false` if the operand is unavailable or its length
     *      is invalid for the chosen interpretation.
     */
    function asWord(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (bool, bytes32) {
        // The first 32 bytes, left-aligned, and how many bytes there are
        bytes32 head;
        uint256 length;

        if (operand.source == Source.Calldata) {
            (bool found, bytes calldata data) = Shape.unpackPointer(
                captures.shapes[operand.index]
            );
            if (!found) return (false, bytes32(0));

            (head, length) = (bytes32(data), data.length);
        } else if (operand.source == Source.Literal) {
            (head, length) = (bytes32(operand.literal), operand.literal.length);
        } else if (operand.source == Source.Length) {
            (bool found, uint256 shapeLength) = Shape.unpackLength(
                captures.shapes[operand.index]
            );
            if (!found) return (false, bytes32(0));

            (head, length) = (bytes32(shapeLength), 32);
        } else {
            // Source.ReturnData
            if (operand.index >= captures.returnData.length) {
                return (false, bytes32(0));
            }

            (head, length) = (captures.returnData[operand.index], 32);
        }

        if (operand.i == Interpretation.Raw) return (length == 32, head);

        if (length == 0 || length > 32) return (false, bytes32(0));

        uint256 shift = (32 - length) * 8;
        if (operand.i == Interpretation.Uint) return (true, head >> shift);
        return (true, bytes32(uint256(int256(uint256(head)) >> shift)));
    }

    /// @dev `asWord`, as a `uint256`. A negative `Int` operand is not one:
    ///      returns `ok = false` for it.
    function asUint(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (bool, uint256) {
        (bool ok, bytes32 word) = asWord(operand, captures);

        if (operand.i == Interpretation.Int) {
            // Below zero
            if (int256(uint256(word)) < 0) return (false, 0);
        }
        return (ok, uint256(word));
    }

    /// @dev `asWord`, as an `int256`. Only an `Int` operand may be negative:
    ///      a `Uint` or `Raw` one with the top bit set is a number too large
    ///      for an `int256`, and reading it would wrap. Returns `ok = false`
    ///      for it.
    function asInt(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (bool, int256) {
        (bool ok, bytes32 word) = asWord(operand, captures);

        if (operand.i != Interpretation.Int) {
            // Above the largest `int256`
            if (uint256(word) > uint256(type(int256).max)) return (false, 0);
        }
        return (ok, int256(uint256(word)));
    }

    /// @dev `asWord`, as an `address` (its low 20 bytes).
    function asAddress(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (bool, address) {
        (bool ok, bytes32 word) = asWord(operand, captures);
        return (ok, address(uint160(uint256(word))));
    }
}
