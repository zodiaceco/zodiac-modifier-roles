// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {Captures, Interpretation, Operand, Source, Span} from "./EvaluatorTypes.sol";
import {Spans} from "./Spans.sol";

/**
 * @title OperandValue
 * @notice Reads the value of an `Operand`, as bytes or as one word.
 *
 * @dev Where the bytes come from depends on `operand.source`:
 *
 *      Literal     the bytes stored in the rule
 *      Capture     the calldata slice captured under `captureId`
 *      ReturnData  one word of the data returned by a `Call`
 *
 *      Every function also returns `ok`. It is false when there is no value
 *      to read, or when the value does not fit the requested type. Callers
 *      report that as `Status.Malformed`.
 */
library OperandValue {
    /**
     * @dev Reads the operand's bytes as they are, with no padding or
     *      alignment. `operand.source` determines where they come from.
     *
     *      Literal     The bytes stored in the rule. Any length.
     *      Capture     The calldata slice captured under `captureId`. Any
     *                  length, and narrowed if a `Slice` is in effect.
     *      ReturnData  Word `captureId` of the enclosing `Call`'s return
     *                  data. Always 32 bytes.
     *
     *      Use this when the bytes themselves matter (`Raw` equality, a
     *      bitmask, params forwarded to another contract). Use `asWord`
     *      when they stand for a number.
     *
     *      Returns `ok = false` if the capture is empty or the
     *      `ReturnData` index is past the last returned word.
     */
    function asBytes(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (bytes memory, bool) {
        if (operand.source == Source.Literal) {
            return (operand.literal, true);
        }

        if (operand.source == Source.ReturnData) {
            uint256 index = operand.captureId;
            if (index >= captures.returnData.length) return ("", false);
            return (abi.encode(captures.returnData[index]), true);
        }

        Span span = captures.spans[operand.captureId];
        (bytes calldata data, , ) = Spans.unpack(span);
        return (data, Span.unwrap(span) != 0);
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
    ) internal pure returns (bytes32, bool) {
        (bytes memory data, bool ok) = asBytes(operand, captures);
        if (!ok) return (bytes32(0), false);

        if (operand.i == Interpretation.Raw) {
            return (bytes32(data), data.length == 32);
        }

        if (data.length == 0 || data.length > 32) return (bytes32(0), false);
        uint256 shift = (32 - data.length) * 8;

        if (operand.i == Interpretation.Uint) {
            return (bytes32(data) >> shift, true);
        }
        return (
            bytes32(uint256(int256(uint256(bytes32(data))) >> shift)),
            true
        );
    }

    /// @dev `asWord`, as a `uint256`.
    function asUint(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (uint256, bool) {
        (bytes32 word, bool ok) = asWord(operand, captures);
        return (uint256(word), ok);
    }

    /// @dev `asWord`, as an `int256`.
    function asInt(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (int256, bool) {
        (bytes32 word, bool ok) = asWord(operand, captures);
        return (int256(uint256(word)), ok);
    }

    /// @dev `asWord`, as an `address` (its low 20 bytes).
    function asAddress(
        Operand memory operand,
        Captures memory captures
    ) internal pure returns (address, bool) {
        (bytes32 word, bool ok) = asWord(operand, captures);
        return (address(uint160(uint256(word))), ok);
    }
}
