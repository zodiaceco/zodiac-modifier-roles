// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Interpretation, Source} from "./EvaluatorTypes.sol";
import {Operand} from "./packed/Operand.sol";

/**
 * @title OperandValue
 * @notice Resolves an `Operand` into raw bytes (`bytes`, `bytes4`) or an
 *         interpreted 32-byte word (`bytes32`, `uint256`, `int256`,
 *         `address`).
 */
library OperandValue {
    /**
     * @dev Reads the operand's bytes as they are, with no padding or
     *      alignment. The operand's source determines where they come from.
     *
     *      Returns `false` if the shape has no location or the `ReturnData`
     *      index is out of bounds.
     */
    function asBytes(
        Operand operand,
        Captures memory captures
    ) internal pure returns (bool, bytes memory) {
        Source src = operand.source();

        if (src == Source.Calldata) {
            return
                captures
                    .locations
                    .atIndex(operand.indexOrOffset())
                    .asCalldata();
        }

        if (src == Source.Literal) {
            return (true, captures.literals.mload(operand.indexOrOffset()));
        }

        if (src == Source.Length) {
            (bool found, uint256 length) = captures
                .locations
                .atIndex(operand.indexOrOffset())
                .asLength();
            return (found, abi.encode(length));
        }

        if (src == Source.ReturnData) {
            uint256 i = operand.indexOrOffset();
            return
                i < captures.returnData.length
                    ? (true, abi.encode(captures.returnData[i]))
                    : (false, bytes(""));
        }

        if (src == Source.From) return (true, abi.encode(captures.from));
        if (src == Source.To) return (true, abi.encode(captures.to));
        // Source.Value
        return (true, abi.encode(captures.value));
    }

    /// @dev `asBytes`, as a `bytes4`, read in place. Returns `false` if the
    ///      operand has no location or is not exactly 4 bytes.
    function asBytes4(
        Operand operand,
        Captures memory captures
    ) internal pure returns (bool, bytes4) {
        Source src = operand.source();
        if (src == Source.Literal) {
            (bytes32 head, uint256 length) = captures.literals.peek(
                operand.indexOrOffset()
            );
            return (length == 4, bytes4(head));
        }
        if (src == Source.Calldata) {
            (bool found, bytes calldata data) = captures
                .locations
                .atIndex(operand.indexOrOffset())
                .asCalldata();
            return (found && data.length == 4, bytes4(data));
        }
        // Every other source is a 32-byte word
        return (false, bytes4(0));
    }

    /**
     * @dev Resolves the operand to a single 32-byte word according to its
     *      `Interpretation`:
     *
     *      Raw   Exactly 32 bytes, unchanged.
     *      Uint  1..32 bytes, right-aligned and zero-extended.
     *      Int   1..32 bytes, right-aligned and sign-extended.
     *
     *      This matches how the EVM works: there is only one 32-byte word size
     *      for comparison operations, so values are equally aligned and sized.
     *
     *      In our condition system, the two sides of a comparison need not
     *      have the same length: a short sliced integer and a longer padded
     *      literal (or vice versa) resolve to the same number.
     *
     *      Returns `false` if the shape has no location, the `ReturnData`
     *      index is out of bounds, or the byte length is invalid for the
     *      interpretation.
     */
    function asWord(
        Operand operand,
        Captures memory captures
    ) internal pure returns (bool, bytes32) {
        Source src = operand.source();

        // The first 32 bytes, left-aligned, and how many bytes there are
        bytes32 head;
        uint256 length;

        if (src == Source.Calldata) {
            (bool found, bytes calldata data) = captures
                .locations
                .atIndex(operand.indexOrOffset())
                .asCalldata();
            if (!found) return (false, bytes32(0));

            (head, length) = (bytes32(data), data.length);
        } else if (src == Source.Literal) {
            (head, length) = captures.literals.peek(operand.indexOrOffset());
        } else if (src == Source.Length) {
            (bool found, uint256 shapeLength) = captures
                .locations
                .atIndex(operand.indexOrOffset())
                .asLength();
            if (!found) return (false, bytes32(0));

            (head, length) = (bytes32(shapeLength), 32);
        } else if (src == Source.ReturnData) {
            uint256 i = operand.indexOrOffset();
            if (i >= captures.returnData.length) {
                return (false, bytes32(0));
            }

            (head, length) = (captures.returnData[i], 32);
        } else if (src == Source.From) {
            (head, length) = (captures.from, 32);
        } else if (src == Source.To) {
            (head, length) = (captures.to, 32);
        } else {
            (head, length) = (captures.value, 32);
        }

        Interpretation interp = operand.interpretation();
        if (interp == Interpretation.Raw) return (length == 32, head);

        if (length == 0 || length > 32) return (false, bytes32(0));

        uint256 shift = (32 - length) * 8;
        if (interp == Interpretation.Uint) return (true, head >> shift);
        return (true, bytes32(uint256(int256(uint256(head)) >> shift)));
    }

    /// @dev `asWord`, as a `uint256`. Returns `false` if `asWord` fails or an
    ///      `Int` operand is negative.
    function asUint(
        Operand operand,
        Captures memory captures
    ) internal pure returns (bool, uint256) {
        (bool ok, bytes32 word) = asWord(operand, captures);

        if (operand.interpretation() == Interpretation.Int) {
            // Below zero
            if (int256(uint256(word)) < 0) return (false, 0);
        }
        return (ok, uint256(word));
    }

    /// @dev `asWord`, as an `int256`. Returns `false` if `asWord` fails or a
    ///      `Uint` / `Raw` operand has the top bit set (exceeds `int256.max`).
    function asInt(
        Operand operand,
        Captures memory captures
    ) internal pure returns (bool, int256) {
        (bool ok, bytes32 word) = asWord(operand, captures);

        if (operand.interpretation() != Interpretation.Int) {
            // Above the largest `int256`
            if (uint256(word) > uint256(type(int256).max)) return (false, 0);
        }
        return (ok, int256(uint256(word)));
    }

    /// @dev `asWord`, as an `address`. Returns `false` if `asWord` fails or
    ///      the word does not fit in 20 bytes (exceeds `uint160.max`).
    function asAddress(
        Operand operand,
        Captures memory captures
    ) internal pure returns (bool, address) {
        (bool ok, bytes32 word) = asWord(operand, captures);

        // Above the largest `address`
        if (uint256(word) > type(uint160).max) return (false, address(0));
        return (ok, address(uint160(uint256(word))));
    }
}
