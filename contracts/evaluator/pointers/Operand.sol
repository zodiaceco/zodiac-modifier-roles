// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Captures, Interpretation, Source} from "../EvaluatorTypes.sol";

// Memory pointer to an operand entry in the packed condition.
type Operand is uint256;

using OperandLib for Operand global;

/**
 * @title OperandLib - Reads operands from a packed condition.
 *
 * @dev   Entry layout (bits)
 *            4            4                16
 *        ┌────────┬────────────────┬───────────────┐
 *        │ source │ interpretation │ indexOrOffset │
 *        └────────┴────────────────┴───────────────┘
 *
 *        `source` determines the meaning of `indexOrOffset`.
 *          - `Calldata`, `Length`   shape index
 *          - `Literal`              byte offset in the literals section
 *          - `ReturnData`           word index in the enclosing call's result
 *          - `From`, `To`, `Value`  unused
 */
library OperandLib {
    uint256 private constant ENTRY_BYTES = 3;

    /*//////////////////////////////////////////////////////////////
                               NAVIGATION
    //////////////////////////////////////////////////////////////*/

    function atIndex(
        Operand self,
        uint256 index
    ) internal pure returns (Operand op) {
        assembly {
            op := add(self, mul(index, ENTRY_BYTES))
        }
    }

    function advance(
        Operand self,
        uint256 delta
    ) internal pure returns (Operand op) {
        assembly {
            op := add(self, mul(delta, ENTRY_BYTES))
        }
    }

    function next(Operand self) internal pure returns (Operand op) {
        assembly {
            op := add(self, ENTRY_BYTES)
        }
    }

    function pair(Operand self) internal pure returns (Operand a, Operand b) {
        assembly {
            a := self
            b := add(self, ENTRY_BYTES)
        }
    }

    function triple(
        Operand self
    ) internal pure returns (Operand a, Operand b, Operand c) {
        assembly {
            a := self
            b := add(a, ENTRY_BYTES)
            c := add(b, ENTRY_BYTES)
        }
    }

    /*//////////////////////////////////////////////////////////////
                                 FIELDS
    //////////////////////////////////////////////////////////////*/

    function source(Operand self) internal pure returns (Source src) {
        assembly {
            src := shr(252, mload(self))
        }
    }

    function interpretation(
        Operand self
    ) internal pure returns (Interpretation interp) {
        assembly {
            interp := and(shr(248, mload(self)), 0x0f)
        }
    }

    function indexOrOffset(Operand self) internal pure returns (uint256 index) {
        assembly {
            index := and(shr(232, mload(self)), 0xffff)
        }
    }

    /*//////////////////////////////////////////////////////////////
                            VALUE RESOLUTION
    //////////////////////////////////////////////////////////////*/

    /**
     * @dev Reads the operand's bytes as they are, with no padding or
     *      alignment. The operand's source determines where they come from.
     *
     *      Returns `false` if the shape has no location or the `ReturnData`
     *      index is out of bounds.
     */
    function asBytes(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, bytes memory) {
        Source src = self.source();

        if (src == Source.Calldata) {
            return
                captures.locations.atIndex(self.indexOrOffset()).asCalldata();
        }

        if (src == Source.Literal) {
            return (true, captures.literals.mload(self.indexOrOffset()));
        }

        if (src == Source.Length) {
            (bool found, uint256 length) = captures
                .locations
                .atIndex(self.indexOrOffset())
                .asLength();
            return (found, abi.encode(length));
        }

        if (src == Source.ReturnData) {
            uint256 i = self.indexOrOffset();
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

    /**
     * @dev Reads the operand as a `bytes4` in place, without copying.
     *
     *      Returns `false` if the operand is unavailable or not exactly 4
     *      bytes.
     */
    function asBytes4(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, bytes4) {
        Source src = self.source();
        if (src == Source.Literal) {
            (bytes32 head, uint256 length) = captures.literals.peek(
                self.indexOrOffset()
            );
            return (length == 4, bytes4(head));
        }
        if (src == Source.Calldata) {
            (bool found, bytes calldata data) = captures
                .locations
                .atIndex(self.indexOrOffset())
                .asCalldata();
            return (found && data.length == 4, bytes4(data));
        }
        // Every other source is a 32-byte word
        return (false, bytes4(0));
    }

    /**
     * @dev Resolves the operand to a 32-byte word according to its
     *      interpretation:
     *        - `Raw`   exactly 32 bytes, unchanged
     *        - `Uint`  1..32 bytes, right-aligned and zero-extended
     *        - `Int`   1..32 bytes, right-aligned and sign-extended
     *
     *      Returns `false` if the operand is unavailable or its byte length is
     *      invalid for the interpretation.
     */
    function asWord(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, bytes32) {
        Source src = self.source();

        // The first 32 bytes, left-aligned, and how many bytes there are
        bytes32 head;
        uint256 length;

        if (src == Source.Calldata) {
            (bool found, bytes calldata data) = captures
                .locations
                .atIndex(self.indexOrOffset())
                .asCalldata();
            if (!found) return (false, bytes32(0));

            (head, length) = (bytes32(data), data.length);
        } else if (src == Source.Literal) {
            (head, length) = captures.literals.peek(self.indexOrOffset());
        } else if (src == Source.Length) {
            (bool found, uint256 shapeLength) = captures
                .locations
                .atIndex(self.indexOrOffset())
                .asLength();
            if (!found) return (false, bytes32(0));

            (head, length) = (bytes32(shapeLength), 32);
        } else if (src == Source.ReturnData) {
            uint256 i = self.indexOrOffset();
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

        // A full word has the same bits under every interpretation.
        if (length == 32) return (true, head);
        if (length == 0 || length > 32) return (false, bytes32(0));

        Interpretation interp = self.interpretation();
        if (interp == Interpretation.Raw) return (false, bytes32(0));

        uint256 shift = (32 - length) * 8;
        if (interp == Interpretation.Uint) return (true, head >> shift);
        return (true, bytes32(uint256(int256(uint256(head)) >> shift)));
    }

    /**
     * @dev Resolves the operand to a `uint256` via `asWord`.
     *
     *      Returns `false` if `asWord` fails or an `Int` operand is negative.
     */
    function asUint(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, uint256) {
        (bool ok, bytes32 word) = asWord(self, captures);

        if (self.interpretation() == Interpretation.Int) {
            // Below zero
            if (int256(uint256(word)) < 0) return (false, 0);
        }
        return (ok, uint256(word));
    }

    /**
     * @dev Resolves the operand to an `int256` via `asWord`.
     *
     *      Returns `false` if `asWord` fails or a `Uint` / `Raw` operand
     *      exceeds `int256.max`.
     */
    function asInt(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, int256) {
        (bool ok, bytes32 word) = asWord(self, captures);

        if (self.interpretation() != Interpretation.Int) {
            // Above the largest `int256`
            if (uint256(word) > uint256(type(int256).max)) return (false, 0);
        }
        return (ok, int256(uint256(word)));
    }

    /**
     * @dev Resolves the operand to an `address` via `asWord`.
     *
     *      Returns `false` if `asWord` fails or the word exceeds `uint160.max`.
     */
    function asAddress(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, address) {
        (bool ok, bytes32 word) = asWord(self, captures);

        // Above the largest `address`
        if (uint256(word) > type(uint160).max) return (false, address(0));
        return (ok, address(uint160(uint256(word))));
    }
}
