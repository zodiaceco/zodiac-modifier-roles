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
 *
 *        `Calldata` and `Literal` hold any number of bytes. Every other source
 *        is exactly one 32-byte word.
 *
 *        Every `as*` reader returns `false` if the operand is unavailable (the
 *        shape has no location, or the `ReturnData` index is out of bounds) or
 *        does not fit the requested type. The value is then meaningless.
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

    function next(Operand self) internal pure returns (Operand op) {
        assembly {
            op := add(self, ENTRY_BYTES)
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
                    EXACT READS (ignore interpretation)
    //////////////////////////////////////////////////////////////*/

    /// @dev Copies the operand's bytes into new memory.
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

        (bool ok, bytes32 word, ) = _peek(self, captures);
        return (ok, abi.encode(word));
    }

    /// @dev Reads exactly 4 bytes.
    function asBytes4(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, bytes4) {
        (bool ok, bytes32 head, uint256 length) = _peek(self, captures);
        return (ok && length == 4, bytes4(head));
    }

    /// @dev `keccak256` of the bytes `asBytes` returns, without allocating.
    function asHash(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, bytes32 result) {
        Source src = self.source();

        if (src == Source.Literal) {
            return (true, captures.literals.hash(self.indexOrOffset()));
        }

        if (src == Source.Calldata) {
            (bool found, bytes calldata data) = captures
                .locations
                .atIndex(self.indexOrOffset())
                .asCalldata();
            assembly {
                let ptr := mload(0x40)
                calldatacopy(ptr, data.offset, data.length)
                result := keccak256(ptr, data.length)
            }
            return (found, result);
        }

        // Every other source is exactly one word.
        (bool ok, bytes32 word, ) = _peek(self, captures);
        assembly {
            mstore(0x00, word)
            result := keccak256(0x00, 0x20)
        }
        return (ok, result);
    }

    /*//////////////////////////////////////////////////////////////
                     WORD READS (apply interpretation)
    //////////////////////////////////////////////////////////////*/

    /**
     * @dev Widens the operand's bytes to a 32-byte word:
     *        - `Raw`   exactly 32 bytes, unchanged
     *        - `Uint`  1..32 bytes, right-aligned and zero-extended
     *        - `Int`   1..32 bytes, right-aligned and sign-extended
     */
    function asWord(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, bytes32) {
        (bool ok, bytes32 head, uint256 length) = _peek(self, captures);
        if (!ok) return (false, bytes32(0));

        // A full word has the same bits under every interpretation.
        if (length == 32) return (true, head);
        if (length == 0 || length > 32) return (false, bytes32(0));

        Interpretation interp = self.interpretation();
        if (interp == Interpretation.Raw) return (false, bytes32(0));

        uint256 shift = (32 - length) * 8;
        if (interp == Interpretation.Uint) return (true, head >> shift);
        return (true, bytes32(uint256(int256(uint256(head)) >> shift)));
    }

    /// @dev `asWord`, rejecting a negative `Int`.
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

    /// @dev `asWord`, rejecting a `Uint` or `Raw` above `int256.max`.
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

    /// @dev `asWord`, rejecting a word above `uint160.max`.
    function asAddress(
        Operand self,
        Captures memory captures
    ) internal pure returns (bool, address) {
        (bool ok, bytes32 word) = asWord(self, captures);
        return (
            ok && uint256(word) <= type(uint160).max,
            address(uint160(uint256(word)))
        );
    }

    /*//////////////////////////////////////////////////////////////
                                SOURCES
    //////////////////////////////////////////////////////////////*/

    /// @dev Reads the first 32 bytes, exactly as they appear, and the full byte
    ///      length. Fewer than 32 bytes are zero-padded on the right. Not yet a
    ///      number: `asWord` uses `length` to right-align it.
    function _peek(
        Operand self,
        Captures memory captures
    ) private pure returns (bool ok, bytes32 head, uint256 length) {
        Source src = self.source();

        if (src == Source.Calldata) {
            bytes calldata data;
            (ok, data) = captures
                .locations
                .atIndex(self.indexOrOffset())
                .asCalldata();
            return (ok, bytes32(data), data.length);
        }

        if (src == Source.Literal) {
            (head, length) = captures.literals.peek(self.indexOrOffset());
            return (true, head, length);
        }

        // Every other source is exactly one word

        if (src == Source.Length) {
            uint256 shapeLength;
            (ok, shapeLength) = captures
                .locations
                .atIndex(self.indexOrOffset())
                .asLength();
            return (ok, bytes32(shapeLength), 32);
        }

        if (src == Source.ReturnData) {
            uint256 i = self.indexOrOffset();
            if (i >= captures.returnData.length) return (false, 0, 32);
            return (true, captures.returnData[i], 32);
        }

        if (src == Source.From) return (true, captures.from, 32);
        if (src == Source.To) return (true, captures.to, 32);
        return (true, captures.value, 32); // Source.Value
    }
}
