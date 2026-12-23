// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding} from "../interfaces/Encoding.sol";
import {
    IllFormedRule,
    IllFormedShape,
    Interpretation,
    Operator,
    Source
} from "./EvaluatorTypes.sol";
import {Condition, Operand, Rule, Shape} from "./ExternalTypes.sol";

/**
 * @title Integrity - Validates a `Condition` before `Packer` serializes it.
 *
 * @dev   Enforces `specs/integrity.md`; rule IDs below refer to it. Shapes are
 *        checked first, so `IllFormedShape` takes precedence over
 *        `IllFormedRule`.
 */
library Integrity {
    function enforce(Condition memory condition) internal pure {
        ShapeInfo[] memory shapes = _checkShapes(condition.shapes);
        uint256[] memory firstChild = _checkRules(condition.rule);
        _walk(condition.rule, firstChild, Scope(shapes, 0));
    }

    /*//////////////////////////////////////////////////////////////
                         VALIDATION PASSES
    //////////////////////////////////////////////////////////////*/

    /// @dev S-01–07. Validate the shape tree and derive byte lengths.
    function _checkShapes(
        Shape[] memory shapes
    ) private pure returns (ShapeInfo[] memory info) {
        uint256 count = shapes.length;
        _requireShape(count > 0 && count <= type(uint16).max);
        _requireShape(
            shapes[0].parent == 0 && shapes[0].encoding == Encoding.Buffer
        );

        info = new ShapeInfo[](count);
        info[0].encoding = Encoding.Buffer;
        for (uint256 i = 1; i < count; ++i) {
            uint256 parent = shapes[i].parent;
            _requireShape(parent < i && parent >= shapes[i - 1].parent);
            info[i].encoding = shapes[i].encoding;
            info[i].enclosingArray =
                info[parent].encoding == Encoding.Array
                    ? parent
                    : info[parent].enclosingArray;
        }

        // Consume contiguous child blocks backwards, after their layouts are known.
        uint256 end = count;
        for (uint256 i = count; i > 0;) {
            --i;
            uint256 start = end;
            while (start > 1 && shapes[start - 1].parent == i) --start;
            info[i].lengths = _layout(shapes[i], info, start, end);
            end = start;
        }
    }

    /// @dev R-01–07, O-01–03. Check the rule tree and packing limits in BFS order.
    function _checkRules(
        Rule[] memory rules
    ) private pure returns (uint256[] memory firstChild) {
        uint256 count = rules.length;
        _requireRule(count > 0 && count <= type(uint16).max);
        _requireRule(rules[0].parent == 0);

        // Children of i occupy [firstChild[i], firstChild[i + 1]).
        firstChild = new uint256[](count + 1);
        uint256 next = 1;
        uint256 operandCount;
        uint256 literalOffset;
        for (uint256 i; i < count; ++i) {
            // Each node must have been consumed by an earlier parent.
            _requireRule(i < next);
            firstChild[i] = next;
            while (next < count && rules[next].parent == i) ++next;

            Operand[] memory operands = rules[i].operands;
            operandCount += operands.length;
            _requireRule(
                operands.length <= type(uint8).max &&
                    operandCount <= type(uint16).max
            );
            uint256 children = next - firstChild[i];
            _requireRule(
                _signature(rules[i].operator, children, operands.length)
            );

            for (uint256 j; j < operands.length; ++j) {
                Operand memory operand = operands[j];
                // Only Calldata, Length and ReturnData use an index.
                if (operand.source > Source.ReturnData) {
                    _requireRule(operand.index == 0);
                }
                uint256 size = operand.literal.length;
                if (operand.source == Source.Literal) {
                    // Only the start of the final entry needs to fit.
                    _requireRule(
                        size <= type(uint16).max &&
                            literalOffset <= type(uint16).max
                    );
                    literalOffset += 2 + size;
                } else {
                    _requireRule(size == 0);
                }
            }
        }
        firstChild[count] = next;
    }

    /// @dev C-04, C-06–09. Depth-first without recursion. Validate all operands before
    ///      opening a scope, and close it before visiting a sibling.
    function _walk(
        Rule[] memory rules,
        uint256[] memory firstChild,
        Scope memory scope
    ) private pure {
        uint256 i;
        while (true) {
            _checkRule(rules[i], scope);
            if (firstChild[i] < firstChild[i + 1]) {
                _setScope(rules[i], scope, true);
                i = firstChild[i];
                continue;
            }

            // Ascend past completed sibling groups to find the next sibling.
            while (i != 0 && i + 1 == firstChild[rules[i].parent + 1]) {
                i = rules[i].parent;
                _setScope(rules[i], scope, false);
            }
            if (i == 0) return;
            ++i;
        }
    }

    /*//////////////////////////////////////////////////////////////
                          SHAPES AND RULES
    //////////////////////////////////////////////////////////////*/

    function _layout(
        Shape memory shape,
        ShapeInfo[] memory info,
        uint256 start,
        uint256 end
    ) private pure returns (Lengths memory) {
        Encoding encoding = shape.encoding;
        uint256 count = end - start;
        if (encoding == Encoding.Buffer && count == 1) {
            ShapeInfo memory child = info[start];
            _requireShape(
                child.encoding == Encoding.Word ||
                    child.encoding == Encoding.Tuple
            );
            uint256 min = shape.leadingBytes + child.lengths.min;
            return
                Lengths(min, _fixed(child.lengths) ? min : type(uint256).max);
        }

        _requireShape(shape.leadingBytes == 0);
        if (encoding == Encoding.Word) {
            _requireShape(count == 0);
            return Lengths(32, 32);
        }
        if (encoding == Encoding.Array) {
            _requireShape(count == 1);
            return Lengths(32, type(uint256).max);
        }
        if (encoding == Encoding.Buffer) {
            for (uint256 i = start; i < end; ++i) {
                _requireShape(info[i].encoding == Encoding.Buffer);
            }
            return Lengths(0, type(uint256).max);
        }

        // Tuples inline static fields. Dynamic fields each contribute one
        // offset, and the tuple needs at least one additional tail word.
        _requireShape(count > 0);
        uint256 head;
        bool dynamic;
        for (uint256 i = start; i < end; ++i) {
            ShapeInfo memory child = info[i];
            if (child.encoding == Encoding.Buffer || !_fixed(child.lengths)) {
                head += 32;
                dynamic = true;
            } else {
                head += child.lengths.min;
            }
        }
        return
            dynamic
                ? Lengths(head + 32, type(uint256).max)
                : Lengths(head, head);
    }

    function _signature(
        Operator op,
        uint256 children,
        uint256 operands
    ) private pure returns (bool) {
        if (op <= Operator.LessThan) return children == 0 && operands == 2;
        if (op == Operator.Bitmask) return children == 0 && operands == 3;
        if (op == Operator.And || op == Operator.Or) {
            return children > 0 && operands == 0;
        }
        if (op == Operator.Some || op == Operator.Every) {
            return children == 1 && operands > 0;
        }
        if (op == Operator.Slice) {
            return children == 1 && (operands == 2 || operands == 3);
        }
        if (op == Operator.Call) return children == 1 && operands >= 2;
        if (children != 0 || operands % 2 != 0) return false;
        if (op == Operator.WithinAllowance) {
            return operands >= 2 && operands <= 6;
        }
        return operands >= 4 && operands <= 10; // WithinRatio
    }

    function _checkRule(Rule memory rule, Scope memory scope) private pure {
        Operator op = rule.operator;
        Operand[] memory operands = rule.operands;
        for (uint256 j; j < operands.length; ++j) {
            Reader reader = _reader(
                op,
                j,
                operands.length,
                operands[j].interpretation
            );
            _checkOperand(operands[j], reader, scope);
        }

        if (op <= Operator.LessThan) {
            _requireRule(
                operands[0].interpretation == operands[1].interpretation
            );
            // Uint and Int are widened to a word, so their lengths may differ.
            if (operands[0].interpretation == Interpretation.Raw) {
                _commonLength(operands, scope, 0);
            }
        } else if (op == Operator.Bitmask) {
            _checkBitmask(operands, scope);
        } else if (op == Operator.Slice) {
            _checkSlice(operands, scope);
        } else if (op == Operator.WithinRatio) {
            _checkRatio(operands);
            _checkDecimals(operands, 4);
        } else if (op == Operator.WithinAllowance) {
            _checkDecimals(operands, 2);
        }
    }

    function _setScope(
        Rule memory rule,
        Scope memory scope,
        bool entering
    ) private pure {
        Operator op = rule.operator;
        if (op == Operator.Call) {
            if (entering) ++scope.calls;
            else --scope.calls;
        } else if (op == Operator.Slice) {
            ShapeInfo memory target = scope.shapes[rule.operands[0].index];
            if (entering) ++target.slices;
            else --target.slices;
        } else if (op == Operator.Some || op == Operator.Every) {
            for (uint256 j; j < rule.operands.length; ++j) {
                ShapeInfo memory target = scope.shapes[rule.operands[j].index];
                // Also catches duplicates within this iteration.
                if (entering) _requireRule(!target.iterating);
                target.iterating = entering;
            }
        }
    }

    /*//////////////////////////////////////////////////////////////
                    OPERATOR SLOTS (T-OP, T-SRC)
    //////////////////////////////////////////////////////////////*/

    function _reader(
        Operator op,
        uint256 j,
        uint256 count,
        Interpretation interpretation
    ) private pure returns (Reader) {
        Reader wordOrBytes =
            interpretation == Interpretation.Raw ? Reader.Bytes : Reader.Word;
        if (op == Operator.Equal || op == Operator.NotEqual) return wordOrBytes;
        if (op == Operator.GreaterThan || op == Operator.LessThan) {
            _requireRule(interpretation != Interpretation.Raw);
            return Reader.Word;
        }
        if (op == Operator.Bitmask) return Reader.Bytes;
        if (op == Operator.Some || op == Operator.Every) {
            return Reader.ArrayLocation;
        }
        if (op == Operator.Slice) {
            return j == 0 ? Reader.SliceLocation : Reader.Int;
        }
        if (op == Operator.Call) {
            if (j == 0) return Reader.Address;
            if (j == 1) return count == 2 ? Reader.Bytes : Reader.Selector;
            return wordOrBytes;
        }
        if (op == Operator.WithinAllowance) {
            if (j == 0) return Reader.Word;
            if (j < 4) return Reader.Uint;
            return j == 4 ? Reader.Address : Reader.Bytes;
        }
        // WithinRatio ends with up to two (adapter, params) pairs.
        if (j < 6) return Reader.Uint;
        return j % 2 == 0 ? Reader.Address : Reader.Bytes;
    }

    function _checkOperand(
        Operand memory operand,
        Reader reader,
        Scope memory scope
    ) private pure {
        Source source = operand.source;
        if (reader <= Reader.Selector) {
            _requireRule(operand.interpretation == Interpretation.Raw);
        }
        if (reader <= Reader.SliceLocation) {
            _requireRule(source == Source.Calldata);
        } else if (reader == Reader.Selector) {
            _requireRule(source == Source.Calldata || source == Source.Literal);
        }

        if (source == Source.Literal) {
            _checkLiteral(operand, reader);
        } else if (source == Source.ReturnData) {
            _requireRule(scope.calls > 0);
        } else if (source == Source.Calldata || source == Source.Length) {
            _requireRule(operand.index < scope.shapes.length);
            ShapeInfo memory shape = scope.shapes[operand.index];
            // Iterating the nearest array already required its own enclosing
            // array to be active, so this covers the entire ancestor chain.
            _requireRule(
                shape.enclosingArray == 0 ||
                    scope.shapes[shape.enclosingArray].iterating
            );
            _checkShapeRead(shape, source, reader);
        }
    }

    /*//////////////////////////////////////////////////////////////
                 STATIC OPERAND RELATIONS (C-11–15)
    //////////////////////////////////////////////////////////////*/

    /// @dev Returns the smallest length, of at least `size`, that every operand
    ///      can have. Rejects the rule if there is none.
    function _commonLength(
        Operand[] memory operands,
        Scope memory scope,
        uint256 size
    ) private pure returns (uint256) {
        // All positive minima are fixed or advance by 32. If the largest
        // minimum fails, no later length can resolve a residue mismatch.
        for (uint256 i; i < operands.length; ++i) {
            (uint256 min, ) = _lengths(operands[i], scope);
            if (min > size) size = min;
        }
        for (uint256 i; i < operands.length; ++i) {
            (uint256 min, uint256 max) = _lengths(operands[i], scope);
            _requireRule(_contains(min, max, size));
        }
        return size;
    }

    function _checkBitmask(
        Operand[] memory operands,
        Scope memory scope
    ) private pure {
        uint256 size = _commonLength(operands, scope, 1);

        if (
            operands[1].source == Source.Literal &&
            operands[2].source == Source.Literal
        ) {
            bytes memory maskBits = operands[1].literal;
            bytes memory bits = operands[2].literal;
            for (uint256 i; i < size; ++i) {
                _requireRule((bits[i] & maskBits[i]) == bits[i]);
            }
        }
    }

    function _checkSlice(
        Operand[] memory operands,
        Scope memory scope
    ) private pure {
        bool hasStart = operands[1].source == Source.Literal;
        bool hasEnd =
            operands.length == 3 && operands[2].source == Source.Literal;
        int256 start = hasStart ? int256(_numeric(operands[1])) : int256(0);
        int256 end = hasEnd ? int256(_numeric(operands[2])) : int256(0);

        (uint256 min, uint256 max) = _lengths(operands[0], scope);
        if (min == max) {
            int256 size = int256(min);
            _requireRule(
                start >= -size && start <= size && end >= -size && end <= size
            );
            if (start < 0) start += size;
            if (end < 0) end += size;
        }
        if (hasStart && hasEnd && (start < 0) == (end < 0)) {
            _requireRule(start <= end);
        }
    }

    function _checkRatio(Operand[] memory operands) private pure {
        if (operands[0].source == Source.Literal) {
            _requireRule(_numeric(operands[0]) > 0);
        }
        if (
            operands[2].source == Source.Literal &&
            operands[3].source == Source.Literal
        ) {
            uint256 min = _numeric(operands[2]);
            uint256 max = _numeric(operands[3]);
            // Zero disables that side of the ratio check, but not both.
            _requireRule(max == 0 ? min > 0 : min <= max);
        }
    }

    function _checkDecimals(
        Operand[] memory operands,
        uint256 index
    ) private pure {
        if (operands.length <= index) return;
        Operand memory a = operands[index];
        Operand memory b = operands[index + 1];
        if (a.source != Source.Literal || b.source != Source.Literal) return;
        uint256 x = _numeric(a);
        uint256 y = _numeric(b);
        _requireRule((x > y ? x - y : y - x) <= 77);
    }

    /*//////////////////////////////////////////////////////////////
                           OPERAND READS
    //////////////////////////////////////////////////////////////*/

    function _checkLiteral(Operand memory operand, Reader reader) private pure {
        uint256 size = operand.literal.length;
        if (reader == Reader.Bytes) return;
        if (reader == Reader.Selector) {
            _requireRule(size == 4);
            return;
        }
        bool raw = operand.interpretation == Interpretation.Raw;
        _requireRule(raw ? size == 32 : size > 0 && size <= 32);
        if (reader == Reader.Word) return;

        uint256 value = _numeric(operand);
        bool signed = operand.interpretation == Interpretation.Int;
        if (reader == Reader.Address) {
            // A negative `Int` is sign-extended, so it is out of range too.
            _requireRule(value <= type(uint160).max);
        } else if (reader == Reader.Uint ? signed : !signed) {
            // Rejects a negative `uint` and an `int` above the largest `int256`.
            _requireRule(value <= uint256(type(int256).max));
        }
    }

    function _checkShapeRead(
        ShapeInfo memory shape,
        Source source,
        Reader reader
    ) private pure {
        Encoding encoding = shape.encoding;
        if (source == Source.Length) {
            _requireRule(
                encoding == Encoding.Buffer || encoding == Encoding.Array
            );
        } else if (reader == Reader.ArrayLocation) {
            _requireRule(encoding == Encoding.Array);
        } else if (reader == Reader.SliceLocation) {
            _requireRule(encoding != Encoding.Tuple);
        } else if (reader == Reader.Bytes) {
            _requireRule(encoding != Encoding.Array || shape.slices == 0);
        } else {
            _requireRule(
                encoding == Encoding.Word || encoding == Encoding.Buffer
            );
            // Unsliced scalar layouts are either unconstrained or at least
            // one word. If any 1..32-byte read is possible, so is 32.
            uint256 size = reader == Reader.Selector ? 4 : 32;
            _requireRule(
                shape.slices > 0 ||
                    _contains(shape.lengths.min, shape.lengths.max, size)
            );
        }
    }

    /*//////////////////////////////////////////////////////////////
                           SHARED HELPERS
    //////////////////////////////////////////////////////////////*/

    function _requireShape(bool valid) private pure {
        require(valid, IllFormedShape());
    }

    function _requireRule(bool valid) private pure {
        require(valid, IllFormedRule());
    }

    function _fixed(Lengths memory lengths) private pure returns (bool) {
        return lengths.min == lengths.max;
    }

    function _lengths(
        Operand memory operand,
        Scope memory scope
    ) private pure returns (uint256 min, uint256 max) {
        if (operand.source == Source.Calldata) {
            ShapeInfo memory shape = scope.shapes[operand.index];
            if (shape.slices > 0) {
                if (shape.encoding == Encoding.Word) return (0, 32);
                if (shape.encoding == Encoding.Buffer) {
                    return (0, type(uint256).max);
                }
            }
            return (shape.lengths.min, shape.lengths.max);
        }
        uint256 size =
            operand.source == Source.Literal ? operand.literal.length : 32;
        return (size, size);
    }

    /// @dev Extend at the literal's own width, preserving all 256 bits.
    function _numeric(Operand memory operand) private pure returns (uint256) {
        uint256 word = uint256(bytes32(operand.literal));
        uint256 shift = (32 - operand.literal.length) * 8;
        return
            operand.interpretation == Interpretation.Int
                ? uint256(int256(word) >> shift)
                : word >> shift;
    }

    function _contains(
        uint256 min,
        uint256 max,
        uint256 size
    ) private pure returns (bool) {
        if (size < min || size > max) return false;
        return min == 0 || (size - min) % 32 == 0;
    }

    /*//////////////////////////////////////////////////////////////
                          VALIDATION TYPES
    //////////////////////////////////////////////////////////////*/

    struct ShapeInfo {
        Encoding encoding;
        Lengths lengths;
        uint256 enclosingArray; // Zero means none (the root is always a Buffer).
        bool iterating;
        uint256 slices;
    }

    struct Scope {
        ShapeInfo[] shapes;
        uint256 calls;
    }

    // A fixed length, a range starting at zero, or min + 32*n for ABI tails.
    struct Lengths {
        uint256 min;
        uint256 max;
    }

    // Ordered: locations, then the other `Raw`-only readers, then words.
    enum Reader {
        ArrayLocation,
        SliceLocation,
        Bytes,
        Selector,
        Word,
        Uint,
        Int,
        Address
    }
}
