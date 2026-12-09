// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding, IllFormedRule, IllFormedShape, Interpretation, Operator, Source} from "./EvaluatorTypes.sol";
import {Condition, Operand, Rule, Shape} from "./PackTypes.sol";

/**
 * @title Integrity
 * @notice Validates a `Condition` before `Packer` serializes it,
 *         enforcing `specs/integrity.md`.
 *
 * @dev Violations in `shapes` revert with `IllFormedShape()`; violations in
 *      `rule` revert with `IllFormedRule()`. `Unpacker`, `AbiScanner`,
 *      `OperandValue`, `Engine`, and all operators assume conditions accepted
 *      here.
 */
library Integrity {
    function enforce(Condition memory condition) internal pure {
        _rule(condition.rule, _shapes(condition.shapes));
    }

    /// @dev Validates `shapes` layout (§1) and structure (§2).
    function _shapes(
        Shape[] memory nodes
    ) private pure returns (ShapeInfo[] memory shapes) {
        uint256 count = nodes.length;
        if (count == 0 || count > type(uint16).max) revert IllFormedShape();

        uint256[] memory children = new uint256[](count);
        for (uint256 i = 1; i < count; ++i) {
            if (!_isBFS(i, nodes[i].parent, nodes[i - 1].parent)) {
                revert IllFormedShape();
            }
            ++children[nodes[i].parent];
        }

        shapes = new ShapeInfo[](count);
        // `Array`s seen so far: each one gets the next bit.
        uint256 arrayCount;

        for (uint256 i; i < count; ++i) {
            Encoding encoding = nodes[i].encoding;
            uint256 n = children[i];
            bool ok = (encoding != Encoding.Word || n == 0) &&
                (encoding != Encoding.Tuple || n > 0) &&
                (encoding != Encoding.Array || n == 1);

            uint256 arrays;
            if (i == 0) {
                ok = ok && encoding == Encoding.Buffer;
            } else {
                uint256 p = nodes[i].parent;
                Encoding parent = nodes[p].encoding;
                // Inside a Buffer: its one Tuple or Word (normal), or one of
                // its 2+ opaque/normal Buffers (variant).
                bool fits = children[p] == 1
                    ? encoding == Encoding.Tuple || encoding == Encoding.Word
                    : encoding == Encoding.Buffer && n <= 1;
                ok = ok && (parent != Encoding.Buffer || fits);
                // `bit` is zero unless the parent is an `Array`
                arrays = shapes[p].arrays | shapes[p].bit;
            }

            uint256 bit;
            if (encoding == Encoding.Array) {
                ok = ok && arrayCount < 256;
                bit = uint256(1) << arrayCount++;
            }

            if (!ok) revert IllFormedShape();
            shapes[i] = ShapeInfo(encoding, arrays, bit);
        }
    }

    /// @dev Validates `rule` layout (§1), then each node top-down.
    function _rule(
        Rule[] memory nodes,
        ShapeInfo[] memory shapes
    ) private pure {
        uint256 count = nodes.length;
        _check(count != 0 && count <= type(uint16).max);

        uint256[] memory children = new uint256[](count);
        for (uint256 i = 1; i < count; ++i) {
            _check(_isBFS(i, nodes[i].parent, nodes[i - 1].parent));
            ++children[nodes[i].parent];
        }

        // Scope each node hands to its children.
        Scope[] memory scopes = new Scope[](count);
        Scope memory root = Scope(shapes, 0, 0, false, 0);
        uint256 operands;
        uint256 literalOffset;

        for (uint256 i; i < count; ++i) {
            scopes[i] = _node(
                nodes[i],
                children[i],
                i == 0 ? root : scopes[nodes[i].parent]
            );
            Operand[] memory ops = nodes[i].operands;
            operands += ops.length;
            for (uint256 j; j < ops.length; ++j) {
                if (ops[j].source == Source.Literal) {
                    _check(literalOffset <= type(uint16).max);
                    literalOffset += 2 + ops[j].literal.length;
                }
            }
        }
        _check(operands <= type(uint16).max);
    }

    /// @dev Validates one node's operands (§1, §3), operator (§4), and scoping
    ///      (§5). Returns the scope it hands to its children.
    function _node(
        Rule memory node,
        uint256 children,
        Scope memory scope
    ) private pure returns (Scope memory next) {
        Operator operator = node.operator;
        Operand[] memory ops = node.operands;
        uint256 n = ops.length;
        next = Scope(
            scope.shapes,
            scope.iterated,
            scope.sliced,
            scope.returnData,
            scope.locals
        );

        _check(n <= type(uint8).max);
        for (uint256 i; i < n; ++i) _check(_inScope(ops[i], scope));

        if (operator == Operator.And || operator == Operator.Or) {
            _check(n == 0 && children != 0);
        } else if (operator == Operator.Some || operator == Operator.Every) {
            // [array, ...]
            _check(n != 0 && children == 1);
            for (uint256 i; i < n; ++i) {
                _check(_is(ops[i], "c", scope));
                ShapeInfo memory array = _shape(ops[i], scope);
                _check(array.encoding == Encoding.Array);
                next.iterated |= array.bit;
            }
        } else if (operator == Operator.Slice) {
            // [target, start | end]
            _check(children == 1 && _match(ops, "cn|n", scope));
            ShapeInfo memory target = _shape(ops[0], scope);
            _check(target.encoding != Encoding.Tuple);
            // `bit` is zero unless the target is an `Array`
            next.sliced |= target.bit;
        } else if (operator == Operator.Call) {
            // [target, callData] or [target, selector, arg, ...]
            _check(children == 1 && n >= 2);
            _check(_is(ops[0], "w", scope) && _is(ops[1], "b", scope));
            _check(ops[0].i != Interpretation.Int);
            if (n > 2) {
                _check(ops[1].source == Source.Literal);
                _check(ops[1].literal.length == 4);
            }
            for (uint256 i = 2; i < n; ++i) _check(_is(ops[i], "v", scope));
            next.returnData = true;
        } else if (
            operator == Operator.Equal ||
            operator == Operator.GreaterThan ||
            operator == Operator.LessThan
        ) {
            // [left, right]
            _check(children == 0 && _match(ops, "vv", scope));
            _check(ops[0].i == ops[1].i);
            _check(
                operator == Operator.Equal || ops[0].i != Interpretation.Raw
            );
        } else if (operator == Operator.Bitmask) {
            // [value, mask, expected]
            _check(children == 0 && _match(ops, "bbb", scope));
        } else if (operator == Operator.WithinRatio) {
            // [ref, rel, minRatio, maxRatio]
            _check(children == 0 && _match(ops, "uuuu", scope));
            _check(!_isZeroLiteral(ops[2]) || !_isZeroLiteral(ops[3]));
        } else if (operator == Operator.WithinAllowance) {
            // [allowanceKey, amount]
            _check(children == 0 && _match(ops, "wu", scope));
            _check(ops[0].i == Interpretation.Raw);
        } else if (
            operator == Operator.Add ||
            operator == Operator.Mul ||
            operator == Operator.DivUp
        ) {
            // [a, b]
            _check(children == 1 && _match(ops, "uu", scope));
            _check(operator != Operator.DivUp || !_isZeroLiteral(ops[1]));
            ++next.locals;
        } else if (operator == Operator.Sub) {
            // [a, b]
            _check(children == 1 && _match(ops, "nn", scope));
            ++next.locals;
        } else if (operator == Operator.Abs) {
            // [value]
            _check(children == 1 && _match(ops, "i", scope));
            ++next.locals;
        } else if (operator == Operator.Price) {
            // [adapter, params]
            _check(children == 1 && _match(ops, "ab", scope));
            ++next.locals;
        } else {
            revert IllFormedRule();
        }
    }

    /// @dev True if `ops` match `pattern`: one kind letter (see `_is`) per
    ///      operand, with `|` marking where the operands may end.
    function _match(
        Operand[] memory ops,
        bytes memory pattern,
        Scope memory scope
    ) private pure returns (bool) {
        uint256 i;
        for (uint256 j; j < pattern.length; ++j) {
            if (pattern[j] == "|") {
                if (i == ops.length) return true;
            } else if (i == ops.length || !_is(ops[i++], pattern[j], scope)) {
                return false;
            }
        }
        return i == ops.length;
    }

    /// @dev True if `op` is of `kind` (§3, §4):
    ///
    ///      b  byte operand: `Raw`, and not a sliced `Array`
    ///      w  word operand: not a `Tuple` or an `Array`
    ///      u  word operand with `Uint`
    ///      i  word operand with `Int`
    ///      n  word operand with `Uint` or `Int`
    ///      v  byte operand, or word operand with `Uint` or `Int`
    ///      c  `Calldata` (`Raw`), and not an `Array` being iterated
    ///      a  pricing adapter: `Literal` (`Raw`) of `20` bytes
    function _is(
        Operand memory op,
        bytes1 kind,
        Scope memory scope
    ) private pure returns (bool) {
        bool raw = op.i == Interpretation.Raw;
        bool isCalldata = op.source == Source.Calldata;
        ShapeInfo memory shape = _shape(op, scope);

        bool isBytes = raw && scope.sliced & shape.bit == 0;
        bool isWord = !isCalldata ||
            shape.encoding == Encoding.Word ||
            shape.encoding == Encoding.Buffer;

        if (kind == "b") return isBytes;
        if (kind == "w") return isWord;
        if (kind == "u") return isWord && op.i == Interpretation.Uint;
        if (kind == "i") return isWord && op.i == Interpretation.Int;
        if (kind == "n") return isWord && !raw;
        if (kind == "v") return raw ? isBytes : isWord;
        if (kind == "c") {
            return isCalldata && raw && scope.iterated & shape.bit == 0;
        }
        if (kind == "a") {
            return
                op.source == Source.Literal && raw && op.literal.length == 20;
        }
        return false;
    }

    /// @dev §1 literal limit, §3 `Length` target, and §5 shape index,
    ///      array-element scoping, `ReturnData` scoping, and `Local` scoping.
    function _inScope(
        Operand memory op,
        Scope memory scope
    ) private pure returns (bool) {
        bool isLength = op.source == Source.Length;
        if (op.source == Source.Calldata || isLength) {
            if (op.index >= scope.shapes.length) return false;
            ShapeInfo memory shape = scope.shapes[op.index];
            if (
                isLength &&
                shape.encoding != Encoding.Array &&
                shape.encoding != Encoding.Buffer
            ) return false;
            return shape.arrays & ~scope.iterated == 0;
        }
        if (op.source == Source.Literal) {
            return op.literal.length <= type(uint16).max;
        }
        if (op.source == Source.ReturnData) return scope.returnData;
        if (op.source == Source.Local) return op.index < scope.locals;
        return true;
    }

    function _shape(
        Operand memory op,
        Scope memory scope
    ) private pure returns (ShapeInfo memory shape) {
        if (op.source == Source.Calldata) shape = scope.shapes[op.index];
    }

    function _isZeroLiteral(Operand memory op) private pure returns (bool) {
        return
            op.source == Source.Literal &&
            keccak256(op.literal) == keccak256(new bytes(op.literal.length));
    }

    /// @dev True if node `index` (> 0) preserves breadth-first order: its
    ///      parent precedes it and is at least `prevParent`.
    function _isBFS(
        uint256 index,
        uint256 parent,
        uint256 prevParent
    ) private pure returns (bool) {
        return parent < index && (index == 1 || parent >= prevParent);
    }

    function _check(bool ok) private pure {
        if (!ok) revert IllFormedRule();
    }

    /// @dev What `rule` needs to know about a shape.
    struct ShapeInfo {
        Encoding encoding;
        /// Bitmask of its enclosing `Array`s.
        uint256 arrays;
        /// Its own bit if it is an `Array` (one per `Array`, in the order
        /// they appear in `shapes`), zero otherwise.
        uint256 bit;
    }

    /// @dev Scope a rule node receives from its parent (§5).
    struct Scope {
        /// By shape index; the same for every node.
        ShapeInfo[] shapes;
        /// Bitmask of the `Array`s iterated by `Some`/`Every`.
        uint256 iterated;
        /// Bitmask of the `Array`s narrowed by `Slice`.
        uint256 sliced;
        /// True inside a `Call`'s child subtree.
        bool returnData;
        /// Number of value operators around the node.
        uint256 locals;
    }
}
