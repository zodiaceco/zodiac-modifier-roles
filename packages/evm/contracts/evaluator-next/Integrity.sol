// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.17 <0.9.0;

import {AbiShapeFlat, ConditionFlat, Encoding, IllFormedRule, IllFormedShape, Interpretation, Operand, Operator, RuleFlat, Source} from "./EvaluatorTypes.sol";

/**
 * @title Integrity
 * @notice Validates a `ConditionFlat` before `Packer` serializes it,
 *         enforcing `specs/integrity.md`.
 *
 * @dev Violations in `shape` revert with `IllFormedShape()`; violations in
 *      `rule` revert with `IllFormedRule()`. `Unpacker`, `AbiScanner`,
 *      `OperandValue`, `Engine`, and all operators assume conditions accepted
 *      here.
 */
library Integrity {
    function enforce(ConditionFlat memory condition) internal pure {
        _rule(condition.rule, _shape(condition.shape));
    }

    /// @dev Validates `shape` layout (§1) and structure (§2).
    function _shape(
        AbiShapeFlat[] memory nodes
    ) private pure returns (Capture[] memory captures) {
        uint256 count = nodes.length;
        if (count == 0 || count > type(uint16).max) revert IllFormedShape();

        uint256[] memory children = new uint256[](count);
        for (uint256 i = 1; i < count; ++i) {
            if (!_isBFS(i, nodes[i].parent, nodes[i - 1].parent)) {
                revert IllFormedShape();
            }
            ++children[nodes[i].parent];
        }

        captures = new Capture[](256);
        // Bitmask of the `Array` capture IDs enclosing each node.
        uint256[] memory arrays = new uint256[](count);

        for (uint256 i; i < count; ++i) {
            Encoding encoding = nodes[i].encoding;
            uint256 n = children[i];
            bool ok = (encoding != Encoding.Word || n == 0) &&
                (encoding != Encoding.Tuple || n > 0) &&
                (encoding != Encoding.Array || n == 1);

            if (i == 0) {
                ok = ok && encoding == Encoding.Buffer;
            } else {
                uint256 p = nodes[i].parent;
                Encoding parent = nodes[p].encoding;
                // Inside a Buffer: its one Tuple (normal), or one of its 2+
                // opaque/normal Buffers (variant).
                bool fits = children[p] == 1
                    ? encoding == Encoding.Tuple
                    : encoding == Encoding.Buffer && n <= 1;
                ok = ok && (parent != Encoding.Buffer || fits);
                arrays[i] = parent == Encoding.Array
                    ? arrays[p] | (uint256(1) << nodes[p].captureId)
                    : arrays[p];
            }

            uint8 id = nodes[i].captureId;
            if (!ok || captures[id].declared) revert IllFormedShape();
            if (id != 0) captures[id] = Capture(true, encoding, arrays[i]);
        }
    }

    /// @dev Validates `rule` layout (§1), then each node top-down.
    function _rule(
        RuleFlat[] memory nodes,
        Capture[] memory captures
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
        Scope memory root = Scope(captures, 0, 0, false);
        uint256 operands;

        for (uint256 i; i < count; ++i) {
            scopes[i] = _node(
                nodes[i],
                children[i],
                i == 0 ? root : scopes[nodes[i].parent]
            );
            operands += nodes[i].operands.length;
        }
        _check(operands <= type(uint16).max);
    }

    /// @dev Validates one node's operands (§1, §3), operator (§4), and scoping
    ///      (§5). Returns the scope it hands to its children.
    function _node(
        RuleFlat memory node,
        uint256 children,
        Scope memory scope
    ) private pure returns (Scope memory next) {
        Operator operator = node.operator;
        Operand[] memory ops = node.operands;
        uint256 n = ops.length;
        next = Scope(
            scope.captures,
            scope.iterated,
            scope.sliced,
            scope.returnData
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
                _check(_encoding(ops[i], scope) == Encoding.Array);
                next.iterated |= uint256(1) << ops[i].captureId;
            }
        } else if (operator == Operator.Slice) {
            // [target, start | end]
            _check(children == 1 && _match(ops, "cw|w", scope));
            Encoding encoding = _encoding(ops[0], scope);
            _check(encoding != Encoding.Tuple);
            if (encoding == Encoding.Array) {
                next.sliced |= uint256(1) << ops[0].captureId;
            }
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
            // [ref, rel, minRatio, maxRatio | refDecimals, relDecimals |
            //  refAdapter, refParams | relAdapter, relParams]
            _check(children == 0 && _match(ops, "uuuu|uu|ab|ab", scope));
            _check(!_isZeroLiteral(ops[2]) || !_isZeroLiteral(ops[3]));
        } else if (operator == Operator.WithinAllowance) {
            // [allowanceKey, amount | inputDecimals, balanceDecimals |
            //  adapter, params]
            _check(children == 0 && _match(ops, "wu|uu|ab", scope));
            _check(ops[0].i == Interpretation.Raw);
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
    ///      b  byte operand: `Raw`, and not a sliced `Array` capture
    ///      w  word operand: not a `Tuple` or `Array` capture
    ///      u  word operand with `Uint`
    ///      v  byte operand, or word operand with `Uint` or `Int`
    ///      c  `Capture` (`Raw`), and not an `Array` being iterated
    ///      a  pricing adapter: `Literal` (`Raw`) of `0` or `20` bytes
    function _is(
        Operand memory op,
        bytes1 kind,
        Scope memory scope
    ) private pure returns (bool) {
        bool raw = op.i == Interpretation.Raw;
        bool capture = op.source == Source.Capture;
        uint256 bit = uint256(1) << op.captureId;
        Encoding encoding = _encoding(op, scope);

        bool isBytes = raw && !(capture && scope.sliced & bit != 0);
        bool isWord = !capture ||
            encoding == Encoding.Word ||
            encoding == Encoding.Buffer;

        if (kind == "b") return isBytes;
        if (kind == "w") return isWord;
        if (kind == "u") return isWord && op.i == Interpretation.Uint;
        if (kind == "v") return raw ? isBytes : isWord;
        if (kind == "c") return capture && raw && scope.iterated & bit == 0;
        if (kind == "a") {
            uint256 length = op.literal.length;
            return
                op.source == Source.Literal &&
                raw &&
                (length == 0 || length == 20);
        }
        return false;
    }

    /// @dev §1 literal limit, and §5 capture declaration, array-element
    ///      scoping, and `ReturnData` scoping.
    function _inScope(
        Operand memory op,
        Scope memory scope
    ) private pure returns (bool) {
        Capture memory capture = scope.captures[op.captureId];
        if (op.source == Source.Capture) {
            return capture.declared && capture.arrays & ~scope.iterated == 0;
        }
        if (op.source == Source.ReturnData) return scope.returnData;
        if (op.source == Source.Literal) {
            return op.literal.length <= type(uint16).max;
        }
        return true;
    }

    /// @dev `Encoding` of the capture `op` references.
    function _encoding(
        Operand memory op,
        Scope memory scope
    ) private pure returns (Encoding) {
        return scope.captures[op.captureId].encoding;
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

    /// @dev What `rule` needs to know about a capture ID.
    struct Capture {
        bool declared;
        Encoding encoding;
        /// Bitmask of the capture IDs of its enclosing `Array`s. Bit 0 is set
        /// when one of them has no capture ID, leaving the capture unreachable.
        uint256 arrays;
    }

    /// @dev Scope a rule node receives from its parent (§5).
    struct Scope {
        /// By capture ID (`0..255`); the same for every node.
        Capture[] captures;
        /// Bitmask of `Array` capture IDs iterated by `Some`/`Every`.
        uint256 iterated;
        /// Bitmask of `Array` capture IDs narrowed by `Slice`.
        uint256 sliced;
        /// True inside a `Call`'s child subtree.
        bool returnData;
    }
}
