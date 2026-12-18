// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Encoding} from "../interfaces/Encoding.sol";

import {Interpretation, Operator, Source} from "./EvaluatorTypes.sol";

/**
 * @dev External input structs for `Evaluator.pack`, `Integrity`, and `Packer`.
 *      `shapes` and `rule` are in breadth-first order, each entry carrying the
 *      index of its parent.
 */
struct Condition {
    Shape[] shapes;
    Rule[] rule;
}

struct Shape {
    uint16 parent;
    Encoding encoding;
    uint16 leadingBytes;
}

struct Rule {
    uint16 parent;
    Operator operator;
    Operand[] operands;
}

struct Operand {
    Source source;
    Interpretation interpretation;
    uint16 index;
    bytes literal;
}
