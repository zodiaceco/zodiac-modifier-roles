// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Condition} from "../../evaluator/ExternalTypes.sol";
import {Integrity} from "../../evaluator/Integrity.sol";

contract TestIntegrity {
    function enforce(Condition memory condition) external pure {
        Integrity.enforce(condition);
    }
}
