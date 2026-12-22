// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Condition} from "../../evaluator/ExternalTypes.sol";
import {Packer} from "../../evaluator/serialize/Packer.sol";

/// @dev Exercise runtime operator checks on rules rejected by Evaluator.pack.
contract TestPacker {
    function packUnchecked(
        Condition memory condition
    ) external pure returns (bytes memory) {
        return Packer.pack(condition);
    }
}
