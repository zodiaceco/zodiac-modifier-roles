// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

import {Condition} from "../../evaluator/ExternalTypes.sol";
import {Integrity} from "../../evaluator/Integrity.sol";
import {Packer} from "../../evaluator/serialize/Packer.sol";

/// @dev Exercise the two stages of Evaluator.pack independently.
contract TestPacker {
    function enforce(Condition memory condition) external pure {
        Integrity.enforce(condition);
    }

    function packUnchecked(
        Condition memory condition
    ) external pure returns (bytes memory) {
        return Packer.pack(condition);
    }
}
