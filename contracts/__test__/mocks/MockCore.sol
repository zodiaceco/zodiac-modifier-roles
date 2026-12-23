// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

import {Consumption, IEvaluator} from "../../interfaces/IEvaluator.sol";
import {IRolesCore} from "../../evaluator/interfaces/IRolesCore.sol";

/// @dev Forwards `evaluate`, so that the evaluator's caller is a Core.
contract MockCore is IRolesCore {
    struct MockAllowance {
        uint128 balance;
        uint64 timestamp;
    }

    address public avatar;
    mapping(bytes32 => MockAllowance) public allowance;

    constructor(address initialAvatar) {
        avatar = initialAvatar;
    }

    function setAvatar(address newAvatar) external {
        avatar = newAvatar;
    }

    function setAllowance(bytes32 key, uint128 balance) external {
        allowance[key].balance = balance;
    }

    function evaluate(
        IEvaluator evaluator,
        address conditionPointer,
        address to,
        uint256 value,
        bytes calldata data,
        Consumption[] calldata consumptions
    ) external view returns (uint8 status, Consumption[] memory next) {
        return
            evaluator.evaluate(conditionPointer, to, value, data, consumptions);
    }
}
