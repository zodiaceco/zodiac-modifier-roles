// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

import {Consumption, IEvaluator} from "../../interfaces/IEvaluator.sol";

/// @dev Returns a fixed status and passes through consumptions unless forged.
contract TestEvaluator is IEvaluator {
    uint8 private immutable _status;
    bool private _hasForged;
    Consumption[] private _forged;

    constructor(uint8 status) {
        _status = status;
    }

    function setForged(Consumption[] calldata forged) external {
        _hasForged = true;
        delete _forged;
        for (uint256 i; i < forged.length; ++i) {
            _forged.push(forged[i]);
        }
    }

    function evaluate(
        address,
        address,
        uint256,
        bytes calldata,
        Consumption[] calldata consumptions
    ) external view override returns (uint8, Consumption[] memory) {
        if (_hasForged) return (_status, _forged);
        return (_status, consumptions);
    }
}

/// @dev Writes to storage, which must revert under STATICCALL.
contract TestMutatingEvaluator {
    uint256 private _counter;

    function evaluate(
        address,
        address,
        uint256,
        bytes calldata,
        Consumption[] calldata consumptions
    ) external returns (uint8, Consumption[] memory) {
        ++_counter;
        return (0, consumptions);
    }
}

contract TestRevertingEvaluator is IEvaluator {
    error IntentionalEvaluatorRevert();

    function evaluate(
        address,
        address,
        uint256,
        bytes calldata,
        Consumption[] calldata
    ) external pure override returns (uint8, Consumption[] memory) {
        revert IntentionalEvaluatorRevert();
    }
}

/// @dev Returns only the status word, omitting the consumption array.
contract TestMalformedReturnEvaluator {
    function evaluate(
        address,
        address,
        uint256,
        bytes calldata,
        Consumption[] calldata
    ) external pure returns (uint8) {
        return 0;
    }
}
