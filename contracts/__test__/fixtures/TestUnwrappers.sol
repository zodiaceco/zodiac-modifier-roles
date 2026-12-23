// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

import "../../interfaces/ITransactionUnwrapper.sol";

contract TestEmptyUnwrapper is ITransactionUnwrapper {
    function unwrap(
        address,
        uint256,
        bytes calldata,
        Operation
    ) external pure override returns (Unwrapped[] memory) {
        return new Unwrapped[](0);
    }
}
