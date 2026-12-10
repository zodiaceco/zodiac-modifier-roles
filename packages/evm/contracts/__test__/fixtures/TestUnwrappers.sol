// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "../../periphery/interfaces/ITransactionUnwrapper.sol";

/// @dev Unwrapper that returns an empty transaction array without reverting.
contract TestEmptyUnwrapper is ITransactionUnwrapper {
    function unwrap(
        address,
        uint256,
        bytes calldata,
        Operation
    ) external pure override returns (UnwrappedTransaction[] memory) {
        return new UnwrappedTransaction[](0);
    }
}
