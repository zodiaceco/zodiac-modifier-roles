// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

/// @dev Only the boolean selector is implemented. Requesting return data reverts.
contract BooleanOnlyAvatar {
    function execTransactionFromModule(
        address,
        uint256,
        bytes calldata,
        uint8
    ) external pure returns (bool) {
        return true;
    }
}
