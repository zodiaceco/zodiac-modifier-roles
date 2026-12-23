// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

import {IERC1271} from "@zodiaceco/core-contracts/contracts/signature/IERC1271.sol";

/// @dev Does not bind signatures to its own address, so one signature is valid
///      for every wallet with the same owner.
contract TestERC1271Signer is IERC1271 {
    address private immutable _owner;

    constructor(address owner) {
        _owner = owner;
    }

    function isValidSignature(
        bytes32 hash,
        bytes calldata signature
    ) external view returns (bytes4) {
        if (signature.length != 65) return 0xffffffff;
        address signer = ecrecover(
            hash,
            uint8(signature[64]),
            bytes32(signature[:32]),
            bytes32(signature[32:64])
        );
        return
            signer == _owner
                ? IERC1271.isValidSignature.selector
                : bytes4(0xffffffff);
    }
}
