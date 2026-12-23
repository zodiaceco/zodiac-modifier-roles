// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {IERC1271} from "@zodiaceco/core-contracts/contracts/signature/IERC1271.sol";

/// @dev Naive ERC-1271 wallet that validates ECDSA signatures directly against
///      `owner` without domain-separating its own address.
contract TestERC1271Signer is IERC1271 {
    bytes4 private constant MAGIC_VALUE = 0x1626ba7e;

    address public immutable owner;

    constructor(address _owner) {
        owner = _owner;
    }

    function isValidSignature(
        bytes32 hash,
        bytes memory signature
    ) external view override returns (bytes4) {
        if (signature.length != 65) return 0xffffffff;
        bytes32 r;
        bytes32 s;
        uint8 v;
        assembly {
            r := mload(add(signature, 32))
            s := mload(add(signature, 64))
            v := byte(0, mload(add(signature, 96)))
        }
        return
            ecrecover(hash, v, r, s) == owner
                ? MAGIC_VALUE
                : bytes4(0xffffffff);
    }
}
