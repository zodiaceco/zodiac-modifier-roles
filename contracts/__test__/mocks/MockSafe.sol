// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {SafeStorage} from "../../periphery/interfaces/SafeStorage.sol";

/// @dev Minimal Safe-compatible host for testing `SignTypedMessageLib`.
contract MockSafe is SafeStorage {
    bytes32 private constant DOMAIN_SEPARATOR_TYPEHASH = keccak256(
        "EIP712Domain(uint256 chainId,address verifyingContract)"
    );

    function domainSeparator() external view returns (bytes32) {
        return
            keccak256(
                abi.encode(
                    DOMAIN_SEPARATOR_TYPEHASH,
                    block.chainid,
                    address(this)
                )
            );
    }

    function isSigned(bytes32 msgHash) external view returns (bool) {
        return signedMessages[msgHash] != 0;
    }

    function delegateCall(
        address to,
        bytes calldata data
    ) external returns (bytes memory result) {
        bool success;
        (success, result) = to.delegatecall(data);
        if (!success) {
            assembly {
                revert(add(result, 0x20), mload(result))
            }
        }
    }
}
