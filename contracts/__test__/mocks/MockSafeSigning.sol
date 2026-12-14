// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "../../periphery/interfaces/SafeStorage.sol";

/**
 * @dev A stand-in Safe for the Lean differential test of the signing
 *      libraries (test/formal/safe-signing-lean.spec.ts): the Safe storage
 *      layout (`SafeStorage`), a fixed `domainSeparator`, delegatecalls to a
 *      library, and the empty-signature path of the 1.3.0 / 1.4.1
 *      `CompatibilityFallbackHandler.isValidSignature`, transcribed here
 *      (the handler runs as the Safe's fallback; `msg.sender` is the Safe).
 */
contract MockSafeSigning is SafeStorage {
    bytes32 private constant SAFE_MSG_TYPEHASH =
        0x60b3cbf8b4a223d68d641b3b6ddf9a298e7f33710cf3d3a9d1146b5a6150fbca;
    bytes4 private constant EIP1271_MAGIC_VALUE = 0x20c13b0b;
    bytes4 private constant UPDATED_MAGIC_VALUE = 0x1626ba7e;

    bytes32 public immutable domainSeparator;

    constructor(bytes32 _domainSeparator) {
        domainSeparator = _domainSeparator;
    }

    /// @dev `execTransaction` with `operation = DelegateCall`, reverting
    ///      with the library's revert data.
    function exec(address to, bytes calldata data) external {
        (bool success, bytes memory result) = to.delegatecall(data);
        if (!success) {
            assembly {
                revert(add(result, 0x20), mload(result))
            }
        }
    }

    function signed(bytes32 key) external view returns (uint256) {
        return signedMessages[key];
    }

    /// @dev `CompatibilityFallbackHandler.encodeMessageDataForSafe`.
    function getMessageHashForSafe(
        bytes memory message
    ) public view returns (bytes32) {
        bytes32 safeMessageHash = keccak256(
            abi.encode(SAFE_MSG_TYPEHASH, keccak256(message))
        );
        return
            keccak256(
                abi.encodePacked(
                    bytes1(0x19),
                    bytes1(0x01),
                    domainSeparator,
                    safeMessageHash
                )
            );
    }

    /// @dev `isValidSignature(bytes, bytes)` with an empty signature.
    function isValidSignature(
        bytes memory data,
        bytes memory signature
    ) public view returns (bytes4) {
        require(signature.length == 0, "only empty signatures");
        require(
            signedMessages[getMessageHashForSafe(data)] != 0,
            "Hash not approved"
        );
        return EIP1271_MAGIC_VALUE;
    }

    /// @dev `isValidSignature(bytes32, bytes)`: the legacy check on
    ///      `abi.encode(hash)`.
    function isValidSignature(
        bytes32 hash,
        bytes calldata signature
    ) external view returns (bytes4) {
        bytes4 value = isValidSignature(abi.encode(hash), signature);
        return value == EIP1271_MAGIC_VALUE ? UPDATED_MAGIC_VALUE : bytes4(0);
    }
}
