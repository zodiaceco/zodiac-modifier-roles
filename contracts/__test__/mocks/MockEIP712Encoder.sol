// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import "../../periphery/signing/EIP712Encoder.sol";

/**
 * @dev Exposes `EIP712Encoder` for the Lean differential test
 *      (test/formal/eip712-lean.spec.ts).
 */
contract MockEIP712Encoder {
    function hashTypedMessage(
        bytes calldata domain,
        bytes calldata message,
        TypeNodeFlat[] calldata types
    ) external pure returns (bytes32) {
        return EIP712Encoder.hashTypedMessage(domain, message, types);
    }
}
