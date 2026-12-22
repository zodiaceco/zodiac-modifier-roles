// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {ICoreError} from "../types/ICoreError.sol";

/// @dev ERC-2470 singleton factory.
interface ISingletonFactory {
    function deploy(
        bytes memory initCode,
        bytes32 salt
    ) external returns (address);
}

/**
 * @title SSTORE2 - Stores immutable byte buffers as contract runtime code.
 *
 * @dev   Uses CREATE2 via the ERC-2470 singleton factory with zero salt,
 *        so identical buffers share a single pointer across deployments.
 *
 *        Runtime code is `0x00 ++ buffer`. The leading STOP prevents
 *        execution of the stored bytes. Readers skip it.
 */
library SSTORE2 {
    address internal constant SINGLETON_FACTORY =
        0xce0042B868300000d44A59004Da54A005ffdcf9f;

    /// @dev Returns the deterministic pointer for `buffer`, deploying the
    ///      pointer contract only if it does not already exist.
    function write(bytes calldata buffer) internal returns (address pointer) {
        bytes memory bytecode = _creationBytecode(buffer);
        pointer = _calculateAddress(bytecode);

        uint256 size;
        assembly {
            size := extcodesize(pointer)
        }

        if (size != 0) {
            return pointer;
        }

        // The factory returns address(0) if CREATE2 fails, e.g. when
        // the runtime code exceeds the EIP-170 size limit.
        require(
            ISingletonFactory(SINGLETON_FACTORY).deploy(bytecode, bytes32(0)) ==
                pointer,
            ICoreError.SSTORE2WriteFailed()
        );
    }

    /**
     * @dev Builds the creation bytecode that returns `0x00 ++ data`.
     *
     * ```
     * 0x00    63 <XXXXXXXX>  PUSH4 code_size   ; runtime size (data + 1)
     * 0x05    80             DUP1              ; duplicate size
     * 0x06    60 0e          PUSH1 0x0e        ; offset of runtime code
     * 0x08    60 00          PUSH1 0x00        ; destination offset
     * 0x0a    39             CODECOPY          ; copy code_size bytes to memory
     * 0x0b    60 00          PUSH1 0x00        ; return offset
     * 0x0d    f3             RETURN            ; return as runtime code
     * 0x0e    00 <data>                        ; runtime code
     * ```
     */
    function _creationBytecode(
        bytes calldata data
    ) private pure returns (bytes memory) {
        return
            abi.encodePacked(
                hex"63",
                uint32(data.length + 1),
                hex"80_60_0E_60_00_39_60_00_F3",
                hex"00",
                data
            );
    }

    function _calculateAddress(
        bytes memory creationBytecode
    ) private pure returns (address) {
        bytes32 hash = keccak256(
            abi.encodePacked(
                bytes1(0xff),
                SINGLETON_FACTORY,
                bytes32(0),
                keccak256(creationBytecode)
            )
        );
        return address(uint160(uint256(hash)));
    }
}
