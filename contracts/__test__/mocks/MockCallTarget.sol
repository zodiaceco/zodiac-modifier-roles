// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

/// @dev Multi-purpose target for `Operator.Call` specs. Has no fallback so
///      unknown selectors revert.
contract MockCallTarget {
    uint256 public stored;
    mapping(uint256 => address) private _targets;
    mapping(uint256 => uint256) private _values;

    function setLookup(uint256 id, address target, uint256 val) external {
        _targets[id] = target;
        _values[id] = val;
    }

    function lookup(uint256 id) external view returns (address, uint256) {
        return (_targets[id], _values[id]);
    }

    function constantWord() external pure returns (uint256) {
        return 42;
    }

    function echoUint(uint256 x) external pure returns (uint256) {
        return x;
    }

    function echoInt(int256 x) external pure returns (int256) {
        return x;
    }

    function echoAddress(address a) external pure returns (address) {
        return a;
    }

    function echoBytes(
        bytes calldata b
    ) external pure returns (bytes32 hash, uint256 len) {
        return (keccak256(b), b.length);
    }

    function echoTwoBytes(
        bytes calldata a,
        bytes calldata b
    )
        external
        pure
        returns (bytes32 aHash, uint256 aLen, bytes32 bHash, uint256 bLen)
    {
        return (keccak256(a), a.length, keccak256(b), b.length);
    }

    function echoMixed(
        uint256 a,
        bytes calldata b,
        int256 c,
        bytes calldata d,
        address e
    ) external pure returns (uint256, bytes32, int256, bytes32, address) {
        return (a, keccak256(b), c, keccak256(d), e);
    }

    function echoFiveSources(
        uint256 a,
        uint256 b,
        address c,
        address d,
        uint256 e
    ) external pure returns (uint256, uint256, address, address, uint256) {
        return (a, b, c, d, e);
    }

    function multiWords(
        uint256 a,
        uint256 b,
        uint256 c
    ) external pure returns (uint256, uint256, uint256) {
        return (a, b, c);
    }

    function returnDynamic(
        bytes calldata b
    ) external pure returns (bytes memory) {
        return b;
    }

    function isEven(uint256 x) external pure returns (bool) {
        return x % 2 == 0;
    }

    function returnRawBytes(bytes calldata raw) external pure {
        bytes memory copy = raw;
        assembly {
            return(add(copy, 0x20), mload(copy))
        }
    }

    function returnIndexedWords(uint256 count) external pure {
        bytes32[] memory words = new bytes32[](count);
        for (uint256 i; i < count; ++i) {
            words[i] = bytes32(i + 1);
        }
        assembly {
            return(add(words, 0x20), mul(count, 32))
        }
    }

    function alwaysReverts() external pure {
        revert("MockCallTarget: intentional revert");
    }

    function writeState(uint256 x) external returns (uint256) {
        stored = x;
        return x;
    }

    function echoOrBurnGas(
        uint256 x,
        uint256 burnIterations
    ) external pure returns (uint256) {
        uint256 acc = x;
        for (uint256 i; i < burnIterations; ++i) {
            acc = uint256(keccak256(abi.encode(acc)));
        }
        return burnIterations == 0 ? x : acc;
    }
}

/// @dev Returns `keccak256(msg.data)` and `msg.data.length` for any call, so
///      specs can check the calldata it received byte for byte.
contract MockCalldataHasher {
    fallback() external payable {
        bytes32 hash = keccak256(msg.data);
        uint256 length = msg.data.length;
        assembly {
            mstore(0, hash)
            mstore(32, length)
            return(0, 64)
        }
    }
}

/// @dev Minimal target with a fallback returning a fixed 32-byte word.
contract MockCallFallback {
    fallback() external payable {
        bytes32 out = bytes32(uint256(0xfa11bac0));
        assembly {
            mstore(0, out)
            return(0, 32)
        }
    }
}
