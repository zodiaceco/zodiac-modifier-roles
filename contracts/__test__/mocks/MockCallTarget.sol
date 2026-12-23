// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

/// @dev No fallback, so unknown selectors revert.
contract MockCallTarget {
    uint256 private _stored;

    function constantWord() external pure returns (uint256) {
        return 42;
    }

    function echoUint(uint256 x) external pure returns (uint256) {
        return x;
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

    function alwaysReverts() external pure {
        revert("MockCallTarget: intentional revert");
    }

    function writeState(uint256 x) external returns (uint256) {
        _stored = x;
        return x;
    }
}

/// @dev Returns the hash and length of the calldata it received.
contract MockCalldataHasher {
    fallback(bytes calldata input) external returns (bytes memory) {
        return abi.encode(keccak256(input), input.length);
    }
}
