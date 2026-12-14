// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

/**
 * @dev For `test/formal/access-lean.spec.ts`: a contract account that
 *      forwards calls, so that the test can call Roles as many senders,
 *      the owner among them, also from inside an execution.
 */
contract AccessPuppet {
    receive() external payable {}

    /// @dev Calls `to` with `data`, bubbling a revert.
    function forward(
        address to,
        bytes calldata data
    ) external returns (bytes memory) {
        (bool ok, bytes memory ret) = to.call(data);
        if (!ok) {
            assembly {
                revert(add(ret, 0x20), mload(ret))
            }
        }
        return ret;
    }
}

/**
 * @dev For `test/formal/access-lean.spec.ts`: a target that, when called
 *      (any calldata, through `fallback`), makes the calls loaded with
 *      `load` into Roles, each through its puppet, catching reverts and
 *      recording which succeeded; then reverts if `failAfter`.
 */
contract AccessScript {
    struct Inner {
        address puppet;
        bytes data;
    }

    address private immutable roles;
    Inner[] private inner;
    bool private failAfter;
    bool[] public results;

    constructor(address _roles) {
        roles = _roles;
    }

    function load(Inner[] calldata xs, bool _failAfter) external {
        delete inner;
        for (uint256 i; i < xs.length; ++i) inner.push(xs[i]);
        failAfter = _failAfter;
    }

    function resultsLength() external view returns (uint256) {
        return results.length;
    }

    fallback() external payable {
        delete results;
        for (uint256 i; i < inner.length; ++i) {
            (bool ok, ) = inner[i].puppet.call(
                abi.encodeCall(AccessPuppet.forward, (roles, inner[i].data))
            );
            results.push(ok);
        }
        if (failAfter) revert("failAfter");
    }
}

/**
 * @dev For `test/formal/access-lean.spec.ts`: an ERC-1271 signer that
 *      approves every hash and signature.
 */
contract AccessApproveAll {
    function isValidSignature(
        bytes32,
        bytes calldata
    ) external pure returns (bytes4) {
        return 0x1626ba7e;
    }
}
