// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

/// @dev Calls back into Roles during an execution and records how that ended.
contract ReentrancyChecker {
    address private immutable roles;
    bytes private reentry;

    bool public reentered;
    bytes public reentryResult;
    bool public doNothingCalled;
    bool public probeCalled;
    bytes public firstResult;
    bool public secondSucceeded;

    constructor(address _roles) {
        roles = _roles;
    }

    function setReentry(bytes calldata data) external {
        reentry = data;
    }

    /// @dev Two calls in one transaction: shows whether the first released the
    ///      transient guard.
    function callTwice(bytes calldata first, bytes calldata second) external {
        (bool success, bytes memory result) = roles.call(first);
        if (!success) {
            assembly {
                revert(add(result, 0x20), mload(result))
            }
        }
        firstResult = result;
        if (second.length > 0) (secondSucceeded, ) = roles.call(second);
    }

    function attack() external {
        (bool success, bytes memory result) = roles.call(reentry);
        reentered = success;
        reentryResult = result;
    }

    function doNothing() external {
        doNothingCalled = true;
    }

    function probe() external {
        probeCalled = true;
    }

    function fail() external pure {
        revert();
    }
}
