// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

contract TestContract {
    error AnError();

    event Invoked(bytes4 selector);

    fallback() external payable {
        emit Invoked(bytes4(msg.data));
    }

    receive() external payable {
        emit Invoked(bytes4(0));
    }

    /// @dev Reverts with `data` as the revert data, verbatim.
    function revertWith(bytes calldata data) external pure {
        assembly {
            calldatacopy(0, data.offset, data.length)
            revert(0, data.length)
        }
    }

    function fnThatMaybeReverts(
        uint256 a,
        bool maybe
    ) public pure returns (uint256) {
        if (maybe) {
            revert AnError();
        }
        return a;
    }
}
