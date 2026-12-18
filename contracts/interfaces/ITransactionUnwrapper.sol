// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

import {Operation} from "@zodiaceco/core-contracts/contracts/core/Operation.sol";

/// @dev Call metadata without calldata, so an unwrapped call can reference
///      a slice of the bundle's `data`.
struct Transaction {
    address to;
    uint256 value;
    Operation operation;
}

/// @dev The call's payload spans `length` bytes starting at `offset` in
///      the `data` passed to `unwrap`.
struct Unwrapped {
    Transaction transaction;
    uint256 offset;
    uint256 length;
}

/**
 * @title ITransactionUnwrapper - Splits a batched transaction into its
 *        individual transactions.
 */
interface ITransactionUnwrapper {
    function unwrap(
        address to,
        uint256 value,
        bytes calldata data,
        Operation operation
    ) external view returns (Unwrapped[] memory result);
}
