// SPDX-License-Identifier: BUSL-1.1
// Copyright (c) 2026 Zodiac Labs GmbH
// Zodiac Roles Modifier v3
// Converts to LGPL-3.0-or-later on 2030-03-01
pragma solidity >=0.8.28 <0.9.0;

/**
 * @title IPricing - External price source for converting amounts between units.
 */
interface IPricing {
    /// @return price Price with 18 decimals precision.
    function getPrice(
        bytes calldata params
    ) external view returns (uint256 price);
}
