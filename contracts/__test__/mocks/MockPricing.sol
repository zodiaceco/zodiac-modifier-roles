// SPDX-License-Identifier: BUSL-1.1
pragma solidity >=0.8.28 <0.9.0;

import {IPricing} from "../../interfaces/IPricing.sol";

/// @dev Returns one fixed price for any params.
contract MockPricing is IPricing {
    uint256 private immutable _price;

    constructor(uint256 price) {
        _price = price;
    }

    function getPrice(bytes calldata) external view returns (uint256) {
        return _price;
    }
}

/// @dev Reverts unless the exact params have a nonzero price.
contract MockPricingParameterized is IPricing {
    mapping(bytes => uint256) private _prices;

    function setPrice(bytes calldata params, uint256 price) external {
        _prices[params] = price;
    }

    function getPrice(bytes calldata params) external view returns (uint256) {
        uint256 price = _prices[params];
        require(price != 0, "MockPricingParameterized: unknown params");
        return price;
    }
}

/// @dev Has the `getPrice` selector, but returns two words instead of one.
contract MockPricingWrongReturn {
    function getPrice(bytes calldata) external pure returns (uint256, uint256) {
        return (123, 456);
    }
}
