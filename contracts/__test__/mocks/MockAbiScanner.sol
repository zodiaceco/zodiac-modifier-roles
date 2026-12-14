// SPDX-License-Identifier: LGPL-3.0-only
pragma solidity >=0.8.28 <0.9.0;

import {AbiScanner} from "../../evaluator-next/AbiScanner.sol";
import {
    Condition,
    Operand,
    Rule,
    Shape as ShapeInput
} from "../../evaluator-next/PackTypes.sol";
import {Location, LocationLib} from "../../evaluator-next/packed/Location.sol";
import {Shape} from "../../evaluator-next/packed/Shape.sol";
import {Packer} from "../../evaluator-next/serialize/Packer.sol";

/**
 * @title MockAbiScanner
 * @notice Runs `AbiScanner` on shapes packed by `Packer` with the given
 *         shapes captured, and returns the whole location table. For the
 *         differential test against the Lean transcription
 *         (`formal/DecoderFaithfulness/Captures.lean`).
 *
 * @dev Location slots hold absolute calldata offsets. `dataOffset` is where
 *      `data` starts in this call's calldata, to make them relative.
 */
contract MockAbiScanner {
    function scan(
        ShapeInput[] memory shapes,
        uint16[] memory captures,
        bytes calldata data
    )
        external
        pure
        returns (bool ok, bytes32[] memory slots, uint256 dataOffset)
    {
        (Shape root, Location locations) = _setup(shapes, captures);
        ok = AbiScanner.scan(data, root, locations);
        slots = _slots(locations, shapes.length);
        dataOffset = _offset(data);
    }

    /// @dev `scan`, then `scanArrayElement` on shape `arrayIndex` at element
    ///      `elementIndex`.
    function scanElement(
        ShapeInput[] memory shapes,
        uint16[] memory captures,
        bytes calldata data,
        uint256 arrayIndex,
        uint256 elementIndex
    )
        external
        pure
        returns (bool ok, bytes32[] memory slots, uint256 dataOffset)
    {
        (Shape root, Location locations) = _setup(shapes, captures);
        ok = AbiScanner.scan(data, root, locations);
        AbiScanner.scanArrayElement(
            root.atIndex(arrayIndex),
            locations.atIndex(arrayIndex),
            elementIndex
        );
        slots = _slots(locations, shapes.length);
        dataOffset = _offset(data);
    }

    function _setup(
        ShapeInput[] memory shapes,
        uint16[] memory captures
    ) private pure returns (Shape root, Location locations) {
        // One rule with a `Calldata` operand per captured shape. `Packer`
        // sets the capture flags from the operands alone.
        Rule[] memory rule = new Rule[](1);
        rule[0].operands = new Operand[](captures.length);
        for (uint256 i; i < captures.length; ++i) {
            rule[0].operands[i].index = captures[i];
        }
        bytes memory buffer = Packer.pack(Condition(shapes, rule));
        assembly {
            // skip the length word and the 8-byte header
            root := add(buffer, 0x28)
        }
        locations = LocationLib.allocate(shapes.length);
    }

    function _slots(
        Location locations,
        uint256 count
    ) private pure returns (bytes32[] memory slots) {
        slots = new bytes32[](count);
        for (uint256 i; i < count; ++i) {
            slots[i] = locations.atIndex(i).mload();
        }
    }

    function _offset(bytes calldata data) private pure returns (uint256 o) {
        assembly {
            o := data.offset
        }
    }
}
