// SPDX-License-Identifier: LGPL-3.0-only
pragma solidity >=0.8.28 <0.9.0;

/// @dev `Call` target for the differential test of the evaluator model
///      (`test/formal/evaluate.spec.ts`): returns its calldata after the
///      first 4 bytes (all of it if shorter), reverts if the first byte is
///      `0xff`. Mirrored by `oracle "e"` in `formal/DiffEvaluate.lean`.
contract MockEvalEcho {
    fallback(bytes calldata data) external returns (bytes memory) {
        if (data.length > 0 && data[0] == 0xff) revert();
        return data.length >= 4 ? data[4:] : data;
    }
}
