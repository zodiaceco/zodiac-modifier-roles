/**
 * Transaction assertions, matching the ones the specs were written against
 * (hardhat-viem-assertions). `tx` is the pending result of a
 * `contract.write.*` call, or any promise of a transaction hash; revert
 * assertions also take reads.
 *
 * Expected arguments may be predicates (see `anyValue`). Addresses compare
 * case-insensitively; everything else compares strictly, so a `uint256` is
 * expected as a bigint and a `uint8` as a number.
 */
import assert from "node:assert/strict";
import { isDeepStrictEqual } from "node:util";

import {
  decodeErrorResult,
  isHex,
  keccak256,
  parseEventLogs,
  size,
  stringToHex,
  type Abi,
  type AbiEvent,
  type Address,
  type Hash,
  type Hex,
  type PublicClient,
} from "viem";

type Contract = { abi: Abi | readonly unknown[]; address: Address };

/** Matches any argument. */
export function anyValue() {
  return true;
}

const ERROR_STRING_SELECTOR = "0x08c379a0";
const PANIC_SELECTOR = "0x4e487b71";

export function createAssertions(
  publicClient: Pick<PublicClient, "waitForTransactionReceipt" | "getBalance">,
) {
  async function parsedLogs(
    tx: Promise<Hash> | Hash,
    contract: Contract,
    eventName: string,
  ) {
    const hash = await tx;
    const receipt = await publicClient.waitForTransactionReceipt({ hash });
    const address = contract.address.toLowerCase();
    const logs = parseEventLogs({
      abi: contract.abi as Abi,
      eventName,
      logs: receipt.logs.filter((log) => log.address.toLowerCase() === address),
    });
    assert.ok(
      logs.length > 0,
      `No events were emitted for contract with address "${contract.address}" and event name "${eventName}"`,
    );
    return logs as unknown as { args?: unknown }[];
  }

  async function emit(
    tx: Promise<Hash> | Hash,
    contract: Contract,
    eventName: string,
  ) {
    assertEventInAbi(contract, eventName);
    await parsedLogs(tx, contract, eventName);
  }

  async function emitWithArgs(
    tx: Promise<Hash> | Hash,
    contract: Contract,
    eventName: string,
    expectedArgs: readonly unknown[],
  ) {
    const events = (contract.abi as Abi).filter(
      (item): item is AbiEvent =>
        item.type === "event" &&
        item.name === eventName &&
        item.inputs.length === expectedArgs.length,
    );
    assert.ok(
      events.length !== 0,
      `Event "${eventName}" with argument count ${expectedArgs.length} not found in the contract ABI`,
    );
    assert.ok(
      events.length === 1,
      `There are multiple events named "${eventName}" with ${expectedArgs.length} arguments`,
    );
    const [event] = events;

    const logs = await parsedLogs(tx, contract, eventName);
    for (const { args } of logs) {
      if (args === undefined) {
        if (expectedArgs.length === 0) return;
        continue;
      }
      const emitted = Array.isArray(args)
        ? args
        : event.inputs.map(
            (input) => (args as Record<string, unknown>)[input.name!],
          );
      const expected = resolveIndexedHashArgs(event, expectedArgs, emitted);
      if (isArgumentMatch(emitted, expected)) return;
      if (logs.length === 1) {
        assert.fail(
          `The event arguments do not match the expected ones:\nExpected: ${stringify(expected)}\nEmitted: ${stringify(emitted)}`,
        );
      }
    }
    assert.fail(
      "Multiple events were emitted, but none of them match the expected arguments.",
    );
  }

  /** Expects `tx` to revert with no reason, a reason string or a panic. */
  async function revert(tx: Promise<unknown>) {
    const data = await revertData(tx);
    if (data !== "0x" && !isKnownError(data)) {
      assert.fail(
        `The function was expected to revert with a non custom error, but it reverted with ${data}`,
      );
    }
  }

  /** Expects `tx` to revert with Solidity `Panic(uint256)` of `code`. */
  async function revertWithPanic(tx: Promise<unknown>, code: bigint | number) {
    const data = await revertData(tx);
    const expected = BigInt(code);
    assert.ok(
      data.toLowerCase().startsWith(PANIC_SELECTOR) && data.length === 74,
      `Expected Panic(0x${expected.toString(16)}), but reverted with ${data}`,
    );
    const actual = BigInt(`0x${data.slice(10)}`);
    assert.equal(
      actual,
      expected,
      `Expected Panic(0x${expected.toString(16)}), got Panic(0x${actual.toString(16)})`,
    );
  }

  async function revertWithCustomError(
    tx: Promise<unknown>,
    contract: Contract,
    errorName: string,
  ): Promise<readonly unknown[]> {
    const data = await revertData(tx);
    assert.ok(
      (contract.abi as Abi).some(
        (item) => item.type === "error" && item.name === errorName,
      ),
      `The given contract doesn't have a custom error named "${errorName}"`,
    );
    assert.notEqual(
      data,
      "0x",
      `The function was expected to revert with custom error "${errorName}", but it reverted without a reason`,
    );
    let decoded;
    try {
      decoded = decodeErrorResult({ abi: contract.abi as Abi, data });
    } catch {
      assert.fail(
        `The error "${errorName}" was not found in the contract ABI. Encoded error signature found: "${data}".`,
      );
    }
    if (isKnownError(data)) {
      assert.fail(
        `The function was expected to revert with custom error "${errorName}", but it reverted with ${decoded.errorName}(${stringify(decoded.args)})`,
      );
    }
    assert.equal(
      decoded.errorName,
      errorName,
      `The function was expected to revert with custom error "${errorName}", but it reverted with custom error "${decoded.errorName}"`,
    );
    return decoded.args ?? [];
  }

  async function revertWithCustomErrorWithArgs(
    tx: Promise<unknown>,
    contract: Contract,
    errorName: string,
    expectedArgs: readonly unknown[],
  ) {
    const args = await revertWithCustomError(tx, contract, errorName);
    if (isArgumentMatch(args, expectedArgs)) return;
    assert.fail(
      `The error arguments do not match the expected ones:\nExpected: ${stringify(expectedArgs)}\nRaised: ${stringify(args)}`,
    );
  }

  /**
   * Expects `tx` to change the balance of each address by `amount`. The
   * sender's gas fee is not counted as a change.
   */
  async function balancesHaveChanged(
    tx: Promise<Hash> | Hash,
    changes: readonly { address: Address; amount: bigint }[],
  ) {
    const hash = await tx;
    const receipt = await publicClient.waitForTransactionReceipt({ hash });
    const sender = receipt.from.toLowerCase();
    for (const { address, amount } of changes) {
      const before = await publicClient.getBalance({
        address,
        blockNumber: receipt.blockNumber - 1n,
      });
      let after = await publicClient.getBalance({
        address,
        blockNumber: receipt.blockNumber,
      });
      if (address.toLowerCase() === sender) {
        after += receipt.effectiveGasPrice * receipt.gasUsed;
      }
      assert.equal(
        after - before,
        amount,
        `For address "${address}", expected balance to change by ${amount}, but got a change of ${after - before} instead.`,
      );
    }
  }

  return {
    emit,
    emitWithArgs,
    revert,
    revertWithPanic,
    revertWithCustomError,
    revertWithCustomErrorWithArgs,
    balancesHaveChanged,
  };
}

function assertEventInAbi(contract: Contract, eventName: string) {
  assert.ok(
    (contract.abi as Abi).some(
      (item) => item.type === "event" && item.name === eventName,
    ),
    `Event "${eventName}" not found in the contract ABI`,
  );
}

const isKnownError = (data: Hex) =>
  data.toLowerCase().startsWith(ERROR_STRING_SELECTOR) ||
  data.toLowerCase().startsWith(PANIC_SELECTOR);

/**
 * Awaits `tx`, expecting it to fail, and returns the revert data from the
 * error's `cause` chain: `0x` for a revert that carried none.
 */
async function revertData(tx: Promise<unknown>): Promise<Hex> {
  try {
    await tx;
  } catch (error) {
    const data = extractRevertData(error);
    if (data === undefined) throw error;
    return data;
  }
  assert.fail("The function was expected to revert, but it did not revert");
}

export function extractRevertData(error: unknown): Hex | undefined {
  let data: Hex | undefined;
  let reverted = false;
  for (
    let current = error as
      | { data?: any; cause?: unknown; details?: unknown }
      | undefined;
    current && typeof current === "object";
    current = current.cause as typeof current
  ) {
    if (isHex(current.data)) data = current.data;
    else if (isHex(current.data?.data)) data = current.data.data;
    if (
      typeof current.details === "string" &&
      current.details.includes("execution reverted")
    ) {
      reverted = true;
    }
  }
  // anvil reports a revert without data with no `data` at all.
  return data ?? (reverted ? "0x" : undefined);
}

function isArgumentMatch(
  actual: readonly unknown[],
  expected: readonly unknown[],
) {
  assert.ok(
    actual.length === expected.length,
    `${actual.length} arguments emitted, but ${expected.length} expected`,
  );
  return actual.every((value, i) => {
    const want = expected[i];
    if (typeof want === "function") return want(value) === true;
    if (isAddress(value) && isAddress(want)) {
      return value.toLowerCase() === want.toLowerCase();
    }
    return isDeepStrictEqual(value, want);
  });
}

const isAddress = (value: unknown): value is string =>
  typeof value === "string" && /^0x[0-9a-fA-F]{40}$/.test(value);

/**
 * Indexed `string` and `bytes` arguments are logged as the keccak256 of their
 * value: an expected value matches either its hash or, if it already looks
 * like one, itself.
 */
function resolveIndexedHashArgs(
  event: AbiEvent,
  expected: readonly unknown[],
  emitted: readonly unknown[],
) {
  return expected.map((arg, i) => {
    const { type, indexed } = event.inputs[i];
    if (!indexed || typeof arg !== "string") return arg;
    let hash: Hex;
    if (type === "string") hash = keccak256(stringToHex(arg));
    else if (type === "bytes" && isHex(arg)) hash = keccak256(arg);
    else return arg;
    const topics =
      isHex(arg) && size(arg) === 32 ? [hash, arg.toLowerCase()] : [hash];
    return topics.find((topic) => topic === emitted[i]) ?? topics.at(-1);
  });
}

const stringify = (value: unknown) =>
  JSON.stringify(value, (_, v) =>
    typeof v === "bigint"
      ? v.toString()
      : typeof v === "function"
        ? "<predicate>"
        : v,
  );
