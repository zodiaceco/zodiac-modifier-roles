import {
  concatHex,
  encodeAbiParameters,
  encodeFunctionData,
  numberToHex,
  parseAbi,
  parseAbiParameters,
  size,
  zeroAddress,
} from "viem";
import type { Abi, AbiFunction, Address, Hex } from "viem";

import type { Connection } from "../network.ts";
import { Source, type Local, type Rule } from "./rule.ts";
import type { AbiShape, Capture } from "./shape.ts";

/*//////////////////////////////////////////////////////////////
                                ENUMS
//////////////////////////////////////////////////////////////*/

// Mirror `contracts/evaluator-next/EvaluatorTypes.sol`

export enum Status {
  Ok = 0,
  Malformed,
  OrViolation,
  NotEqual,
  NotGreaterThan,
  NotLessThan,
  ArrayLengthMismatch,
  SomeViolation,
  BitmaskViolation,
  RatioZeroReference,
  RatioBelowMin,
  RatioAboveMax,
  PricingAdapterNotAContract,
  PricingAdapterReverted,
  PricingAdapterInvalidResult,
  PricingAdapterZeroPrice,
  AllowanceExceeded,
  CallNotAContract,
  CallReverted,
  CallInvalidResult,
  ValueOutOfRange,
  DivisionByZero,
}

export type Consumption = {
  allowanceKey: Hex;
  balance: bigint;
  consumed: bigint;
};

/*//////////////////////////////////////////////////////////////
                               FLATTEN
//////////////////////////////////////////////////////////////*/

export type Condition = { shape: AbiShape; rule: Rule };

/** Breadth-first, each node with the index of its parent. */
function flatten<T extends { children?: T[] }>(root: T) {
  const result: { node: T; parent: number }[] = [{ node: root, parent: 0 }];
  for (let i = 0; i < result.length; i++) {
    for (const child of result[i].node.children ?? []) {
      result.push({ node: child, parent: i });
    }
  }
  return result;
}

/**
 * The input of `Evaluator.pack`. Captures and locals are sugar: the operands
 * that read a capture get the index of the shape it is bound to, and the
 * operands that read a local get the position of the value operator that
 * binds it among the value operators around the rule.
 */
export function flattenCondition({ shape, rule }: Condition) {
  const indexes = new Map<Capture, number>();

  const shapes = flatten(shape).map(({ node, parent }, index) => {
    if (node.as) {
      if (indexes.has(node.as)) {
        throw new Error("Capture bound to more than one shape");
      }
      indexes.set(node.as, index);
    }
    return {
      parent,
      encoding: node.encoding,
      leadingBytes: node.leadingBytes ?? 0,
    };
  });

  const flatRules = flatten(rule);
  // Locals in scope at each rule, outermost first
  const scopes: Local[][] = [];

  const flatRule = flatRules.map(({ node, parent }, position) => {
    const outer = position > 0 ? flatRules[parent].node : undefined;
    const scope = [
      ...(scopes[parent] ?? []),
      ...(outer?.binds ? [outer.binds] : []),
    ];
    scopes.push(scope);

    return {
      parent,
      operator: node.operator,
      operands: (node.operands ?? []).map((operand) => {
        if (
          operand.source === Source.Calldata ||
          operand.source === Source.Length
        ) {
          const index = indexes.get(operand.capture);
          if (index === undefined) {
            throw new Error("Rule references a capture not bound in shape");
          }
          return {
            source: operand.source,
            i: operand.i,
            index,
            literal: "0x" as Hex,
          };
        }
        if (operand.source === Source.ReturnData) {
          return {
            source: Source.ReturnData,
            i: operand.i,
            index: operand.index,
            literal: "0x" as Hex,
          };
        }
        if (operand.source === Source.Local) {
          const index = scope.indexOf(operand.local);
          if (index === -1) {
            throw new Error(
              "Rule reads a local outside the rule that binds it",
            );
          }
          return {
            source: Source.Local,
            i: operand.i,
            index,
            literal: "0x" as Hex,
          };
        }
        return {
          source: operand.source,
          i: operand.i,
          index: 0,
          literal:
            operand.source === Source.Literal ? operand.literal : ("0x" as Hex),
        };
      }),
    };
  });

  return { shapes, rule: flatRule };
}

/*//////////////////////////////////////////////////////////////
                          STORE AND EVALUATE
//////////////////////////////////////////////////////////////*/

const DEFAULT_AVATAR: Address = "0x000000000000000000000000000000000000aaaa";

export async function setup({ viem }: Connection) {
  const evaluator = await viem.deployContract("EvaluatorNext");
  const core = await viem.deployContract("MockCore", [DEFAULT_AVATAR]);
  const [wallet] = await viem.getWalletClients();
  const publicClient = await viem.getPublicClient();

  /**
   * Packs `condition` with `Evaluator.pack`, stores it as Core does (the
   * runtime code `0x00 ++ packed` of a new contract), and returns that
   * address: the pointer part of a `scopeConfig`.
   */
  async function storeScopeConfig(condition: Condition): Promise<Address> {
    return storeFlatScopeConfig(flattenCondition(condition));
  }

  /** `storeScopeConfig` for a condition already flat. */
  async function storeFlatScopeConfig(
    flat: ReturnType<typeof flattenCondition>,
  ): Promise<Address> {
    const packed = await evaluator.read.pack([flat]);

    const hash = await wallet.sendTransaction({
      data: concatHex([
        "0x63",
        numberToHex(size(packed) + 1, { size: 4 }),
        "0x80600e6000396000f3",
        "0x00",
        packed,
      ]),
    });
    const { contractAddress } = await publicClient.waitForTransactionReceipt({
      hash,
    });
    if (!contractAddress) throw new Error("Storing the condition failed");
    return contractAddress;
  }

  /** `IEvaluator.evaluate` called via `MockCore`: full status and consumptions. */
  async function evaluateResult(
    scopeConfig: Address,
    data: Hex,
    {
      to = zeroAddress,
      value = 0n,
      consumptions = [],
    }: {
      to?: Address;
      value?: bigint;
      consumptions?: readonly Consumption[];
    } = {},
  ): Promise<{ status: Status; consumptions: readonly Consumption[] }> {
    const [status, next] = await core.read.evaluate([
      evaluator.address,
      BigInt(scopeConfig),
      to,
      value,
      data,
      0,
      consumptions,
    ]);
    return { status, consumptions: next };
  }

  /** `IEvaluator.evaluate` called via `MockCore`: the status it returns. */
  async function evaluate(
    scopeConfig: Address,
    data: Hex,
    options?: {
      to?: Address;
      value?: bigint;
      consumptions?: readonly Consumption[];
    },
  ): Promise<Status> {
    const { status } = await evaluateResult(scopeConfig, data, options);
    return status;
  }

  return {
    evaluator,
    core,
    storeScopeConfig,
    storeFlatScopeConfig,
    evaluate,
    evaluateResult,
  };
}

/*//////////////////////////////////////////////////////////////
                               CALLDATA
//////////////////////////////////////////////////////////////*/

/** One 32-byte word. Non-negative values only. */
export const w32 = (value: bigint | number): Hex =>
  numberToHex(BigInt(value), { size: 32 });

/** Well-formed calldata for `signature`, e.g. `"function fn(uint256,bytes)"`. */
export function call(signature: string, args: readonly unknown[]): Hex {
  const abi = parseAbi([signature]) as Abi;
  return encodeFunctionData({
    abi,
    functionName: (abi[0] as AbiFunction).name,
    args,
  });
}

/** A `bytes` tail: its length word, and the payload padded to whole words. */
export const tail = (payload: Hex): Hex =>
  concatHex([
    w32(size(payload)),
    payload,
    numberToHex(0, { size: 32 }).slice(
      0,
      2 + ((32 - (size(payload) % 32)) % 32) * 2,
    ) as Hex,
  ]);

/**
 * What a captured value of `type` holds: its ABI encoding as it sits in
 * calldata. `abi.encode` puts an offset in front of a dynamic value, which
 * is dropped. For a Buffer, use the payload itself instead.
 */
export function encode(type: string, value: unknown): Hex {
  const encoded = encodeAbiParameters(parseAbiParameters(type), [value]);
  const dynamic = /\[\]|\bbytes\b|\bstring\b/.test(type);
  return dynamic ? (`0x${encoded.slice(2 + 64)}` as Hex) : encoded;
}
