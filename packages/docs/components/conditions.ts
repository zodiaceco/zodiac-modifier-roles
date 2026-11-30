// The condition types the docs components render, matching the contracts'
// Encoding and Operator enums (packages/evm/contracts/evaluator/types/EvaluatorTypes.sol).

export enum Encoding {
  None = 0,
  Static = 1,
  Dynamic = 2,
  Tuple = 3,
  Array = 4,
  AbiEncoded = 5,
  /** The transaction's ether value (`msg.value`); read as `None` on-chain. */
  EtherValue = 6,
}

export enum Operator {
  Pass = 0,
  And = 1,
  Or = 2,
  Empty = 4,
  Matches = 5,
  ArraySome = 6,
  ArrayEvery = 7,
  ArrayTailMatches = 8,
  ZipSome = 10,
  ZipEvery = 11,
  Slice = 13,
  Pluck = 14,
  EqualToAvatar = 15,
  EqualTo = 16,
  GreaterThan = 17,
  LessThan = 18,
  SignedIntGreaterThan = 19,
  SignedIntLessThan = 20,
  Bitmask = 21,
  Custom = 22,
  WithinRatio = 23,
  WithinAllowance = 28,
  CallWithinAllowance = 30,
}

export interface Condition {
  paramType: Encoding;
  operator: Operator;
  compValue?: `0x${string}`;
  children?: readonly Condition[];
}
