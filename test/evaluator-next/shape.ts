/** Builders for the ABI shape half of a condition. */

// Mirrors `contracts/evaluator-next/EvaluatorTypes.sol`
export enum Encoding {
  Word = 0,
  Buffer,
  Array,
  Tuple,
}

export type Capture = { readonly __capture: true };

/** Creates a capture handle bound via `{ as }` in a shape and read in a rule. */
export const capture = (): Capture => ({ __capture: true });

export type AbiShape = {
  encoding: Encoding;
  as?: Capture;
  leadingBytes?: number;
  children?: AbiShape[];
};

/** What a builder takes ahead of its children: `tuple({ as: x }, word())`. */
type Options = { as?: Capture };
type BufferOptions = { as?: Capture; leadingBytes?: number };

const isShape = (value?: object): value is AbiShape =>
  value !== undefined && "encoding" in value;

/** Splits a builder's arguments into its options and its children. */
function split<O extends object>(
  first: O | AbiShape | undefined,
  rest: AbiShape[],
) {
  return isShape(first)
    ? { options: {} as O, children: [first, ...rest] }
    : { options: first ?? ({} as O), children: rest };
}

/** One ABI word. */
export const word = ({ as }: Options = {}): AbiShape => ({
  encoding: Encoding.Word,
  as,
});

/** Ordered fields. */
export function tuple(
  first: Options | AbiShape,
  ...rest: AbiShape[]
): AbiShape {
  const { options, children } = split<Options>(first, rest);
  return { encoding: Encoding.Tuple, as: options.as, children };
}

/** A repeated element: `array(word())` or `array({ as: xs }, word())`. */
export function array(first: Options | AbiShape, element?: AbiShape): AbiShape {
  const { options, children } = split<Options>(first, element ? [element] : []);
  return { encoding: Encoding.Array, as: options.as, children };
}

/**
 * Length-prefixed bytes, in one of three forms set by its children:
 * - opaque: `buffer()` or `buffer({ as: b })`
 * - normal, one tuple or word: `buffer({ leadingBytes: 4 }, tuple(...))` or `buffer({ leadingBytes: 0 }, word())`
 * - variant, several buffers: `buffer(buffer(...), buffer(...))`
 */
export function buffer(
  first?: BufferOptions | AbiShape,
  ...rest: AbiShape[]
): AbiShape {
  const { options, children } = split<BufferOptions>(first, rest);
  return {
    encoding: Encoding.Buffer,
    as: options.as,
    leadingBytes: options.leadingBytes,
    children,
  };
}

/** A parameter list behind a 4-byte selector: the usual root. */
export function calldata(
  first: Options | AbiShape,
  params?: AbiShape,
): AbiShape {
  const { options, children } = split<Options>(first, params ? [params] : []);
  return buffer({ as: options.as, leadingBytes: 4 }, children[0]);
}
