import { getAddress, type Hex } from "viem";

export type LinkReferences = Record<
  string,
  Record<string, { start: number; length: number }[]>
>;

/** Replaces the library placeholders in `bytecode` with their addresses. */
export function linkBytecode(
  bytecode: Hex,
  linkReferences: LinkReferences,
  libraries: Record<string, string> = {},
): Hex {
  let linked = bytecode as string;
  for (const names of Object.values(linkReferences)) {
    for (const [name, refs] of Object.entries(names)) {
      const address = libraries[name];
      if (!address) throw new Error(`Missing library address for ${name}`);
      const hex = getAddress(address).slice(2).toLowerCase();
      for (const { start, length } of refs) {
        if (length !== 20) {
          throw new Error(
            `Unexpected link reference length ${length} for ${name}`,
          );
        }
        const offset = 2 + start * 2;
        linked = linked.slice(0, offset) + hex + linked.slice(offset + 40);
      }
    }
  }
  return linked as Hex;
}
