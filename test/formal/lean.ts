/**
 * The Lean drivers (`formal/Diff*.lean`, built with `cd formal && lake
 * build`), as line-based query functions. Undefined when the driver is not
 * built: the differential tests then skip.
 */
import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import { join } from "node:path";
import { createInterface } from "node:readline";

export type LeanModel = {
  query: (line: string) => Promise<string>;
  close: () => void;
};

export function startLean(name: string): LeanModel | undefined {
  const binary = join(
    import.meta.dirname,
    "../../formal/.lake/build/bin",
    name,
  );
  if (!existsSync(binary)) return undefined;

  const child = spawn(binary, [], { stdio: ["pipe", "pipe", "inherit"] });
  const lines = createInterface({ input: child.stdout });
  const waiting: ((line: string) => void)[] = [];
  lines.on("line", (line) => waiting.shift()?.(line));

  // It exits with us, closed or not.
  child.unref();
  child.stdin.on("error", () => {});
  process.on("exit", () => child.kill());

  return {
    query: (line) =>
      new Promise((resolve) => {
        waiting.push(resolve);
        child.stdin.write(line + "\n");
      }),
    close: () => child.kill(),
  };
}

export const leanModel = startLean("roles-model");
