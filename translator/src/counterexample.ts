// Counterexample search: when no proof is found, a behaviour-changing commit
// should usually be *refutable* by a concrete input. We transpile both TS
// versions to JS, run them on a small deterministic domain (small integers
// first, both booleans), and report the first input where they disagree.
// Finding none proves nothing (the domain is finite) -- the CLI says so.
import ts from "typescript";
import type { ParamMeta } from "./translate.js";

export interface Counterexample {
  args: (number | boolean)[];
  oldValue: unknown;
  newValue: unknown;
  tried: number;
}

type AnyFn = (...args: (number | boolean)[]) => unknown;

function loadFunctions(sourceText: string, fileName: string, names: string[]): Record<string, AnyFn> {
  const { outputText } = ts.transpileModule(sourceText, {
    fileName,
    compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 },
  });
  const mod: { exports: Record<string, AnyFn> } = { exports: {} };
  const fn = new Function("module", "exports", `${outputText}\nmodule.exports = { ${names.join(", ")} };`);
  fn(mod, mod.exports);
  return mod.exports;
}

const INT_DOMAIN = [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8, 9, -9, 10, -10];

export function findCounterexample(
  beforeText: string,
  afterText: string,
  beforeFile: string,
  afterFile: string,
  beforeNames: string[],
  afterNames: string[],
  entry: string,
  params: ParamMeta[],
  maxCombos = 20000,
): Counterexample | null {
  const oldFns = loadFunctions(beforeText, beforeFile, beforeNames);
  const newFns = loadFunctions(afterText, afterFile, afterNames);
  const oldFn = oldFns[entry];
  const newFn = newFns[entry];
  if (!oldFn || !newFn) return null;

  const domains = params.map((p) => (p.type === "Int" ? INT_DOMAIN : [false, true]));
  let tried = 0;
  const args: (number | boolean)[] = new Array(params.length);

  const visit = (i: number): Counterexample | null => {
    if (tried >= maxCombos) return null;
    if (i === domains.length) {
      tried += 1;
      const a = oldFn(...args);
      const b = newFn(...args);
      const equal = a === b || (typeof a === "number" && typeof b === "number" && Number.isNaN(a) && Number.isNaN(b));
      return equal ? null : { args: [...args], oldValue: a, newValue: b, tried };
    }
    for (const v of domains[i]!) {
      args[i] = v;
      const hit = visit(i + 1);
      if (hit) return hit;
      if (tried >= maxCombos) return null;
    }
    return null;
  };
  return visit(0);
}

export function formatValue(v: unknown): string {
  return typeof v === "string" ? JSON.stringify(v) : String(v);
}
