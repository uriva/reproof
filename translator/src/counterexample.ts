// Counterexample search: when no proof is found, a behaviour-changing commit
// should usually be *refutable* by a concrete input. We transpile both TS
// versions to JS, run them on a small deterministic domain (small integers
// first, both booleans, a few strings and tuples), and report the first
// input where they disagree. Finding none proves nothing (the domain is
// finite) -- the CLI says so.
//
// Imports resolve to the real installed library code (libload.ts), the
// same code the inference engine executes — never to reproof-side shims.
import { dirname, resolve } from "node:path";
import ts from "typescript";
import { loadLibraryExports } from "./libload.js";
import type { ParamMeta } from "./translate.js";
import { sameLeanType, type LeanType } from "./types.js";

export interface Counterexample {
  args: unknown[];
  oldValue: unknown;
  newValue: unknown;
  tried: number;
}

type AnyFn = (...args: unknown[]) => unknown;

function loadFunctions(sourceText: string, fileName: string, names: string[]): Record<string, AnyFn> {
  const { outputText } = ts.transpileModule(sourceText, {
    fileName,
    compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 },
  });
  const mod: { exports: Record<string, AnyFn> } = { exports: {} };
  const fromDir = dirname(resolve(fileName));
  const requireStub = (spec: string): unknown => loadLibraryExports(spec, fromDir);
  const defaultIsPromise = (x: unknown): boolean =>
    x != null && typeof (x as { then?: unknown }).then === "function" &&
    typeof (x as { catch?: unknown }).catch === "function" &&
    typeof (x as { finally?: unknown }).finally === "function";
  const fn = new Function(
    "module",
    "exports",
    "require",
    "isPromise",
    `${outputText}\nmodule.exports = { ${names.join(", ")} };`,
  );
  fn(mod, mod.exports, requireStub, defaultIsPromise);
  return mod.exports;
}

const INT_DOMAIN = [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8, 9, -9, 10, -10];
const STRING_DOMAIN = ["", "0", "5", "05", "a", "ab", "aa", "hello", ":", "-1"];

function domainFor(t: LeanType): unknown[] {
  if (t === "Int") return INT_DOMAIN;
  if (t === "Bool") return [false, true];
  if (t === "String") return STRING_DOMAIN;
  if (t === "Unit") return [undefined];
  if (typeof t !== "string" && t.kind === "fun") {
    // Sample functions for refutation search (only reached when a proof
    // fails): identity when types allow, plus constants from codomain samples.
    const codSamples = domainFor(t.cod);
    const fns: unknown[] = [];
    if (sameLeanType(t.dom, t.cod)) fns.push((x: unknown) => x);
    for (const c of codSamples.slice(0, 2)) {
      fns.push(() => (c !== null && typeof c === "object" ? JSON.parse(JSON.stringify(c)) : c));
    }
    return fns;
  }
  if (t.kind === "prod") {
    const a = domainFor(t.fst);
    const b = domainFor(t.snd);
    const out: unknown[] = [];
    for (const x of a) for (const y of b) out.push([x, y]);
    return out.slice(0, 512);
  }
  if (t.kind === "list") {
    const e = domainFor(t.elem).slice(0, 3);
    const out: unknown[][] = [[], [e[0]], [e[0], e[1]], [e[0], e[1], e[2]]];
    return out.filter((a) => a.every((x) => x !== undefined));
  }
  if (t.kind === "option") {
    return [null, ...domainFor(t.elem).slice(0, 5)];
  }
  if (t.kind === "async") {
    return domainFor(t.elem).slice(0, 5);
  }
  if (t.kind === "record") {
    const fieldDoms = t.fields.map((f) => domainFor(f.type).slice(0, 3));
    const out: Record<string, unknown>[] = [];
    const build = (idx: number, cur: Record<string, unknown>): void => {
      if (out.length >= 64) return;
      if (idx === t.fields.length) {
        out.push({ ...cur });
        return;
      }
      const f = t.fields[idx]!;
      for (const v of fieldDoms[idx]!) {
        cur[f.name] = v;
        build(idx + 1, cur);
      }
    };
    build(0, {});
    return out;
  }
  if (t.kind === "opaque") {
    return [{ __opaque: t.name, id: 1 }, { __opaque: t.name, id: 2 }];
  }
  return [];
}

function valuesEqual(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number" && Number.isNaN(a) && Number.isNaN(b)) return true;
  if (a !== null && b !== null && typeof a === "object" && typeof b === "object") {
    return JSON.stringify(a) === JSON.stringify(b);
  }
  return false;
}

function boundedIntDomain(lo: number, hi: number): number[] {
  if (hi - lo <= 128) return Array.from({ length: hi - lo + 1 }, (_, i) => lo + i);
  const vals = INT_DOMAIN.filter((v) => v >= lo && v <= hi);
  for (const v of [lo, hi]) if (!vals.includes(v)) vals.push(v);
  return vals;
}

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
  intBounds?: ({ lo: number; hi: number } | undefined)[],
  afterEntry = entry,
): Counterexample | null {
  const oldFns = loadFunctions(beforeText, beforeFile, beforeNames);
  const newFns = loadFunctions(afterText, afterFile, afterNames);
  const oldFn = oldFns[entry];
  const newFn = newFns[afterEntry];
  if (!oldFn || !newFn) return null;

  const domains = params.map((p, i) => {
    const b = intBounds?.[i];
    return b && p.type === "Int" ? boundedIntDomain(b.lo, b.hi) : domainFor(p.type);
  });
  let tried = 0;
  const args: unknown[] = new Array(params.length);

  const visit = (i: number): Counterexample | null => {
    if (tried >= maxCombos) return null;
    if (i === domains.length) {
      tried += 1;
      const a = oldFn(...args);
      const b = newFn(...args);
      return valuesEqual(a, b) ? null : { args: [...args], oldValue: a, newValue: b, tried };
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
  return typeof v === "string" || Array.isArray(v) ? JSON.stringify(v) : String(v);
}
