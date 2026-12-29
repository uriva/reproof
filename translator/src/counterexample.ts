// Counterexample search: when no proof is found, a behaviour-changing commit
// should usually be *refutable* by a concrete input. We transpile both TS
// versions to JS, run them on a small deterministic domain (small integers
// first, both booleans, a few strings and tuples), and report the first
// input where they disagree. Finding none proves nothing (the domain is
// finite) -- the CLI says so.
//
// Imports resolve to the real installed library code (libload.ts), the
// same code the inference engine executes — never to reproof-side shims.
import { isBuiltin } from "node:module";
import { dirname, resolve } from "node:path";
import ts from "typescript";
import { desugarClasses } from "./desugar-classes.js";
import { ensureReflectMetadata, loadLibraryExports } from "./libload.js";
import { resolveTsModuleFile, type VirtualFileReader } from "./resolve-types.js";
import type { ParamMeta } from "./translate.js";
import { isExceptType, isOptionType, sameLeanType, type LeanType } from "./types.js";

export interface Counterexample {
  args: unknown[];
  oldValue: unknown;
  newValue: unknown;
  tried: number;
}

interface ThrownOutcome {
  __reproofThrown: true;
  error: unknown;
}

function isThrownOutcome(v: unknown): v is ThrownOutcome {
  return v !== null && typeof v === "object" && (v as { __reproofThrown?: unknown }).__reproofThrown === true;
}

function tagFn<F extends (...args: unknown[]) => unknown>(label: string, fn: F): F {
  (fn as F & { __reproofLabel?: string }).__reproofLabel = label;
  return fn;
}

type AnyFn = (...args: unknown[]) => unknown;

function loadModuleExports(
  sourceText: string,
  fileName: string,
  entry: string | undefined,
  readFile: VirtualFileReader | undefined,
  cache: Map<string, Record<string, unknown>>,
): Record<string, unknown> {
  const abs = resolve(fileName);
  let effectiveSource = sourceText;
  if (entry) {
    try {
      effectiveSource = desugarClasses(
        sourceText,
        abs,
        entry,
        (_node, msg) => {
          throw new Error(msg);
        },
        { resolveDirs: [dirname(abs)], readFile },
      ).source;
    } catch {
      effectiveSource = sourceText;
    }
  }
  const { outputText } = ts.transpileModule(effectiveSource, {
    fileName: abs,
    compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 },
  });
  const mod: { exports: Record<string, unknown> } = { exports: {} };
  cache.set(abs, mod.exports);
  const fromDir = dirname(abs);
  ensureReflectMetadata(fromDir);
  const requireStub = (spec: string): unknown => {
    if (spec.startsWith("node:") || isBuiltin(spec)) {
      return loadLibraryExports(spec, fromDir);
    }
    const hit = resolveTsModuleFile([fromDir], spec, readFile);
    if (hit) {
      const cached = cache.get(hit.filePath);
      if (cached) return cached;
      return loadModuleExports(hit.text, hit.filePath, undefined, readFile, cache);
    }
    return loadLibraryExports(spec, fromDir);
  };
  const defaultIsPromise = (x: unknown): boolean =>
    x != null && typeof (x as { then?: unknown }).then === "function" &&
    typeof (x as { catch?: unknown }).catch === "function" &&
    typeof (x as { finally?: unknown }).finally === "function";
  const exposeEntry =
    entry && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(entry)
      ? `\nif (typeof exports[${JSON.stringify(entry)}] === "undefined") { try { if (typeof ${entry} === "function") exports[${JSON.stringify(entry)}] = ${entry}; } catch (_) {} }\n`
      : "";
  const fn = new Function(
    "module",
    "exports",
    "require",
    "isPromise",
    `${outputText}${exposeEntry}`,
  );
  fn(mod, mod.exports, requireStub, defaultIsPromise);
  cache.set(abs, mod.exports);
  return mod.exports;
}

function loadFunctions(
  sourceText: string,
  fileName: string,
  _names: string[],
  entry: string,
  readFile?: VirtualFileReader,
): Record<string, AnyFn> {
  return loadModuleExports(sourceText, fileName, entry, readFile, new Map()) as Record<string, AnyFn>;
}

const INT_DOMAIN = [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8, 9, -9, 10, -10];
const STRING_DOMAIN = ["", "0", "5", "05", "a", "ab", "aa", "hello", ":", "-1"];

function domainFor(t: LeanType, allowUndefined = false): unknown[] {
  if (t === "Int") return INT_DOMAIN;
  if (t === "Bool") return [false, true];
  if (t === "String") return STRING_DOMAIN;
  if (t === "Unit") return [undefined];
  if (t === "TsErr") return [undefined, null, false, 0, "", 1, "err", new Error("boom")];
  if (t === "TsError") return [new Error("boom"), new RangeError("out of range")];
  if (t === "TsRegExpMatch") {
    const mk = (arr: string[], index: number, input: string): RegExpMatchArray => {
      const m = [...arr] as RegExpMatchArray;
      m.index = index;
      m.input = input;
      return m;
    };
    return [mk([""], 0, ""), mk(["a", "b"], 0, "ab")];
  }
  if (typeof t !== "string" && t.kind === "fun") {
    // Sample functions for refutation search (only reached when a proof fails).
    const isThrowingCod = isExceptType(t.cod);
    const innerCod = isExceptType(t.cod) ? t.cod.elem : t.cod;
    const codSamples = domainFor(innerCod, allowUndefined || isThrowingCod);
    const fns: unknown[] = [];
    if (sameLeanType(t.dom, innerCod)) fns.push(tagFn("(x) => x", (x: unknown) => x));
    if (isThrowingCod && isOptionType(innerCod)) {
      if (allowUndefined) fns.push(tagFn("() => undefined", () => undefined));
      fns.push(tagFn("() => null", () => null));
      for (const c of domainFor(innerCod.elem, allowUndefined).slice(0, 2)) {
        const lbl = `() => ${formatValue(c)}`;
        fns.push(tagFn(lbl, () => (c !== null && typeof c === "object" ? JSON.parse(JSON.stringify(c)) : c)));
      }
    } else {
      for (const c of codSamples.slice(0, isThrowingCod ? 3 : 2)) {
        const lbl = `() => ${formatValue(c)}`;
        fns.push(tagFn(lbl, () => (c !== null && typeof c === "object" ? JSON.parse(JSON.stringify(c)) : c)));
      }
    }
    if (isThrowingCod) {
      fns.push(
        tagFn("() => { throw undefined; }", () => { throw undefined; }),
        tagFn('() => { throw "err"; }', () => { throw "err"; }),
        tagFn('() => { throw new Error("boom"); }', () => { throw new Error("boom"); }),
        tagFn("() => { throw null; }", () => { throw null; }),
      );
    }
    return fns;
  }
  if (t.kind === "except") {
    return domainFor(t.elem, allowUndefined);
  }
  if (t.kind === "prod") {
    const a = domainFor(t.fst, allowUndefined);
    const b = domainFor(t.snd, allowUndefined);
    const out: unknown[] = [];
    for (const x of a) for (const y of b) out.push([x, y]);
    return out.slice(0, 512);
  }
  if (t.kind === "list") {
    const e = domainFor(t.elem, allowUndefined).slice(0, 3);
    const out: unknown[][] = [[], [e[0]], [e[0], e[1]], [e[0], e[1], e[2]]];
    return out.filter((a) => a.every((x) => x !== undefined));
  }
  if (t.kind === "option") {
    const base = allowUndefined ? [undefined, null] : [null];
    return [...base, ...domainFor(t.elem, allowUndefined).slice(0, 5)];
  }
  if (t.kind === "nullish") {
    return [undefined, null, ...domainFor(t.elem, allowUndefined).slice(0, 5)];
  }
  if (t.kind === "async") {
    return domainFor(t.elem, allowUndefined).slice(0, 5);
  }
  if (t.kind === "record") {
    const fieldDoms = t.fields.map((f) =>
      domainFor(f.type, allowUndefined).slice(0, typeof f.type !== "string" && f.type.kind === "fun" ? 8 : 3),
    );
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
  if (t.kind === "taggedUnion") {
    const out: Record<string, unknown>[] = [];
    for (const b of t.branches) {
      const tagVal = t.tagType === "Bool" ? b.tagKey === "true" : b.tagKey;
      if (b.payload.fields.length === 0) {
        out.push({ [t.tagField]: tagVal });
      } else {
        for (const rec of domainFor(b.payload, allowUndefined).slice(0, 4) as Record<string, unknown>[]) {
          out.push({ [t.tagField]: tagVal, ...rec });
        }
      }
    }
    return out;
  }
  if (t.kind === "typeofUnion") {
    const out: unknown[] = [];
    for (const b of t.branches) {
      out.push(...domainFor(b.type, allowUndefined).slice(0, 4));
    }
    return out;
  }
  if (t.kind === "opaque") {
    if (t.name === "any" || t.name === "unknown") {
      return [null, undefined, 0, "", false, { __opaque: t.name, id: 1 }, { __opaque: t.name, id: 2 }];
    }
    return [{ __opaque: t.name, id: 1 }, { __opaque: t.name, id: 2 }];
  }
  return [];
}

function valuesEqual(a: unknown, b: unknown): boolean {
  if (isThrownOutcome(a) || isThrownOutcome(b)) {
    if (!isThrownOutcome(a) || !isThrownOutcome(b)) return false;
    if (a.error instanceof Error && b.error instanceof Error) {
      return a.error.name === b.error.name && a.error.message === b.error.message;
    }
    return valuesEqual(a.error, b.error);
  }
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number" && Number.isNaN(a) && Number.isNaN(b)) return true;
  if (a instanceof Error && b instanceof Error) {
    return a.name === b.name && a.message === b.message;
  }
  if (a !== null && b !== null && typeof a === "object" && typeof b === "object") {
    if (Array.isArray(a) !== Array.isArray(b)) return false;
    if (Array.isArray(a) && Array.isArray(b)) {
      return a.length === b.length && a.every((x, i) => valuesEqual(x, b[i]));
    }
    const ka = Object.keys(a as Record<string, unknown>).sort();
    const kb = Object.keys(b as Record<string, unknown>).sort();
    if (ka.length !== kb.length) return false;
    for (let i = 0; i < ka.length; i++) {
      if (ka[i] !== kb[i]) return false;
      if (!valuesEqual((a as Record<string, unknown>)[ka[i]!], (b as Record<string, unknown>)[kb[i]!])) return false;
    }
    return true;
  }
  return false;
}

function evalOutcome(fn: AnyFn, args: unknown[]): unknown {
  try {
    return fn(...args);
  } catch (error) {
    return { __reproofThrown: true, error } satisfies ThrownOutcome;
  }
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
  beforeReadFile?: VirtualFileReader,
  afterReadFile?: VirtualFileReader,
): Counterexample | null {
  const oldFns = loadFunctions(beforeText, beforeFile, beforeNames, entry, beforeReadFile);
  const newFns = loadFunctions(afterText, afterFile, afterNames, afterEntry, afterReadFile);
  const oldFn = oldFns[entry];
  const newFn = newFns[afterEntry];
  if (!oldFn || !newFn) return null;

  const allowUndefined = /\bundefined\b/.test(beforeText) || /\bundefined\b/.test(afterText);
  const domains = params.map((p, i) => {
    const b = intBounds?.[i];
    return b && p.type === "Int" ? boundedIntDomain(b.lo, b.hi) : domainFor(p.type, allowUndefined);
  });
  let tried = 0;
  const args: unknown[] = new Array(params.length);

  const visit = (i: number): Counterexample | null => {
    if (tried >= maxCombos) return null;
    if (i === domains.length) {
      tried += 1;
      const a = evalOutcome(oldFn, args);
      const b = evalOutcome(newFn, args);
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
  if (isThrownOutcome(v)) {
    const err = v.error;
    if (err instanceof Error) return `throws ${err.name}: ${err.message}`;
    return `throws ${formatValue(err)}`;
  }
  if (typeof v === "function") {
    const lbl = (v as { __reproofLabel?: string }).__reproofLabel;
    return lbl ?? "[Function]";
  }
  if (v instanceof Error) return `${v.name}(${JSON.stringify(v.message)})`;
  if (typeof v === "string" || Array.isArray(v)) return JSON.stringify(v);
  if (v !== null && typeof v === "object") {
    const entries = Object.entries(v as Record<string, unknown>).map(([k, val]) => `${k}: ${formatValue(val)}`);
    return `{ ${entries.join(", ")} }`;
  }
  return String(v);
}
