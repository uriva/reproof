// Adversarial JS differential checker (`reproof fuzz`).
//
// Complements the Lean prover by executing the *real* before and after TS
// implementations (even when their bodies use arbitrary JS outside the Lean
// subset) over adversarial JS edge cases:
//   - IEEE-754 floats (-9.9, 0.1, 2.5, -0, NaN, Infinity, -Infinity)
//   - sparse arrays (holes), falsy values, empty/singleton arrays
//   - Symbol.isConcatSpreadable = undefined / false / true, length = Infinity
//   - Promises, rejections, plain thenables, mixed sync/async callbacks
//   - adversarial callback returns/throws (undefined, null, "", 0, false)
//   - sync throws vs async rejections, and per-probe timeout (catches hangs)
import { readFileSync, statSync } from "node:fs";
import { createRequire, isBuiltin } from "node:module";
import { dirname, resolve } from "node:path";
import vm from "node:vm";
import ts from "typescript";
import { desugarClasses } from "./desugar-classes.js";
import {
  ensureReflectMetadata,
  loadLibraryExports,
  makeImportMeta,
  resolveReflectMetadataEntry,
  transpileToCommonJs,
} from "./libload.js";
import { resolveTsConfigPathTargets } from "./resolve-types.js";

/** Virtual file reader returning file contents at `absPath`, or `null` if absent. */
export type VirtualFileReader = (absPath: string) => string | null;

export interface FuzzSourceOptions {
  beforeReadFile?: VirtualFileReader;
  afterReadFile?: VirtualFileReader;
}

export interface FuzzDiscrepancy {
  label: string;
  before: string;
  after: string;
  tried: number;
}

export interface FuzzResult {
  ok: boolean;
  tried: number;
  discrepancy?: FuzzDiscrepancy;
  error?: string;
}

interface Outcome {
  kind: "sync" | "promise-ok" | "promise-err" | "throw" | "timeout";
  value?: unknown;
  errorName?: string;
  errorMessage?: string;
  isPrimitiveError?: boolean;
}

interface ParamHint {
  kind: "number" | "string" | "boolean" | "array" | "fn" | "record" | "map" | "set" | "weakset" | "weakmap" | "unknown";
  nullable?: boolean;
  fields?: Array<{ name: string; hint: ParamHint }>;
  returnsBool?: boolean;
  returnsArray?: boolean;
}

interface FnSignatureHints {
  params: ParamHint[];
  isCurried: boolean;
  /** True when the entry is a desugared stateful class method taking a synthetic `__self` state parameter. */
  hasSyntheticSelf?: boolean;
}

function isPromiseLike(x: unknown): x is Promise<unknown> {
  if (x == null || (typeof x !== "object" && typeof x !== "function")) return false;
  try {
    return (
      typeof (x as { then?: unknown }).then === "function" &&
      typeof (x as { catch?: unknown }).catch === "function" &&
      typeof (x as { finally?: unknown }).finally === "function"
    );
  } catch {
    return false;
  }
}

function maybeDesugarForEntry(
  sourceText: string,
  filePath: string,
  entryName?: string,
  resolveDir?: string,
  readFile?: VirtualFileReader,
): string {
  if (!entryName || !entryName.includes("__")) return sourceText;
  const abs = resolve(filePath);
  const dirs = resolveDir ? [resolve(resolveDir), dirname(abs)] : [dirname(abs)];
  try {
    return desugarClasses(
      sourceText,
      abs,
      entryName,
      (_node, msg) => {
        throw new Error(msg);
      },
      { resolveDirs: dirs, readFile },
    ).source;
  } catch {
    return sourceText;
  }
}

function readDiskFile(absPath: string): string | null {
  try {
    if (!statSync(absPath).isFile()) return null;
    return readFileSync(absPath, "utf8");
  } catch {
    return null;
  }
}

/** Transpile and load a TS source string (recursively resolving local `.ts`
 *  imports via `readFile` and installed packages via `libload.ts`) inside a
 *  vm context so synchronous infinite loops can be terminated cleanly via
 *  `timeout`. */
function loadSourceInVm(
  sourceText: string,
  filePath: string,
  ctx: vm.Context,
  cache = new Map<string, unknown>(),
  entryName?: string,
  resolveDir?: string,
  readFile: VirtualFileReader = readDiskFile,
): Record<string, unknown> {
  const abs = resolve(filePath);
  if (abs.endsWith(".json")) {
    const parsed = JSON.parse(sourceText) as Record<string, unknown>;
    cache.set(abs, parsed);
    return parsed;
  }
  const effectiveSource = maybeDesugarForEntry(sourceText, abs, entryName, resolveDir, readFile);
  const outputText = transpileToCommonJs(effectiveSource, abs);
  const mod: { exports: unknown } = { exports: {} };
  cache.set(abs, mod.exports);
  const dir = resolveDir ? resolve(resolveDir) : dirname(abs);
  const nodeRequire = createRequire(resolve(dir, "__reproof__.js"));
  const localRequire = (spec: string): unknown => {
    const tryLocalBase = (baseAbs: string): { found: true; value: unknown } | { found: false } => {
      const stripped =
        baseAbs.endsWith(".js")
          ? baseAbs.slice(0, -3)
          : baseAbs.endsWith(".mjs") || baseAbs.endsWith(".cjs")
            ? baseAbs.slice(0, -4)
            : undefined;
      const candidates = [
        ...(stripped
          ? [`${stripped}.ts`, `${stripped}.tsx`, `${stripped}.mts`, `${stripped}.cts`]
          : []),
        baseAbs,
        `${baseAbs}.ts`,
        `${baseAbs}.tsx`,
        `${baseAbs}.mts`,
        `${baseAbs}.cts`,
        `${baseAbs}.js`,
        `${baseAbs}.mjs`,
        `${baseAbs}.cjs`,
        resolve(baseAbs, "index.ts"),
        resolve(baseAbs, "index.tsx"),
        resolve(baseAbs, "index.js"),
        resolve(baseAbs, "index.cjs"),
        resolve(baseAbs, "index.mjs"),
      ];
      for (const c of candidates) {
        if (cache.has(c)) return { found: true, value: cache.get(c) };
        const text = readFile(c);
        if (text !== null) {
          return { found: true, value: loadSourceInVm(text, c, ctx, cache, undefined, undefined, readFile) };
        }
      }
      return { found: false };
    };
    if (spec.startsWith("./") || spec.startsWith("../")) {
      const hit = tryLocalBase(resolve(dir, spec));
      if (hit.found) return hit.value;
      throw new Error(`cannot resolve relative import '${spec}' from '${dir}'`);
    }
    if (spec.startsWith("node:") || isBuiltin(spec)) {
      return nodeRequire(spec);
    }
    try {
      return loadLibraryExports(spec, dir);
    } catch (e) {
      const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(dir, spec, readFile);
      for (const target of [...pathTargets, ...baseUrlTargets]) {
        const hit = tryLocalBase(target);
        if (hit.found) return hit.value;
      }
      throw e;
    }
  };
  const exposeEntry =
    entryName && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(entryName)
      ? `\nif (typeof exports[${JSON.stringify(entryName)}] === "undefined") { try { if (typeof ${entryName} === "function") exports[${JSON.stringify(entryName)}] = ${entryName}; } catch (_) {} }\n`
      : "";
  const wrapper = new vm.Script(
    `(function(exports, require, module, __filename, __dirname, __reproof_import_meta) {\n${outputText}${exposeEntry}\n})`,
    { filename: abs },
  );
  const fn = wrapper.runInContext(ctx, { timeout: 2000 }) as (
    e: unknown,
    r: unknown,
    m: unknown,
    filename: string,
    dirPath: string,
    importMeta: { url: string; dirname: string; filename: string },
  ) => void;
  try {
    fn(mod.exports, localRequire, mod, abs, dirname(abs), makeImportMeta(abs));
  } catch (e) {
    cache.delete(abs);
    throw e;
  }
  cache.set(abs, mod.exports);
  return mod.exports as Record<string, unknown>;
}

function classifyTypeNode(
  t: ts.TypeNode | undefined,
  sf: ts.SourceFile,
  typeMap: Map<string, ts.TypeNode | ts.InterfaceDeclaration>,
  seen = new Set<string>(),
): ParamHint {
  if (!t) return { kind: "unknown", nullable: true };
  if (ts.isParenthesizedTypeNode(t)) return classifyTypeNode(t.type, sf, typeMap, seen);
  if (t.kind === ts.SyntaxKind.NumberKeyword || t.kind === ts.SyntaxKind.BigIntKeyword) return { kind: "number" };
  if (t.kind === ts.SyntaxKind.StringKeyword) return { kind: "string" };
  if (t.kind === ts.SyntaxKind.BooleanKeyword) return { kind: "boolean" };
  if (t.kind === ts.SyntaxKind.AnyKeyword || t.kind === ts.SyntaxKind.UnknownKeyword) {
    return { kind: "unknown", nullable: true };
  }
  if (ts.isUnionTypeNode(t)) {
    let nullable = false;
    const nonNull: ts.TypeNode[] = [];
    for (const part of t.types) {
      if (
        part.kind === ts.SyntaxKind.UndefinedKeyword ||
        part.kind === ts.SyntaxKind.NullKeyword ||
        (ts.isLiteralTypeNode(part) && part.literal.kind === ts.SyntaxKind.NullKeyword)
      ) {
        nullable = true;
      } else {
        nonNull.push(part);
      }
    }
    if (nonNull.length === 1) {
      const inner = classifyTypeNode(nonNull[0], sf, typeMap, seen);
      return { ...inner, nullable: inner.nullable || nullable };
    }
    return { kind: "unknown", nullable: true };
  }
  const text = t.getText(sf);
  if (ts.isArrayTypeNode(t) || text.startsWith("Array<") || text.startsWith("ReadonlyArray<") || text.endsWith("[]")) {
    return { kind: "array" };
  }
  if (text === "Map" || text.startsWith("Map<") || text.startsWith("ReadonlyMap<")) return { kind: "map" };
  if (text === "Set" || text.startsWith("Set<") || text.startsWith("ReadonlySet<")) return { kind: "set" };
  if (text === "WeakSet" || text.startsWith("WeakSet<")) return { kind: "weakset" };
  if (text === "WeakMap" || text.startsWith("WeakMap<")) return { kind: "weakmap" };
  if (ts.isFunctionTypeNode(t) || /\bFunc\b|\bUnary\b|=>/.test(text)) {
    return {
      kind: "fn",
      returnsBool: /=>\s*(boolean|Promise<boolean>)/.test(text),
      returnsArray: /=>\s*.*\[\]/.test(text),
    };
  }
  if (ts.isTypeLiteralNode(t)) {
    const fields: Array<{ name: string; hint: ParamHint }> = [];
    for (const m of t.members) {
      if (ts.isPropertySignature(m) && ts.isIdentifier(m.name)) {
        const hint = classifyTypeNode(m.type, sf, typeMap, seen);
        fields.push({ name: m.name.text, hint: m.questionToken ? { ...hint, nullable: true } : hint });
      } else if (ts.isMethodSignature(m) && ts.isIdentifier(m.name)) {
        fields.push({ name: m.name.text, hint: { kind: "fn" } });
      }
    }
    return { kind: "record", fields };
  }
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName)) {
    const refName = t.typeName.text;
    if (!seen.has(refName)) {
      const decl = typeMap.get(refName);
      if (decl) {
        const nextSeen = new Set(seen);
        nextSeen.add(refName);
        if (ts.isInterfaceDeclaration(decl)) {
          const fields: Array<{ name: string; hint: ParamHint }> = [];
          for (const m of decl.members) {
            if (ts.isPropertySignature(m) && ts.isIdentifier(m.name)) {
              const hint = classifyTypeNode(m.type, sf, typeMap, nextSeen);
              fields.push({ name: m.name.text, hint: m.questionToken ? { ...hint, nullable: true } : hint });
            } else if (ts.isMethodSignature(m) && ts.isIdentifier(m.name)) {
              fields.push({ name: m.name.text, hint: { kind: "fn" } });
            }
          }
          return { kind: "record", fields };
        }
        return classifyTypeNode(decl, sf, typeMap, nextSeen);
      }
    }
  }
  return { kind: "unknown", nullable: true };
}

/** Inspect the entry function's TS AST to pick targeted adversarial probes. */
function inferParamHints(
  sourceText: string,
  fileName: string,
  entry: string,
  resolveDir?: string,
  readFile?: VirtualFileReader,
): FnSignatureHints {
  const effectiveSource = maybeDesugarForEntry(sourceText, fileName, entry, resolveDir, readFile);
  const sf = ts.createSourceFile(fileName, effectiveSource, ts.ScriptTarget.Latest, true);
  const typeMap = new Map<string, ts.TypeNode | ts.InterfaceDeclaration>();
  for (const stmt of sf.statements) {
    if (ts.isTypeAliasDeclaration(stmt)) typeMap.set(stmt.name.text, stmt.type);
    else if (ts.isInterfaceDeclaration(stmt)) typeMap.set(stmt.name.text, stmt);
  }

  let params: readonly ts.ParameterDeclaration[] | undefined;
  let isCurried = false;
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name?.text === entry) {
      params = stmt.parameters;
      if (stmt.type && ts.isFunctionTypeNode(stmt.type)) isCurried = true;
      break;
    }
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.name.text === entry && d.initializer) {
          if (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)) {
            params = d.initializer.parameters;
            if (
              (d.initializer.type && ts.isFunctionTypeNode(d.initializer.type)) ||
              ts.isArrowFunction(d.initializer.body) ||
              ts.isFunctionExpression(d.initializer.body)
            ) {
              isCurried = true;
            }
            break;
          }
        }
      }
    }
  }
  if (!params) return { params: [], isCurried: false };
  const hasSyntheticSelf =
    params.length > 0 && ts.isIdentifier(params[0]!.name) && params[0]!.name.text === "__self";
  return {
    params: params.map((p): ParamHint => {
      const hint = classifyTypeNode(p.type, sf, typeMap);
      return p.questionToken || p.initializer ? { ...hint, nullable: true } : hint;
    }),
    isCurried,
    hasSyntheticSelf,
  };
}

interface ProbeCase {
  label: string;
  makeArgs: () => unknown[];
  /** If the entry is curried (returns a function), apply these follow-up args. */
  makeCurriedArgs?: () => unknown[];
}

function makeSparse(): unknown[] {
  const a: unknown[] = [1, 2, 3];
  delete a[1];
  return a;
}

function makeSpreadableUndef(): unknown[] {
  const a: unknown[] = [1, 2];
  (a as unknown as Record<symbol, unknown>)[Symbol.isConcatSpreadable] = undefined;
  return a;
}

function makeNonSpreadable(): unknown[] {
  const a: unknown[] = [1, 2];
  (a as unknown as Record<symbol, unknown>)[Symbol.isConcatSpreadable] = false;
  return a;
}

function makeInfiniteSpreadable(): Record<PropertyKey, unknown> {
  return { length: Infinity, [Symbol.isConcatSpreadable]: true };
}

function makePlainThenable(v: number): { then: (r: (x: number) => void) => void } {
  return { then: (r) => r(v) };
}

interface FnProbe {
  name: string;
  mk: () => (...a: unknown[]) => unknown;
}

function makeRejectedPromise(reason: unknown): Promise<never> {
  const p = Promise.reject(reason);
  // Prevent Node's unhandledRejection hook from aborting the CLI if a non-async
  // function stores the rejected promise in an array without awaiting it.
  p.catch(() => {});
  return p;
}

const ADVERSARIAL_FN_PROBES: FnProbe[] = [
  { name: "returns undefined", mk: () => () => undefined },
  { name: "returns null", mk: () => () => null },
  { name: "returns ''", mk: () => () => "" },
  { name: "returns 0", mk: () => () => 0 },
  { name: "returns false", mk: () => () => false },
  { name: "returns 1", mk: () => () => 1 },
  { name: "throws undefined", mk: () => () => { throw undefined; } },
  { name: "throws null", mk: () => () => { throw null; } },
  { name: "throws ''", mk: () => () => { throw ""; } },
  { name: "sync throw", mk: () => () => { throw new Error("boom"); } },
  { name: "async returns undefined", mk: () => () => Promise.resolve(undefined) },
  { name: "async returns null", mk: () => () => Promise.resolve(null) },
  { name: "async reject undefined", mk: () => () => makeRejectedPromise(undefined) },
  { name: "async reject", mk: () => () => makeRejectedPromise(new Error("boom")) },
  { name: "sync id", mk: () => (x: unknown) => x },
  { name: "sync gt1", mk: () => (x: unknown) => (x as number) > 1 },
  { name: "sync neg", mk: () => (x: unknown) => -(x as number) },
  { name: "sync pair", mk: () => (x: unknown) => [x, x] },
  { name: "async gt1", mk: () => (x: unknown) => Promise.resolve((x as number) > 1) },
  { name: "async neg", mk: () => (x: unknown) => Promise.resolve(-(x as number)) },
  { name: "async pair", mk: () => (x: unknown) => Promise.resolve([x, x]) },
  {
    name: "mixed sync/async",
    mk: () => {
      let i = 0;
      return (x: unknown) => (i++ % 2 === 0 ? Promise.resolve((x as number) > 1) : (x as number) > 1);
    },
  },
  { name: "spreadable=undefined", mk: () => () => makeSpreadableUndef() },
  { name: "spreadable=false", mk: () => () => makeNonSpreadable() },
  { name: "spreadable length=Infinity", mk: () => () => makeInfiniteSpreadable() },
  { name: "sparse chunk", mk: () => () => makeSparse() },
];

function sampleValuesForHint(hint: ParamHint): Array<[string, () => unknown]> {
  const out: Array<[string, () => unknown]> = [];
  switch (hint.kind) {
    case "number":
      out.push(["0", () => 0], ["-0", () => -0], ["1", () => 1], ["-1", () => -1], ["2.5", () => 2.5], ["NaN", () => NaN], ["Infinity", () => Infinity]);
      break;
    case "string":
      out.push(["''", () => ""], ["'a'", () => "a"], ["'0'", () => "0"], ["'fallback'", () => "fallback"], ["'ab'", () => "ab"]);
      break;
    case "boolean":
      out.push(["false", () => false], ["true", () => true]);
      break;
    case "array":
      out.push(["[]", () => []], ["[1, 2, 3]", () => [1, 2, 3]], ["[0, '', null, undefined, false]", () => [0, "", null, undefined, false]], ["sparse [1,,3]", () => makeSparse()]);
      break;
    case "fn":
      for (const fp of ADVERSARIAL_FN_PROBES.slice(0, 16)) {
        out.push([fp.name, () => fp.mk()]);
      }
      break;
    case "map":
      out.push(["new Map()", () => new Map()], ["new Map([['k', 1]])", () => new Map([["k", 1]])]);
      break;
    case "set":
      out.push(["new Set()", () => new Set()], ["new Set(['a'])", () => new Set(["a"])]);
      break;
    case "weakset":
      out.push(["new WeakSet()", () => new WeakSet()]);
      break;
    case "weakmap":
      out.push(["new WeakMap()", () => new WeakMap()]);
      break;
    case "record": {
      const fields = hint.fields ?? [];
      const defaultForField = (h: ParamHint): [string, () => unknown] => {
        const vals = sampleValuesForHint(h);
        if (h.kind === "fn") return vals.find(([l]) => l === "returns 1") ?? vals[0]!;
        if (h.kind === "string") return vals.find(([l]) => l === "'fallback'") ?? vals[0]!;
        if (h.kind === "number") return vals.find(([l]) => l === "1") ?? vals[0]!;
        if (h.kind === "array") return vals.find(([l]) => l === "[1, 2, 3]") ?? vals[0]!;
        return vals[0] ?? ["0", () => 0];
      };
      const baseEntries = fields.map((f) => [f.name, defaultForField(f.hint)] as const);
      const makeBase = (): Record<string, unknown> => {
        const obj: Record<string, unknown> = {};
        for (const [name, [, mk]] of baseEntries) obj[name] = mk();
        return obj;
      };
      const baseLabel = `{${baseEntries.map(([name, [lbl]]) => `${name}: ${lbl}`).join(", ")}}`;
      out.push([baseLabel, makeBase]);
      for (const f of fields) {
        const fieldVals = f.hint.kind === "fn"
          ? ADVERSARIAL_FN_PROBES.slice(0, 14).map((fp): [string, () => unknown] => [fp.name, () => fp.mk()])
          : sampleValuesForHint(f.hint).slice(0, 4);
        for (const [lbl, mk] of fieldVals) {
          out.push([`{${f.name}: ${lbl}}`, () => ({ ...makeBase(), [f.name]: mk() })]);
        }
      }
      break;
    }
    default:
      out.push(
        ["undefined", () => undefined],
        ["null", () => null],
        ["0", () => 0],
        ["''", () => ""],
        ["false", () => false],
        ["1", () => 1],
        ["'a'", () => "a"],
        ["[]", () => []],
        ["[1, 2]", () => [1, 2]],
      );
      break;
  }
  if (hint.nullable && hint.kind !== "unknown") {
    out.unshift(["undefined", () => undefined], ["null", () => null]);
  }
  return out;
}

function buildProbes(sig: FnSignatureHints): ProbeCase[] {
  const hints = sig.params;
  const cases: ProbeCase[] = [];

  if (hints.length === 0) {
    return [{ label: "()", makeArgs: () => [] }];
  }

  // Single-param number probes
  if (hints.length === 1 && hints[0]!.kind === "number" && !hints[0]!.nullable) {
    for (const n of [0, -0, 1, -1, 2, 2.5, 0.1, -9.9, NaN, Infinity, -Infinity]) {
      cases.push({ label: `(${Object.is(n, -0) ? "-0" : String(n)})`, makeArgs: () => [n] });
    }
    return cases;
  }

  // Single-param string probes (includes Object.prototype keys & delimiter shapes)
  if (hints.length === 1 && hints[0]!.kind === "string" && !hints[0]!.nullable) {
    for (const s of ["", "a", "a,b", "a,b,c", "0", "toString", "constructor", "__proto__", "hasOwnProperty", "valueOf"]) {
      cases.push({ label: `(${JSON.stringify(s)})`, makeArgs: () => [s] });
    }
    return cases;
  }

  // Two-param number probes (e.g. range(start, end))
  if (
    hints.length === 2 &&
    hints[0]!.kind === "number" &&
    hints[1]!.kind === "number" &&
    !hints[0]!.nullable &&
    !hints[1]!.nullable
  ) {
    const pairs: [number, number][] = [
      [0, 0], [0, 3], [3, 0], [-2, 2], [0, 2.5], [0.1, 3.1], [-9.9, -3.9],
      [NaN, 3], [0, NaN], [0, Infinity], [-Infinity, 0],
    ];
    for (const [a, b] of pairs) {
      cases.push({ label: `(${a}, ${b})`, makeArgs: () => [a, b] });
    }
    return cases;
  }

  // (string, number) probes (e.g. charCodeAt / indexing OOB / slice)
  if (hints.length === 2 && hints[0]!.kind === "string" && hints[1]!.kind === "number") {
    const pairs: [string, number][] = [
      ["", 0], ["", -1], ["a", 0], ["a", 1], ["a", -1], ["ab", 2], ["ab", 5], ["a", NaN], ["abc", 1.5],
    ];
    for (const [s, n] of pairs) {
      cases.push({ label: `(${JSON.stringify(s)}, ${n})`, makeArgs: () => [s, n] });
    }
    return cases;
  }

  // (T, number) e.g. repeat(el, times)
  if (hints.length === 2 && hints[0]!.kind !== "fn" && hints[0]!.kind !== "record" && hints[1]!.kind === "number") {
    for (const n of [0, -1, 1, 3, 2.3, NaN, Infinity]) {
      cases.push({ label: `("a", ${n})`, makeArgs: () => ["a", n] });
    }
    return cases;
  }

  // Single-param array probes (e.g. sum, zip, sort)
  if (hints.length === 1 && hints[0]!.kind === "array" && !hints[0]!.nullable) {
    cases.push(
      { label: "([])", makeArgs: () => [[]] },
      { label: "([1])", makeArgs: () => [[1]] },
      { label: "([1, 2, 3])", makeArgs: () => [[1, 2, 3]] },
      { label: "([-1, 0.1, 0.2])", makeArgs: () => [[-1, 0.1, 0.2]] },
      { label: "([1, NaN, 2])", makeArgs: () => [[1, NaN, 2]] },
      { label: "(falsy [0, '', null, undefined, false])", makeArgs: () => [[0, "", null, undefined, false]] },
      { label: "(sparse [1,,3])", makeArgs: () => [makeSparse()] },
      { label: "([[1,2],[3,4]])", makeArgs: () => [[[1, 2], [3, 4]]] },
      { label: "([[1,2,3],[4]])", makeArgs: () => [[[1, 2, 3], [4]]] },
    );
    return cases;
  }

  // Higher-order curried functions: f => xs => ... (filter, map, mapCat, sortKey, min, max, complement)
  if (hints.length === 1 && hints[0]!.kind === "fn" && sig.isCurried) {
    const dataProbes: { name: string; mk: () => unknown[] }[] = [
      { name: "[]", mk: () => [[]] },
      { name: "[1]", mk: () => [[1]] },
      { name: "[3, 1, 2, 2]", mk: () => [[3, 1, 2, 2]] },
      { name: "falsy [0, '', null, undefined, false]", mk: () => [[0, "", null, undefined, false]] },
      { name: "[Promise(2), 1]", mk: () => [[Promise.resolve(2), 1]] },
      { name: "[1, thenable(99)]", mk: () => [[1, makePlainThenable(99)]] },
      { name: "sparse [1,,3]", mk: () => [makeSparse()] },
      { name: "scalar true", mk: () => [true] },
      { name: "scalar false", mk: () => [false] },
    ];
    for (const fp of ADVERSARIAL_FN_PROBES) {
      for (const dp of dataProbes) {
        cases.push({
          label: `(${fp.name})(${dp.name})`,
          makeArgs: () => [fp.mk()],
          makeCurriedArgs: () => dp.mk(),
        });
      }
    }
    return cases;
  }

  // Non-curried single-param function (fn, record, string, boolean, nullable, unknown)
  if (hints.length === 1) {
    for (const [lbl, mk] of sampleValuesForHint(hints[0]!)) {
      cases.push({ label: `(${lbl})`, makeArgs: () => [mk()] });
    }
    return cases;
  }

  // Multi-parameter functions (including callbacks at any index, records, nullables):
  // vary each parameter across its adversarial samples while holding others at representative defaults,
  // plus a small cross-product for 2-param functions.
  const perParam = hints.map((h) => sampleValuesForHint(h));
  const defaults = perParam.map((vals, i) => {
    const h = hints[i]!;
    if (h.kind === "fn") return vals.find(([l]) => l === "sync id") ?? vals[0]!;
    if (h.kind === "string") return vals.find(([l]) => l === "'fallback'") ?? vals[0]!;
    if (h.kind === "number") return vals.find(([l]) => l === "1") ?? vals[0]!;
    if (h.kind === "array") return vals.find(([l]) => l === "[1, 2, 3]") ?? vals[0]!;
    return vals[0]!;
  });

  const seenLabels = new Set<string>();
  const addCase = (items: Array<[string, () => unknown]>) => {
    if (cases.length >= 260) return;
    const label = `(${items.map(([l]) => l).join(", ")})`;
    if (seenLabels.has(label)) return;
    seenLabels.add(label);
    cases.push({ label, makeArgs: () => items.map(([, mk]) => mk()) });
  };

  for (let i = 0; i < hints.length; i++) {
    for (const sample of perParam[i]!) {
      const tuple = defaults.slice();
      tuple[i] = sample;
      addCase(tuple);
    }
  }
  if (hints.length === 2) {
    for (const a of perParam[0]!.slice(0, 10)) {
      for (const b of perParam[1]!.slice(0, 10)) {
        addCase([a, b]);
      }
    }
  }
  return cases;
}

function classifyThrown(e: unknown): { errorName: string; errorMessage: string; isPrimitiveError: boolean } {
  if (e === undefined) return { errorName: "undefined", errorMessage: "undefined", isPrimitiveError: true };
  if (e === null) return { errorName: "null", errorMessage: "null", isPrimitiveError: true };
  if (typeof e !== "object") return { errorName: typeof e, errorMessage: String(e), isPrimitiveError: true };
  const err = e as { name?: string; message?: string };
  return { errorName: err.name ?? "Object", errorMessage: err.message ?? String(e), isPrimitiveError: false };
}

async function runOne(
  ctx: vm.Context,
  fn: (...args: unknown[]) => unknown,
  args: unknown[],
  curriedArgs: unknown[] | undefined,
  timeoutMs: number,
): Promise<Outcome> {
  ctx.__reproof_fn = fn;
  ctx.__reproof_args = args;
  ctx.__reproof_curried = curriedArgs;
  const script = new vm.Script(
    `(function() {
      var r = __reproof_fn.apply(undefined, __reproof_args);
      if (typeof r === "function" && __reproof_curried !== undefined) {
        r = r.apply(undefined, __reproof_curried);
      }
      return r;
    })()`,
  );
  let res: unknown;
  try {
    res = script.runInContext(ctx, { timeout: timeoutMs });
  } catch (e: unknown) {
    const err = e as { code?: string } | null | undefined;
    if (err && typeof err === "object" && err.code === "ERR_SCRIPT_EXECUTION_TIMEOUT") return { kind: "timeout" };
    const info = classifyThrown(e);
    return { kind: "throw", ...info };
  }
  if (isPromiseLike(res)) {
    let timer: ReturnType<typeof setTimeout> | undefined;
    try {
      const settled = await Promise.race([
        res.then((v) => ({ ok: true as const, v })),
        new Promise<{ timeout: true }>((resolve) => {
          timer = setTimeout(() => resolve({ timeout: true }), timeoutMs);
          timer.unref?.();
        }),
      ]);
      if ("timeout" in settled) return { kind: "timeout" };
      return { kind: "promise-ok", value: settled.v };
    } catch (e: unknown) {
      const info = classifyThrown(e);
      return { kind: "promise-err", ...info };
    } finally {
      if (timer !== undefined) clearTimeout(timer);
    }
  }
  return { kind: "sync", value: res };
}

interface ClosureProbe {
  label: string;
  makeArgs: () => unknown[];
}

interface CompareBudget {
  remainingFnProbes: number;
  extraTried: number;
}

type CompareResult =
  | { equal: true }
  | { equal: false; detailLabel?: string; before?: string; after?: string };

const MAX_CLOSURE_PROBES_PER_ENTRY = 120;

function makeDecoratorProbe(): ClosureProbe {
  return {
    label: "({ constructor: { name: 'Demo' } }, 'handle', { value: fn })",
    makeArgs: () => [
      { constructor: { name: "Demo" } },
      "handle",
      {
        value: function handle() {
          return 0;
        },
        enumerable: true,
        configurable: true,
        writable: true,
      },
    ],
  };
}

function buildReturnedFnProbes(arity: number): ClosureProbe[] {
  if (arity <= 0) {
    return [
      { label: "()", makeArgs: () => [] },
      { label: "(0)", makeArgs: () => [0] },
      { label: "(1)", makeArgs: () => [1] },
      { label: "(-1)", makeArgs: () => [-1] },
      { label: "('a')", makeArgs: () => ["a"] },
      { label: "(undefined)", makeArgs: () => [undefined] },
      { label: "(null)", makeArgs: () => [null] },
      { label: "(1, 2)", makeArgs: () => [1, 2] },
      makeDecoratorProbe(),
    ];
  }
  if (arity === 1) {
    return [
      { label: "(0)", makeArgs: () => [0] },
      { label: "(1)", makeArgs: () => [1] },
      { label: "(-1)", makeArgs: () => [-1] },
      { label: "('')", makeArgs: () => [""] },
      { label: "('a')", makeArgs: () => ["a"] },
      { label: "(true)", makeArgs: () => [true] },
      { label: "(false)", makeArgs: () => [false] },
      { label: "(undefined)", makeArgs: () => [undefined] },
      { label: "(null)", makeArgs: () => [null] },
      { label: "([1, 2])", makeArgs: () => [[1, 2]] },
      { label: "({ a: 1 })", makeArgs: () => [{ a: 1 }] },
    ];
  }
  if (arity === 2) {
    return [
      { label: "(0, 0)", makeArgs: () => [0, 0] },
      { label: "(1, 2)", makeArgs: () => [1, 2] },
      { label: "(-1, 3)", makeArgs: () => [-1, 3] },
      { label: "(1)", makeArgs: () => [1] },
      { label: "('a', 'b')", makeArgs: () => ["a", "b"] },
      { label: "(undefined, undefined)", makeArgs: () => [undefined, undefined] },
      { label: "(null, null)", makeArgs: () => [null, null] },
      { label: "({ a: 1 }, 'k')", makeArgs: () => [{ a: 1 }, "k"] },
    ];
  }
  return [
    makeDecoratorProbe(),
    { label: "(0, 1, 2)", makeArgs: () => [0, 1, 2] },
    { label: "('a', 'b', 'c')", makeArgs: () => ["a", "b", "c"] },
    { label: "(undefined, undefined, undefined)", makeArgs: () => [undefined, undefined, undefined] },
    { label: "(null, null, null)", makeArgs: () => [null, null, null] },
  ];
}

type PropReadOutcome =
  | { ok: true; value: unknown }
  | { ok: false; errorName: string; errorMessage: string; isPrimitiveError: boolean };

function readPropSafe(obj: unknown, key: string | number): PropReadOutcome {
  try {
    return { ok: true, value: (obj as Record<string | number, unknown>)[key] };
  } catch (e: unknown) {
    return { ok: false, ...classifyThrown(e) };
  }
}

function formatThrownInfo(info: { errorName: string; errorMessage: string; isPrimitiveError: boolean }): string {
  return info.isPrimitiveError ? `threw ${info.errorMessage}` : `threw ${info.errorName}: ${info.errorMessage}`;
}

function comparePropReadError(
  a: Extract<PropReadOutcome, { ok: false }>,
  b: Extract<PropReadOutcome, { ok: false }>,
): boolean {
  if (a.errorName !== b.errorName) return false;
  if (a.isPrimitiveError || b.isPrimitiveError) return a.errorMessage === b.errorMessage;
  return true;
}

async function compareValuesAsync(
  ctxA: vm.Context,
  ctxB: vm.Context,
  a: unknown,
  b: unknown,
  timeoutMs: number,
  budget: CompareBudget,
  depth = 0,
  fnDepth = 0,
): Promise<CompareResult> {
  if (depth > 8) return { equal: true };
  if (Object.is(a, b)) return { equal: true };
  if (typeof a === "function" && typeof b === "function") {
    // Never compare functions by `.toString()` — probe both closures behaviorally
    // on deterministic synthetic inputs instead. When the probe budget or nesting
    // depth is exhausted, stay sound by not emitting a false discrepancy.
    if (fnDepth >= 1 || budget.remainingFnProbes <= 0) return { equal: true };
    const arity = Math.max(a.length, b.length);
    for (const probe of buildReturnedFnProbes(arity)) {
      if (budget.remainingFnProbes <= 0) break;
      budget.remainingFnProbes -= 1;
      budget.extraTried += 1;
      const argsA = probe.makeArgs();
      const argsB = probe.makeArgs();
      const resA = await runOne(ctxA, a as (...args: unknown[]) => unknown, argsA, undefined, timeoutMs);
      const resB = await runOne(ctxB, b as (...args: unknown[]) => unknown, argsB, undefined, timeoutMs);
      const resCmp = await compareOutcomesAsync(ctxA, ctxB, resA, resB, timeoutMs, budget, fnDepth + 1);
      if (!resCmp.equal) {
        return {
          equal: false,
          detailLabel: resCmp.detailLabel ? `${probe.label} -> ${resCmp.detailLabel}` : probe.label,
          before: resCmp.before ?? formatOutcome(resA),
          after: resCmp.after ?? formatOutcome(resB),
        };
      }
      if (resA.kind === "timeout") break;
      if (resA.kind === "sync" || resA.kind === "promise-ok") {
        // Check observable in-place mutations on mutable probe arguments (e.g., decorators).
        const argCmp = await compareValuesAsync(ctxA, ctxB, argsA, argsB, timeoutMs, budget, 0, fnDepth + 1);
        if (!argCmp.equal) {
          return {
            equal: false,
            detailLabel: `${probe.label} [mutated args]`,
            before: formatVal(argsA),
            after: formatVal(argsB),
          };
        }
      }
    }
    return { equal: true };
  }
  if (typeof a === "number" && typeof b === "number" && Number.isNaN(a) && Number.isNaN(b)) return { equal: true };
  if (typeof a === "number" && typeof b === "number" && a === 0 && b === 0) return { equal: true };
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return { equal: false };
  if (Array.isArray(a) !== Array.isArray(b)) return { equal: false };
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return { equal: false };
    for (let i = 0; i < a.length; i++) {
      if ((i in a) !== (i in b)) return { equal: false };
      if (i in a) {
        const ra = readPropSafe(a, i);
        const rb = readPropSafe(b, i);
        if (!ra.ok || !rb.ok) {
          if (!ra.ok && !rb.ok) {
            if (!comparePropReadError(ra, rb)) {
              return { equal: false, detailLabel: `[${i}]`, before: formatThrownInfo(ra), after: formatThrownInfo(rb) };
            }
            continue;
          }
          return {
            equal: false,
            detailLabel: `[${i}]`,
            before: ra.ok ? formatVal(ra.value) : formatThrownInfo(ra),
            after: rb.ok ? formatVal(rb.value) : formatThrownInfo(rb),
          };
        }
        const cmp = await compareValuesAsync(ctxA, ctxB, ra.value, rb.value, timeoutMs, budget, depth + 1, fnDepth);
        if (!cmp.equal) return cmp;
      }
    }
    return { equal: true };
  }
  // Compare plain thenables or plain objects by own enumerable keys (handling throwing getters safely)
  let ka: string[];
  let kb: string[];
  let kaErr: ReturnType<typeof classifyThrown> | undefined;
  let kbErr: ReturnType<typeof classifyThrown> | undefined;
  try {
    ka = Object.keys(a as Record<string, unknown>);
  } catch (e: unknown) {
    ka = [];
    kaErr = classifyThrown(e);
  }
  try {
    kb = Object.keys(b as Record<string, unknown>);
  } catch (e: unknown) {
    kb = [];
    kbErr = classifyThrown(e);
  }
  if (kaErr || kbErr) {
    if (kaErr && kbErr) {
      return comparePropReadError({ ok: false, ...kaErr }, { ok: false, ...kbErr })
        ? { equal: true }
        : { equal: false, detailLabel: "Object.keys()", before: formatThrownInfo(kaErr), after: formatThrownInfo(kbErr) };
    }
    return {
      equal: false,
      detailLabel: "Object.keys()",
      before: kaErr ? formatThrownInfo(kaErr) : formatVal(a),
      after: kbErr ? formatThrownInfo(kbErr) : formatVal(b),
    };
  }
  if (ka.length !== kb.length) return { equal: false };
  for (const k of ka) {
    if (!(k in (b as Record<string, unknown>))) return { equal: false };
    const ra = readPropSafe(a, k);
    const rb = readPropSafe(b, k);
    if (!ra.ok || !rb.ok) {
      if (!ra.ok && !rb.ok) {
        if (!comparePropReadError(ra, rb)) {
          return { equal: false, detailLabel: `.${k}`, before: formatThrownInfo(ra), after: formatThrownInfo(rb) };
        }
        continue;
      }
      return {
        equal: false,
        detailLabel: `.${k}`,
        before: ra.ok ? formatVal(ra.value) : formatThrownInfo(ra),
        after: rb.ok ? formatVal(rb.value) : formatThrownInfo(rb),
      };
    }
    const cmp = await compareValuesAsync(ctxA, ctxB, ra.value, rb.value, timeoutMs, budget, depth + 1, fnDepth);
    if (!cmp.equal) return cmp;
  }
  return { equal: true };
}

async function compareOutcomesAsync(
  ctxA: vm.Context,
  ctxB: vm.Context,
  a: Outcome,
  b: Outcome,
  timeoutMs: number,
  budget: CompareBudget,
  fnDepth = 0,
): Promise<CompareResult> {
  if (a.kind !== b.kind) return { equal: false };
  if (a.kind === "timeout") return { equal: true };
  if (a.kind === "throw" || a.kind === "promise-err") {
    if (a.errorName !== b.errorName) return { equal: false };
    if (a.isPrimitiveError || b.isPrimitiveError) return { equal: a.errorMessage === b.errorMessage };
    return { equal: true };
  }
  return compareValuesAsync(ctxA, ctxB, a.value, b.value, timeoutMs, budget, 0, fnDepth);
}

function formatOutcome(o: Outcome): string {
  if (o.kind === "timeout") return "<TIMEOUT / possible infinite loop>";
  if (o.kind === "throw") {
    return o.isPrimitiveError ? `threw ${o.errorMessage}` : `threw ${o.errorName}: ${o.errorMessage}`;
  }
  if (o.kind === "promise-err") {
    return o.isPrimitiveError ? `rejected ${o.errorMessage}` : `rejected ${o.errorName}: ${o.errorMessage}`;
  }
  const v = formatVal(o.value);
  return o.kind === "promise-ok" ? `Promise<${v}>` : v;
}

function formatVal(v: unknown, depth = 0): string {
  if (depth > 6) return "…";
  if (typeof v === "number") return Object.is(v, -0) ? "-0" : String(v);
  if (typeof v === "function") return "[Function]";
  if (Array.isArray(v)) {
    const items: string[] = [];
    for (let i = 0; i < Math.min(v.length, 12); i++) {
      if (i in v) {
        const r = readPropSafe(v, i);
        items.push(r.ok ? formatVal(r.value, depth + 1) : `<${formatThrownInfo(r)}>`);
      } else {
        items.push("<empty>");
      }
    }
    if (v.length > 12) items.push(`…(+${v.length - 12})`);
    return `[${items.join(", ")}]`;
  }
  if (v !== null && typeof v === "object") {
    try {
      const keys = Object.keys(v as Record<string, unknown>).slice(0, 12);
      const parts = keys.map((k) => {
        const r = readPropSafe(v, k);
        return `${k}: ${r.ok ? formatVal(r.value, depth + 1) : `<${formatThrownInfo(r)}>`}`;
      });
      return `{ ${parts.join(", ")} }`;
    } catch {
      try {
        return String(v);
      } catch {
        return "[Object]";
      }
    }
  }
  if (typeof v === "string") return JSON.stringify(v);
  try {
    return String(v);
  } catch {
    return "[Value]";
  }
}

const reflectSourceCache = new Map<string, string>();

function makeSandboxContext(fromDir?: string): { ctx: vm.Context; cleanup: () => void } {
  const timers = new Set<ReturnType<typeof setTimeout>>();
  const trackedSetTimeout = ((fn: (...args: unknown[]) => void, ms?: number, ...args: unknown[]) => {
    const t = setTimeout(
      (...a: unknown[]) => {
        timers.delete(t);
        fn(...a);
      },
      ms,
      ...args,
    );
    t.unref?.();
    timers.add(t);
    return t;
  }) as typeof setTimeout;
  const trackedClearTimeout = ((t?: ReturnType<typeof setTimeout>) => {
    if (t !== undefined) {
      timers.delete(t);
      clearTimeout(t);
    }
  }) as typeof clearTimeout;
  const intervals = new Set<ReturnType<typeof setInterval>>();
  const trackedSetInterval = ((fn: (...args: unknown[]) => void, ms?: number, ...args: unknown[]) => {
    const t = setInterval(() => {
      try {
        fn(...args);
      } catch {
        // Ignore uncaught errors in fuzzed timers
      }
    }, ms);
    intervals.add(t);
    return t;
  }) as typeof setInterval;
  const trackedClearInterval = ((t?: ReturnType<typeof setInterval>) => {
    if (t !== undefined) {
      intervals.delete(t);
      clearInterval(t);
    }
  }) as typeof clearInterval;
  const silentConsole = {
    log: () => {},
    info: () => {},
    warn: () => {},
    error: () => {},
    debug: () => {},
    trace: () => {},
    dir: () => {},
    time: () => {},
    timeEnd: () => {},
    assert: () => {},
  };
  const ctx = vm.createContext({
    console: silentConsole,
    setTimeout: trackedSetTimeout,
    clearTimeout: trackedClearTimeout,
    setInterval: trackedSetInterval,
    clearInterval: trackedClearInterval,
    Promise,
    Array,
    Object,
    Math,
    Number,
    String,
    Boolean,
    Symbol,
    Error,
    TypeError,
    RangeError,
    SyntaxError,
    Map,
    Set,
    WeakMap,
    WeakSet,
    JSON,
    Date,
    RegExp,
    URL,
    URLSearchParams,
    TextEncoder,
    TextDecoder,
    Buffer,
    BigInt,
    Uint8Array,
    ArrayBuffer,
    AbortController: globalThis.AbortController,
    AbortSignal: globalThis.AbortSignal,
    Headers: globalThis.Headers,
    Request: globalThis.Request,
    Response: globalThis.Response,
    FormData: globalThis.FormData,
    Blob: globalThis.Blob,
    DOMException: globalThis.DOMException,
    Event: globalThis.Event,
    EventTarget: globalThis.EventTarget,
    structuredClone: globalThis.structuredClone,
    queueMicrotask: globalThis.queueMicrotask,
    crypto: globalThis.crypto,
    performance: globalThis.performance,
    process,
  });
  if (fromDir) {
    ensureReflectMetadata(fromDir);
    const reflectEntry = resolveReflectMetadataEntry(fromDir);
    if (reflectEntry) {
      try {
        let src = reflectSourceCache.get(reflectEntry);
        if (src === undefined) {
          src = readFileSync(reflectEntry, "utf8");
          reflectSourceCache.set(reflectEntry, src);
        }
        new vm.Script(src, { filename: reflectEntry }).runInContext(ctx, { timeout: 2000 });
      } catch {
        // Non-fatal: let downstream module loading report if Reflect metadata is required.
      }
    }
  }
  return {
    ctx,
    cleanup: () => {
      for (const t of timers) clearTimeout(t);
      timers.clear();
      for (const t of intervals) clearInterval(t);
      intervals.clear();
    },
  };
}

export async function fuzzSourcePair(
  beforeText: string,
  afterText: string,
  beforePath: string,
  afterPath: string,
  entry: string,
  timeoutMs = 150,
  afterEntry = entry,
  resolveDir?: string,
  options?: FuzzSourceOptions,
): Promise<FuzzResult> {
  const beforeDir = resolveDir ? resolve(resolveDir) : dirname(resolve(beforePath));
  const afterDir = resolveDir ? resolve(resolveDir) : dirname(resolve(afterPath));
  const sandboxA = makeSandboxContext(beforeDir);
  const sandboxB = makeSandboxContext(afterDir);
  const ctxA = sandboxA.ctx;
  const ctxB = sandboxB.ctx;
  const swallowUnhandledRejection = (): void => {
    // Fuzzed async functions may spawn fire-and-forget promises (e.g. background
    // cleanup tasks) whose rejections are expected under adversarial probes.
  };
  process.on("unhandledRejection", swallowUnhandledRejection);
  try {
    let modA: Record<string, unknown>;
    let modB: Record<string, unknown>;
    try {
      modA = loadSourceInVm(beforeText, beforePath, ctxA, new Map(), entry, resolveDir, options?.beforeReadFile);
      modB = loadSourceInVm(afterText, afterPath, ctxB, new Map(), afterEntry, resolveDir, options?.afterReadFile);
    } catch (e) {
      return { ok: false, tried: 0, error: `failed to load modules: ${e instanceof Error ? e.message : String(e)}` };
    }
    const fnA = modA[entry];
    const fnB = modB[afterEntry];
    if (typeof fnA !== "function") return { ok: false, tried: 0, error: `before file does not expose function '${entry}'` };
    if (typeof fnB !== "function") return { ok: false, tried: 0, error: `after file does not expose function '${afterEntry}'` };

    const sigHints = inferParamHints(beforeText, beforePath, entry, resolveDir, options?.beforeReadFile);
    const sigHintsAfter = inferParamHints(afterText, afterPath, afterEntry, resolveDir, options?.afterReadFile);
    if (sigHints.hasSyntheticSelf && sigHintsAfter.hasSyntheticSelf) {
      const pA = sigHints.params[0];
      const pB = sigHintsAfter.params[0];
      const hintSig = (h: ParamHint): string =>
        h.kind === "record"
          ? `record{${(h.fields ?? []).map((f) => `${f.name}:${hintSig(f.hint)}`).sort().join(",")}}`
          : h.kind;
      const layoutA = pA?.kind === "record" ? hintSig(pA) : "";
      const layoutB = pB?.kind === "record" ? hintSig(pB) : "";
      if (layoutA !== layoutB) {
        return {
          ok: false,
          tried: 0,
          error: "class instance state layout changed between before and after (cannot directly fuzz desugared __self state records)",
        };
      }
    }
    const probes = buildProbes(sigHints);

    let tried = 0;
    const budget: CompareBudget = { remainingFnProbes: MAX_CLOSURE_PROBES_PER_ENTRY, extraTried: 0 };
    for (const probe of probes) {
      tried += 1;
      const outA = await runOne(ctxA, fnA as (...a: unknown[]) => unknown, probe.makeArgs(), probe.makeCurriedArgs?.(), timeoutMs);
      const outB = await runOne(ctxB, fnB as (...a: unknown[]) => unknown, probe.makeArgs(), probe.makeCurriedArgs?.(), timeoutMs);
      const cmp = await compareOutcomesAsync(ctxA, ctxB, outA, outB, timeoutMs, budget);
      if (!cmp.equal) {
        const totalTried = tried + budget.extraTried;
        return {
          ok: false,
          tried: totalTried,
          discrepancy: {
            label: cmp.detailLabel ? `${entry}${probe.label} -> ${cmp.detailLabel}` : `${entry}${probe.label}`,
            before: cmp.before ?? formatOutcome(outA),
            after: cmp.after ?? formatOutcome(outB),
            tried: totalTried,
          },
        };
      }
    }
    return { ok: true, tried: tried + budget.extraTried };
  } finally {
    sandboxA.cleanup();
    sandboxB.cleanup();
    await new Promise<void>((r) => setImmediate(r));
    process.off("unhandledRejection", swallowUnhandledRejection);
  }
}

export async function fuzzPair(
  beforePath: string,
  afterPath: string,
  entry: string,
  timeoutMs = 150,
): Promise<FuzzResult> {
  const beforeText = readFileSync(beforePath, "utf8");
  const afterText = readFileSync(afterPath, "utf8");
  return fuzzSourcePair(beforeText, afterText, beforePath, afterPath, entry, timeoutMs);
}
