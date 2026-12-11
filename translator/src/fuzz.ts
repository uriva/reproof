// Adversarial JS differential checker (`reproof fuzz`).
//
// Complements the Lean prover by executing the *real* before and after TS
// implementations (even when their bodies use arbitrary JS outside the Lean
// subset) over adversarial JS edge cases:
//   - IEEE-754 floats (-9.9, 0.1, 2.5, -0, NaN, Infinity, -Infinity)
//   - sparse arrays (holes), falsy values, empty/singleton arrays
//   - Symbol.isConcatSpreadable = undefined / false / true, length = Infinity
//   - Promises, rejections, plain thenables, mixed sync/async callbacks
//   - sync throws vs async rejections, and per-probe timeout (catches hangs)
import { existsSync, readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import vm from "node:vm";
import ts from "typescript";
import { loadLibraryExports } from "./libload.js";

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
}

interface ParamHint {
  kind: "number" | "string" | "boolean" | "array" | "fn" | "record" | "unknown";
  fields?: string[];
  returnsBool?: boolean;
  returnsArray?: boolean;
}

function isPromiseLike(x: unknown): x is Promise<unknown> {
  return (
    x != null &&
    typeof (x as { then?: unknown }).then === "function" &&
    typeof (x as { catch?: unknown }).catch === "function" &&
    typeof (x as { finally?: unknown }).finally === "function"
  );
}

/** Transpile and load a TS file (recursively resolving local `.ts` imports
 *  and installed packages via `libload.ts`) inside a vm context so synchronous
 *  infinite loops can be terminated cleanly via `timeout`. */
function loadModuleInVm(filePath: string, ctx: vm.Context, cache = new Map<string, Record<string, unknown>>()): Record<string, unknown> {
  const abs = resolve(filePath);
  const cached = cache.get(abs);
  if (cached) return cached;
  const sourceText = readFileSync(abs, "utf8");
  const { outputText } = ts.transpileModule(sourceText, {
    fileName: abs,
    compilerOptions: {
      module: ts.ModuleKind.CommonJS,
      target: ts.ScriptTarget.ES2022,
      esModuleInterop: true,
    },
  });
  const mod: { exports: Record<string, unknown> } = { exports: {} };
  cache.set(abs, mod.exports);
  const dir = dirname(abs);
  const localRequire = (spec: string): unknown => {
    if (spec.startsWith("./") || spec.startsWith("../")) {
      const candidates = [resolve(dir, spec), resolve(dir, `${spec}.ts`), resolve(dir, `${spec}.js`)];
      for (const c of candidates) {
        if (existsSync(c)) return loadModuleInVm(c, ctx, cache);
      }
    }
    return loadLibraryExports(spec, dir);
  };
  const wrapper = new vm.Script(`(function(exports, require, module) {\n${outputText}\n})`, { filename: abs });
  const fn = wrapper.runInContext(ctx, { timeout: 2000 }) as (e: unknown, r: unknown, m: unknown) => void;
  fn(mod.exports, localRequire, mod);
  cache.set(abs, mod.exports);
  return mod.exports;
}

/** Inspect the entry function's TS AST to pick targeted adversarial probes. */
function inferParamHints(sourceText: string, fileName: string, entry: string): ParamHint[] {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  let params: readonly ts.ParameterDeclaration[] | undefined;
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name?.text === entry) {
      params = stmt.parameters;
      break;
    }
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.name.text === entry && d.initializer) {
          if (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)) {
            params = d.initializer.parameters;
            break;
          }
        }
      }
    }
  }
  if (!params) return [];
  return params.map((p): ParamHint => {
    const t = p.type;
    if (!t) return { kind: "unknown" };
    const text = t.getText(sf);
    if (t.kind === ts.SyntaxKind.NumberKeyword) return { kind: "number" };
    if (t.kind === ts.SyntaxKind.StringKeyword) return { kind: "string" };
    if (t.kind === ts.SyntaxKind.BooleanKeyword) return { kind: "boolean" };
    if (ts.isArrayTypeNode(t) || text.startsWith("Array<") || text.endsWith("[]")) return { kind: "array" };
    if (ts.isFunctionTypeNode(t) || /\bFunc\b|\bUnary\b|=>/.test(text)) {
      return {
        kind: "fn",
        returnsBool: /=>\s*(boolean|Promise<boolean>)/.test(text),
        returnsArray: /=>\s*.*\[\]/.test(text),
      };
    }
    if (ts.isTypeLiteralNode(t)) {
      const fields = t.members
        .filter(ts.isPropertySignature)
        .map((m) => (ts.isIdentifier(m.name) ? m.name.text : ""))
        .filter(Boolean);
      return { kind: "record", fields };
    }
    return { kind: "unknown" };
  });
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

function buildProbes(hints: ParamHint[]): ProbeCase[] {
  const cases: ProbeCase[] = [];

  // Single-param number probes
  if (hints.length === 1 && hints[0]!.kind === "number") {
    for (const n of [0, -0, 1, -1, 2, 2.5, 0.1, -9.9, NaN, Infinity, -Infinity]) {
      cases.push({ label: `(${Object.is(n, -0) ? "-0" : String(n)})`, makeArgs: () => [n] });
    }
    return cases;
  }

  // Two-param number probes (e.g. range(start, end))
  if (hints.length === 2 && hints[0]!.kind === "number" && hints[1]!.kind === "number") {
    const pairs: [number, number][] = [
      [0, 0], [0, 3], [3, 0], [-2, 2], [0, 2.5], [0.1, 3.1], [-9.9, -3.9],
      [NaN, 3], [0, NaN], [0, Infinity], [-Infinity, 0],
    ];
    for (const [a, b] of pairs) {
      cases.push({ label: `(${a}, ${b})`, makeArgs: () => [a, b] });
    }
    return cases;
  }

  // (T, number) e.g. repeat(el, times)
  if (hints.length === 2 && hints[1]!.kind === "number") {
    for (const n of [0, -1, 1, 3, 2.3, NaN, Infinity]) {
      cases.push({ label: `("a", ${n})`, makeArgs: () => ["a", n] });
    }
    return cases;
  }

  // Single-param array probes (e.g. sum, zip, sort)
  if (hints.length === 1 && hints[0]!.kind === "array") {
    cases.push(
      { label: "([])", makeArgs: () => [[]] },
      { label: "([1])", makeArgs: () => [[1]] },
      { label: "([1, 2, 3])", makeArgs: () => [[1, 2, 3]] },
      { label: "([-1, 0.1, 0.2])", makeArgs: () => [[-1, 0.1, 0.2]] },
      { label: "([1, NaN, 2])", makeArgs: () => [[1, NaN, 2]] },
      { label: "(sparse [1,,3])", makeArgs: () => [makeSparse()] },
      { label: "([[1,2],[3,4]])", makeArgs: () => [[[1, 2], [3, 4]]] },
      { label: "([[1,2,3],[4]])", makeArgs: () => [[[1, 2, 3], [4]]] },
    );
    return cases;
  }

  // Higher-order curried functions: f => xs => ... (filter, map, mapCat, sortKey, min, max, complement)
  if (hints.length >= 1 && hints[0]!.kind === "fn") {
    const fnProbes: { name: string; mk: () => (...a: unknown[]) => unknown }[] = [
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
      { name: "sync throw", mk: () => () => { throw new Error("boom"); } },
      { name: "async reject", mk: () => () => Promise.reject(new Error("boom")) },
      { name: "spreadable=undefined", mk: () => () => makeSpreadableUndef() },
      { name: "spreadable=false", mk: () => () => makeNonSpreadable() },
      { name: "spreadable length=Infinity", mk: () => () => makeInfiniteSpreadable() },
      { name: "sparse chunk", mk: () => () => makeSparse() },
    ];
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
    for (const fp of fnProbes) {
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

  // Fallback generic probes for any unknown signature
  const genericSingle: [string, () => unknown][] = [
    ["0", () => 0],
    ["-9.9", () => -9.9],
    ["NaN", () => NaN],
    ["Infinity", () => Infinity],
    ["''", () => ""],
    ["true", () => true],
    ["null", () => null],
    ["[]", () => []],
    ["[1, 2, 3]", () => [1, 2, 3]],
    ["sparse", () => makeSparse()],
  ];
  const arity = Math.max(1, hints.length);
  for (const [lbl, mk] of genericSingle) {
    cases.push({
      label: `(${Array(arity).fill(lbl).join(", ")})`,
      makeArgs: () => Array.from({ length: arity }, mk),
    });
  }
  return cases;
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
    const err = e as { code?: string; name?: string; message?: string };
    if (err?.code === "ERR_SCRIPT_EXECUTION_TIMEOUT") return { kind: "timeout" };
    return { kind: "throw", errorName: err?.name ?? typeof e, errorMessage: err?.message ?? String(e) };
  }
  if (isPromiseLike(res)) {
    try {
      const settled = await Promise.race([
        res.then((v) => ({ ok: true as const, v })),
        new Promise<{ timeout: true }>((resolve) => setTimeout(() => resolve({ timeout: true }), timeoutMs)),
      ]);
      if ("timeout" in settled) return { kind: "timeout" };
      return { kind: "promise-ok", value: settled.v };
    } catch (e: unknown) {
      const err = e as { name?: string; message?: string };
      return { kind: "promise-err", errorName: err?.name ?? typeof e, errorMessage: err?.message ?? String(e) };
    }
  }
  return { kind: "sync", value: res };
}

function deepEqualJs(a: unknown, b: unknown, depth = 0): boolean {
  if (depth > 8) return true;
  if (Object.is(a, b)) return true;
  if (typeof a === "function" && typeof b === "function") return a.toString() === b.toString();
  if (typeof a === "number" && typeof b === "number" && Number.isNaN(a) && Number.isNaN(b)) return true;
  if (typeof a === "number" && typeof b === "number" && a === 0 && b === 0) return true;
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
  if (Array.isArray(a) !== Array.isArray(b)) return false;
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if ((i in a) !== (i in b)) return false;
      if (i in a && !deepEqualJs(a[i], b[i], depth + 1)) return false;
    }
    return true;
  }
  // Compare plain thenables or plain objects by own enumerable keys
  const ka = Object.keys(a as Record<string, unknown>);
  const kb = Object.keys(b as Record<string, unknown>);
  if (ka.length !== kb.length) return false;
  for (const k of ka) {
    if (!(k in (b as Record<string, unknown>))) return false;
    if (!deepEqualJs((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k], depth + 1)) return false;
  }
  return true;
}

function outcomesEqual(a: Outcome, b: Outcome): boolean {
  if (a.kind !== b.kind) return false;
  if (a.kind === "timeout") return true;
  if (a.kind === "throw" || a.kind === "promise-err") return a.errorName === b.errorName;
  return deepEqualJs(a.value, b.value);
}

function formatOutcome(o: Outcome): string {
  if (o.kind === "timeout") return "<TIMEOUT / possible infinite loop>";
  if (o.kind === "throw") return `threw ${o.errorName}: ${o.errorMessage}`;
  if (o.kind === "promise-err") return `rejected ${o.errorName}: ${o.errorMessage}`;
  const v = formatVal(o.value);
  return o.kind === "promise-ok" ? `Promise<${v}>` : v;
}

function formatVal(v: unknown): string {
  if (typeof v === "number") return Object.is(v, -0) ? "-0" : String(v);
  if (typeof v === "function") return "[Function]";
  if (Array.isArray(v)) {
    const items: string[] = [];
    for (let i = 0; i < Math.min(v.length, 12); i++) {
      items.push(i in v ? formatVal(v[i]) : "<empty>");
    }
    if (v.length > 12) items.push(`…(+${v.length - 12})`);
    return `[${items.join(", ")}]`;
  }
  if (v !== null && typeof v === "object") {
    try {
      return JSON.stringify(v);
    } catch {
      return String(v);
    }
  }
  return String(v);
}

export async function fuzzPair(
  beforePath: string,
  afterPath: string,
  entry: string,
  timeoutMs = 150,
): Promise<FuzzResult> {
  const ctxA = vm.createContext({ console, setTimeout, clearTimeout, Promise, Array, Object, Math, Number, String, Boolean, Symbol, Error, TypeError, RangeError, Map, Set });
  const ctxB = vm.createContext({ console, setTimeout, clearTimeout, Promise, Array, Object, Math, Number, String, Boolean, Symbol, Error, TypeError, RangeError, Map, Set });
  let modA: Record<string, unknown>;
  let modB: Record<string, unknown>;
  try {
    modA = loadModuleInVm(beforePath, ctxA);
    modB = loadModuleInVm(afterPath, ctxB);
  } catch (e) {
    return { ok: false, tried: 0, error: `failed to load modules: ${e instanceof Error ? e.message : String(e)}` };
  }
  const fnA = modA[entry];
  const fnB = modB[entry];
  if (typeof fnA !== "function") return { ok: false, tried: 0, error: `before file does not export function '${entry}'` };
  if (typeof fnB !== "function") return { ok: false, tried: 0, error: `after file does not export function '${entry}'` };

  const beforeText = readFileSync(beforePath, "utf8");
  const hints = inferParamHints(beforeText, beforePath, entry);
  const probes = buildProbes(hints);

  let tried = 0;
  for (const probe of probes) {
    tried += 1;
    const outA = await runOne(ctxA, fnA as (...a: unknown[]) => unknown, probe.makeArgs(), probe.makeCurriedArgs?.(), timeoutMs);
    const outB = await runOne(ctxB, fnB as (...a: unknown[]) => unknown, probe.makeArgs(), probe.makeCurriedArgs?.(), timeoutMs);
    if (!outcomesEqual(outA, outB)) {
      return {
        ok: false,
        tried,
        discrepancy: {
          label: `${entry}${probe.label}`,
          before: formatOutcome(outA),
          after: formatOutcome(outB),
          tried,
        },
      };
    }
  }
  return { ok: true, tried };
}
