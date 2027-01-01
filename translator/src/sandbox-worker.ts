// Zero-permission isolated worker executed inside a `node --permission`
// child subprocess with `env: {}` and zero filesystem/child_process/net/worker
// capabilities. Contains ZERO privileged imports; receives `vm` and allowlisted
// pure Node built-ins from the parent's bootstrap harness.
import type * as vmTypes from "node:vm";
import type { LeanType } from "./types.js";

export interface BundledModule {
  code: string;
  isJson?: boolean;
  dir: string;
  importMeta: { url: string; dirname: string; filename: string };
}

export interface ModuleBundle {
  entryAbs: string;
  modules: Record<string, BundledModule>;
  resolveMap: Record<string, Record<string, { target: string } | { builtin: string } | { error: string }>>;
  reflectSource?: string;
}

export interface SandboxParamHint {
  kind:
    | "number"
    | "string"
    | "boolean"
    | "literal-union"
    | "array"
    | "fn"
    | "record"
    | "map"
    | "set"
    | "weakset"
    | "weakmap"
    | "unknown";
  nullable?: boolean;
  literals?: Array<string | number | boolean>;
  elemHint?: SandboxParamHint;
  tupleHints?: SandboxParamHint[];
  valueHint?: SandboxParamHint;
  extraKeyAllowed?: boolean;
  fields?: Array<{ name: string; hint: SandboxParamHint }>;
  returnsBool?: boolean;
  returnsArray?: boolean;
}

export interface SandboxClassInvokeSpec {
  kind: "instance" | "static" | "getter";
  beforeClassName: string;
  afterClassName: string;
  beforeMemberName: string;
  afterMemberName: string;
}

export interface SandboxFnSignatureHints {
  params: SandboxParamHint[];
  isCurried: boolean;
  hasSyntheticSelf?: boolean;
}

export interface CounterexampleSandboxJob {
  mode: "counterexample";
  beforeBundle: ModuleBundle;
  afterBundle: ModuleBundle;
  entry: string;
  afterEntry: string;
  params: Array<{ tsName: string; leanName: string; type: LeanType }>;
  allowUndefined: boolean;
  maxCombos: number;
  intBounds?: Array<{ lo: number; hi: number } | undefined>;
  extraStrings?: string[];
  numberProbes?: { unsafeInts?: boolean; nonFinite?: boolean; floats?: boolean };
}

export interface FuzzSandboxJob {
  mode: "fuzz";
  beforeBundle: ModuleBundle;
  afterBundle: ModuleBundle;
  entry: string;
  afterEntry: string;
  sigHints: SandboxFnSignatureHints;
  timeoutMs: number;
  ambientGlobals?: Record<string, boolean | string | number>;
  classInvoke?: SandboxClassInvokeSpec;
}

export type SandboxJob = CounterexampleSandboxJob | FuzzSandboxJob;

export interface SandboxHostBridge {
  vm: typeof vmTypes;
  safeBuiltins: Record<string, unknown>;
  safeBuiltinNames: string[];
  nodeVersion: string;
  platform: string;
  arch: string;
}

interface ThrownOutcome {
  __reproofThrown: true;
  error: unknown;
}

type AnyFn = (...args: unknown[]) => unknown;

function normalizeBuiltin(spec: string): string {
  return spec.startsWith("node:") ? spec.slice("node:".length) : spec;
}

function makeSafeProcess(host: SandboxHostBridge): Record<string, unknown> {
  return Object.freeze({
    env: Object.freeze(Object.create(null) as Record<string, string | undefined>),
    platform: host.platform,
    arch: host.arch,
    versions: Object.freeze({ node: host.nodeVersion }),
    cwd: () => "/",
    nextTick: (fn: (...args: unknown[]) => void, ...args: unknown[]) => {
      queueMicrotask(() => fn(...args));
    },
  });
}

function makeSandboxContext(
  host: SandboxHostBridge,
  reflectSource?: string,
  ambientGlobals?: Record<string, boolean | string | number>,
): { ctx: vmTypes.Context; cleanup: () => void } {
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
    t.unref?.();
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

  const ctx = host.vm.createContext({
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
    process: makeSafeProcess(host),
  });

  if (ambientGlobals && typeof ambientGlobals === "object") {
    for (const [name, val] of Object.entries(ambientGlobals)) {
      if (name === "__proto__" || name === "constructor" || name === "prototype") continue;
      if (name in ctx) continue;
      if (typeof val === "boolean" || typeof val === "string" || typeof val === "number") {
        (ctx as Record<string, unknown>)[name] = val;
      }
    }
  }

  if (reflectSource) {
    try {
      new host.vm.Script(reflectSource, { filename: "reflect-metadata.js" }).runInContext(ctx, { timeout: 2000 });
    } catch {
      // Non-fatal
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

function loadBundleInVm(
  host: SandboxHostBridge,
  bundle: ModuleBundle,
  ctx: vmTypes.Context,
): Record<string, unknown> {
  const cache = new Map<string, unknown>();
  const safeSet = new Set(host.safeBuiltinNames);

  const defaultIsPromise = (x: unknown): boolean =>
    x != null &&
    typeof (x as { then?: unknown }).then === "function" &&
    typeof (x as { catch?: unknown }).catch === "function" &&
    typeof (x as { finally?: unknown }).finally === "function";

  const makeLocalRequire = (fromAbs: string): ((spec: string) => unknown) => {
    const req = (spec: string): unknown => {
      const norm = normalizeBuiltin(spec);
      if (norm === "module") {
        return Object.freeze({
          createRequire: () => req,
          isBuiltin: (s: string) => safeSet.has(normalizeBuiltin(s)),
        });
      }
      if (safeSet.has(norm) && Object.prototype.hasOwnProperty.call(host.safeBuiltins, norm)) {
        return host.safeBuiltins[norm];
      }
      const perFile = bundle.resolveMap[fromAbs];
      const entry = perFile && Object.prototype.hasOwnProperty.call(perFile, spec) ? perFile[spec] : undefined;
      if (entry) {
        if ("error" in entry) throw new Error(entry.error);
        if ("builtin" in entry) {
          const bNorm = normalizeBuiltin(entry.builtin);
          if (safeSet.has(bNorm) && Object.prototype.hasOwnProperty.call(host.safeBuiltins, bNorm)) {
            return host.safeBuiltins[bNorm];
          }
          throw new Error(`module '${spec}' is blocked inside sandbox`);
        }
        return loadAbs(entry.target);
      }
      throw new Error(`module '${spec}' is blocked or unavailable inside sandbox`);
    };
    return req;
  };

  const loadAbs = (abs: string): Record<string, unknown> => {
    if (cache.has(abs)) return cache.get(abs) as Record<string, unknown>;
    const info = bundle.modules[abs];
    if (!info) throw new Error(`bundled module not found: '${abs}'`);
    if (info.isJson) {
      const parsed = JSON.parse(info.code) as Record<string, unknown>;
      cache.set(abs, parsed);
      return parsed;
    }
    const mod: { exports: unknown } = { exports: {} };
    cache.set(abs, mod.exports);
    const wrapper = new host.vm.Script(
      `(function(exports, require, module, __filename, __dirname, __reproof_import_meta, isPromise) {\n${info.code}\n})`,
      { filename: abs },
    );
    const fn = wrapper.runInContext(ctx, { timeout: 2000 }) as (
      e: unknown,
      r: unknown,
      m: unknown,
      filename: string,
      dirPath: string,
      importMeta: { url: string; dirname: string; filename: string },
      isPromise: (x: unknown) => boolean,
    ) => void;
    try {
      fn(mod.exports, makeLocalRequire(abs), mod, abs, info.dir, info.importMeta, defaultIsPromise);
    } catch (e) {
      cache.delete(abs);
      throw e;
    }
    cache.set(abs, mod.exports);
    return mod.exports as Record<string, unknown>;
  };

  return loadAbs(bundle.entryAbs);
}

// ---------------------------------------------------------------------------
// Counterexample runner
// ---------------------------------------------------------------------------

function isThrownOutcome(v: unknown): v is ThrownOutcome {
  return v !== null && typeof v === "object" && (v as { __reproofThrown?: unknown }).__reproofThrown === true;
}

function isErrorObject(v: unknown): v is { name: string; message: string } {
  if (v instanceof Error) return true;
  if (v === null || typeof v !== "object") return false;
  if (Object.prototype.toString.call(v) === "[object Error]") return true;
  const rec = v as { name?: unknown; message?: unknown; stack?: unknown };
  return (
    typeof rec.name === "string" &&
    typeof rec.message === "string" &&
    typeof rec.stack === "string"
  );
}

function tagFn<F extends (...args: unknown[]) => unknown>(label: string, fn: F): F {
  (fn as F & { __reproofLabel?: string }).__reproofLabel = label;
  return fn;
}

function isExceptType(t: LeanType): t is { kind: "except"; elem: LeanType } {
  return typeof t !== "string" && t.kind === "except";
}

function isOptionType(t: LeanType): t is { kind: "option"; elem: LeanType } {
  return typeof t !== "string" && t.kind === "option";
}

function sameLeanType(a: LeanType, b: LeanType): boolean {
  if (a === b) return true;
  if (typeof a === "string" || typeof b === "string") return false;
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "list":
      return sameLeanType(a.elem, (b as typeof a).elem);
    case "option":
      return sameLeanType(a.elem, (b as typeof a).elem);
    case "nullish":
      return sameLeanType(a.elem, (b as typeof a).elem);
    case "async":
      return sameLeanType(a.elem, (b as typeof a).elem);
    case "except":
      return sameLeanType(a.elem, (b as typeof a).elem);
    case "prod":
      return (
        (a.arity ?? 2) === ((b as typeof a).arity ?? 2) &&
        sameLeanType(a.fst, (b as typeof a).fst) &&
        sameLeanType(a.snd, (b as typeof a).snd)
      );
    case "fun":
      return sameLeanType(a.dom, (b as typeof a).dom) && sameLeanType(a.cod, (b as typeof a).cod);
    case "opaque":
      return a.name === (b as typeof a).name;
    case "record": {
      const rb = b as typeof a;
      if (a.fields.length !== rb.fields.length) return false;
      return a.fields.every((f, i) => f.name === rb.fields[i]!.name && sameLeanType(f.type, rb.fields[i]!.type));
    }
    case "taggedUnion": {
      const tb = b as typeof a;
      if (a.tagField !== tb.tagField || a.tagType !== tb.tagType || a.branches.length !== tb.branches.length) return false;
      return a.branches.every(
        (br, i) => br.tagKey === tb.branches[i]!.tagKey && sameLeanType(br.payload, tb.branches[i]!.payload),
      );
    }
    case "typeofUnion": {
      const tb = b as typeof a;
      if (a.branches.length !== tb.branches.length) return false;
      return a.branches.every(
        (br, i) => br.tag === tb.branches[i]!.tag && sameLeanType(br.type, tb.branches[i]!.type),
      );
    }
    default:
      return false;
  }
}

function formatCxValue(v: unknown): string {
  if (isThrownOutcome(v)) {
    const err = v.error;
    if (isErrorObject(err)) return `throws ${err.name}: ${err.message}`;
    return `throws ${formatCxValue(err)}`;
  }
  if (typeof v === "function") {
    const lbl = (v as { __reproofLabel?: string }).__reproofLabel;
    return lbl ?? "[Function]";
  }
  if (isErrorObject(v)) return `${v.name}(${JSON.stringify(v.message)})`;
  if (typeof v === "string" || Array.isArray(v)) return JSON.stringify(v);
  if (v !== null && typeof v === "object") {
    const entries = Object.entries(v as Record<string, unknown>).map(([k, val]) => `${k}: ${formatCxValue(val)}`);
    return `{ ${entries.join(", ")} }`;
  }
  return String(v);
}

const INT_DOMAIN = [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8, 9, -9, 10, -10];
const STRING_DOMAIN = ["", "0", "5", "05", "a", "ab", "aa", "hello", ":", "-1"];

function domainFor(
  t: LeanType,
  allowUndefined = false,
  extraStrings: string[] = [],
  extraInts: number[] = [],
): unknown[] {
  if (t === "Int") return extraInts.length ? [...extraInts, ...INT_DOMAIN] : INT_DOMAIN;
  if (t === "Bool") return [false, true];
  if (t === "String") {
    if (extraStrings.length === 0) return STRING_DOMAIN;
    const out = [...STRING_DOMAIN];
    for (const s of extraStrings) if (!out.includes(s)) out.push(s);
    return out;
  }
  if (t === "Unit") return [undefined];
  if (t === "TsStatelessRegex") return [];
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
    const isThrowingCod = isExceptType(t.cod);
    const innerCod = isExceptType(t.cod) ? t.cod.elem : t.cod;
    const codSamples = domainFor(innerCod, allowUndefined || isThrowingCod);
    const fns: unknown[] = [];
    if (sameLeanType(t.dom, innerCod)) fns.push(tagFn("(x) => x", (x: unknown) => x));
    if (isThrowingCod && isOptionType(innerCod)) {
      if (allowUndefined) fns.push(tagFn("() => undefined", () => undefined));
      fns.push(tagFn("() => null", () => null));
      for (const c of domainFor(innerCod.elem, allowUndefined).slice(0, 2)) {
        const lbl = `() => ${formatCxValue(c)}`;
        fns.push(tagFn(lbl, () => (c !== null && typeof c === "object" ? JSON.parse(JSON.stringify(c)) : c)));
      }
    } else {
      for (const c of codSamples.slice(0, isThrowingCod ? 3 : 2)) {
        const lbl = `() => ${formatCxValue(c)}`;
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
  if (t.kind === "except") return domainFor(t.elem, allowUndefined);
  if (t.kind === "prod") {
    const arity = t.arity ?? 2;
    const comps: LeanType[] = [];
    let cur: LeanType = t;
    for (let i = 0; i < arity - 1; i++) {
      if (typeof cur === "string" || cur.kind !== "prod") break;
      comps.push(cur.fst);
      cur = cur.snd;
    }
    comps.push(cur);
    if (comps.length === 2) {
      const a = domainFor(comps[0]!, allowUndefined);
      const b = domainFor(comps[1]!, allowUndefined);
      const out: unknown[] = [];
      for (const x of a) for (const y of b) out.push([x, y]);
      return out.slice(0, 512);
    }
    const compDoms = comps.map((c) => domainFor(c, allowUndefined).slice(0, 3));
    const out: unknown[][] = [];
    const build = (idx: number, acc: unknown[]): void => {
      if (out.length >= 128) return;
      if (idx === comps.length) {
        out.push(acc.slice());
        return;
      }
      for (const v of compDoms[idx]!) {
        acc.push(v);
        build(idx + 1, acc);
        acc.pop();
      }
    };
    build(0, []);
    return out;
  }
  if (t.kind === "list") {
    const eAll = domainFor(t.elem, allowUndefined);
    const e = eAll.slice(0, 3);
    const out: unknown[][] = [[], [e[0]], [e[0], e[1]], [e[1], e[0]], [e[0], e[1], e[2]]];
    if (eAll.length > 3) {
      const top4 = eAll.slice(0, 4);
      out.push(top4, [...top4].reverse());
    }
    return out.filter((a) => a.every((x) => x !== undefined));
  }
  if (t.kind === "option") {
    const base = allowUndefined ? [undefined, null] : [null];
    const elemDom = domainFor(t.elem, allowUndefined, extraStrings, extraInts);
    return [...base, ...elemDom.slice(0, Math.max(5, extraInts.length + 3))];
  }
  if (t.kind === "nullish") {
    const elemDom = domainFor(t.elem, allowUndefined, extraStrings, extraInts);
    return [undefined, null, ...elemDom.slice(0, Math.max(5, extraInts.length + 3))];
  }
  if (t.kind === "async") return domainFor(t.elem, allowUndefined).slice(0, 5);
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
    const perBranch: Record<string, unknown>[][] = [];
    for (const b of t.branches) {
      const tagVal = t.tagType === "Bool" ? b.tagKey === "true" : b.tagKey;
      if (b.payload.fields.length === 0) {
        perBranch.push([{ [t.tagField]: tagVal }]);
      } else {
        const samples = (domainFor(b.payload, allowUndefined).slice(0, 4) as Record<string, unknown>[]).map((rec) => ({
          [t.tagField]: tagVal,
          ...rec,
        }));
        perBranch.push(samples);
      }
    }
    // Round-robin across branches so short list slices exercise distinct tags as well as tied tags.
    const out: Record<string, unknown>[] = [];
    const maxLen = perBranch.reduce((m, arr) => Math.max(m, arr.length), 0);
    for (let i = 0; i < maxLen; i++) {
      for (const arr of perBranch) {
        if (i < arr.length) out.push(arr[i]!);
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

function errorCtorName(v: { name: string; message: string }): string {
  const ctor = (v as { constructor?: { name?: unknown } }).constructor;
  return typeof ctor?.name === "string" && ctor.name.length > 0 ? ctor.name : v.name;
}

function valuesEqual(a: unknown, b: unknown): boolean {
  if (isThrownOutcome(a) || isThrownOutcome(b)) {
    if (!isThrownOutcome(a) || !isThrownOutcome(b)) return false;
    if (isErrorObject(a.error) || isErrorObject(b.error)) {
      if (!isErrorObject(a.error) || !isErrorObject(b.error)) return false;
      return (
        errorCtorName(a.error) === errorCtorName(b.error) &&
        a.error.name === b.error.name &&
        a.error.message === b.error.message
      );
    }
    return valuesEqual(a.error, b.error);
  }
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number" && Number.isNaN(a) && Number.isNaN(b)) return true;
  if (isErrorObject(a) || isErrorObject(b)) {
    if (!isErrorObject(a) || !isErrorObject(b)) return false;
    return errorCtorName(a) === errorCtorName(b) && a.name === b.name && a.message === b.message;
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

function serializeCxValue(v: unknown, depth = 0): unknown {
  if (depth > 8) return null;
  if (v === undefined) return { __reproofVal: "undefined" };
  if (typeof v === "number") {
    if (Number.isNaN(v)) return { __reproofVal: "NaN" };
    if (v === Infinity) return { __reproofVal: "Infinity" };
    if (v === -Infinity) return { __reproofVal: "-Infinity" };
    if (Object.is(v, -0)) return { __reproofVal: "-0" };
    return v;
  }
  if (typeof v === "bigint") return { __reproofVal: "BigInt", value: v.toString() };
  if (typeof v === "function") {
    const lbl = (v as { __reproofLabel?: string }).__reproofLabel ?? "[Function]";
    return { __reproofVal: "Function", label: lbl };
  }
  if (isThrownOutcome(v)) {
    return { __reproofVal: "Thrown", error: serializeCxValue(v.error, depth + 1) };
  }
  if (isErrorObject(v)) {
    const ctor = errorCtorName(v);
    const label = ctor !== v.name ? `${ctor} (${v.name})` : v.name;
    return { __reproofVal: "Error", name: label, message: v.message };
  }
  if (Array.isArray(v)) {
    return v.map((item) => serializeCxValue(item, depth + 1));
  }
  if (v !== null && typeof v === "object") {
    const out: Record<string, unknown> = {};
    for (const [k, val] of Object.entries(v as Record<string, unknown>)) {
      out[k] = serializeCxValue(val, depth + 1);
    }
    return out;
  }
  return v;
}

function boundedIntDomain(lo: number, hi: number): number[] {
  if (hi - lo <= 128) return Array.from({ length: hi - lo + 1 }, (_, i) => lo + i);
  const vals = INT_DOMAIN.filter((v) => v >= lo && v <= hi);
  for (const v of [lo, hi]) if (!vals.includes(v)) vals.push(v);
  return vals;
}

function runCounterexampleJob(host: SandboxHostBridge, job: CounterexampleSandboxJob): unknown {
  const sbA = makeSandboxContext(host, job.beforeBundle.reflectSource);
  const sbB = makeSandboxContext(host, job.afterBundle.reflectSource);
  try {
    const oldFns = loadBundleInVm(host, job.beforeBundle, sbA.ctx);
    const newFns = loadBundleInVm(host, job.afterBundle, sbB.ctx);
    const oldFn = oldFns[job.entry];
    const newFn = newFns[job.afterEntry];
    if (typeof oldFn !== "function" || typeof newFn !== "function") {
      return { ok: true, counterexample: null };
    }

    const evalInCtx = (ctx: vmTypes.Context, fn: AnyFn, args: unknown[]): unknown => {
      ctx.__reproof_cx_fn = fn;
      ctx.__reproof_cx_args = args;
      try {
        return new host.vm.Script(`__reproof_cx_fn.apply(undefined, __reproof_cx_args)`).runInContext(ctx, {
          timeout: 250,
        });
      } catch (error) {
        return { __reproofThrown: true, error } satisfies ThrownOutcome;
      }
    };

    const extraInts: number[] = [];
    if (job.numberProbes?.unsafeInts) extraInts.push(9007199254740992, -9007199254740992, 9007199254740991);
    if (job.numberProbes?.nonFinite) extraInts.push(Infinity, -Infinity, NaN);
    if (job.numberProbes?.floats) extraInts.push(1.5, -0.5, NaN, Infinity);
    const domains = job.params.map((p, i) => {
      const b = job.intBounds?.[i];
      return b && p.type === "Int"
        ? boundedIntDomain(b.lo, b.hi)
        : domainFor(p.type, job.allowUndefined, job.extraStrings ?? [], extraInts);
    });
    let tried = 0;
    const args: unknown[] = new Array(job.params.length);

    const visit = (i: number): { args: unknown[]; oldValue: unknown; newValue: unknown; tried: number } | null => {
      if (tried >= job.maxCombos) return null;
      if (i === domains.length) {
        tried += 1;
        const a = evalInCtx(sbA.ctx, oldFn as AnyFn, args);
        const b = evalInCtx(sbB.ctx, newFn as AnyFn, args);
        return valuesEqual(a, b) ? null : { args: [...args], oldValue: a, newValue: b, tried };
      }
      for (const v of domains[i]!) {
        args[i] = v;
        const hit = visit(i + 1);
        if (hit) return hit;
        if (tried >= job.maxCombos) return null;
      }
      return null;
    };

    const hit = visit(0);
    if (!hit) return { ok: true, counterexample: null };
    return {
      ok: true,
      counterexample: {
        args: hit.args.map((a) => serializeCxValue(a)),
        oldValue: serializeCxValue(hit.oldValue),
        newValue: serializeCxValue(hit.newValue),
        tried: hit.tried,
      },
    };
  } catch (e) {
    return { ok: false, error: isErrorObject(e) ? e.message : String(e) };
  } finally {
    sbA.cleanup();
    sbB.cleanup();
  }
}

// ---------------------------------------------------------------------------
// Adversarial JS differential fuzz runner
// ---------------------------------------------------------------------------

interface Outcome {
  kind: "sync" | "promise-ok" | "promise-err" | "throw" | "timeout";
  value?: unknown;
  errorName?: string;
  errorMessage?: string;
  isPrimitiveError?: boolean;
}

interface ProbeCase {
  label: string;
  makeArgs: () => unknown[];
  makeCurriedArgs?: () => unknown[];
}

interface FnProbe {
  name: string;
  mk: () => (...a: unknown[]) => unknown;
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

function makeRejectedPromise(reason: unknown): Promise<never> {
  const p = Promise.reject(reason);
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

function sampleValuesForHint(hint: SandboxParamHint, depth = 0): Array<[string, () => unknown]> {
  const out: Array<[string, () => unknown]> = [];
  if (depth > 4) {
    return [["0", () => 0], ["'a'", () => "a"], ["null", () => null]];
  }
  const pickDefaultFor = (h: SandboxParamHint): [string, () => unknown] => {
    const vals = sampleValuesForHint(h, depth + 1);
    if (h.kind === "fn") return vals.find(([l]) => l === "returns 1") ?? vals[0]!;
    if (h.kind === "string") return vals.find(([l]) => l === "'fallback'") ?? vals[0]!;
    if (h.kind === "literal-union") return vals.find(([l]) => l !== "undefined" && l !== "null") ?? vals[0]!;
    if (h.kind === "number") return vals.find(([l]) => l === "1") ?? vals[0]!;
    if (h.kind === "boolean") return vals.find(([l]) => l === "true") ?? vals[0]!;
    if (h.kind === "array") return vals.find(([l]) => l !== "undefined" && l !== "null" && l !== "[]") ?? vals[0]!;
    if (h.kind === "record") return vals.find(([l]) => l !== "undefined" && l !== "null") ?? vals[0]!;
    return vals[0] ?? ["0", () => 0];
  };
  switch (hint.kind) {
    case "number":
      out.push(["0", () => 0], ["-0", () => -0], ["1", () => 1], ["-1", () => -1], ["2.5", () => 2.5], ["NaN", () => NaN], ["Infinity", () => Infinity]);
      break;
    case "string":
      out.push(["''", () => ""], ["'a'", () => "a"], ["'A'", () => "A"], ["'0'", () => "0"], ["'fallback'", () => "fallback"], ["'ab'", () => "ab"]);
      break;
    case "boolean":
      out.push(["false", () => false], ["true", () => true]);
      break;
    case "literal-union": {
      const lits = hint.literals ?? [];
      const seen = new Set<string>();
      for (const lit of lits.slice(0, 16)) {
        const lbl = JSON.stringify(lit);
        if (seen.has(lbl)) continue;
        seen.add(lbl);
        out.push([lbl, () => lit]);
      }
      // For literal unions containing strings, also probe untyped-caller edge strings after all valid members.
      if (lits.length > 0 && lits.every((v) => typeof v === "string")) {
        for (const extra of ["", "toString", "__proto__"]) {
          const lbl = JSON.stringify(extra);
          if (!seen.has(lbl)) {
            seen.add(lbl);
            out.push([lbl, () => extra]);
          }
        }
      } else if (lits.length > 0 && lits.some((v) => typeof v === "string")) {
        for (const extra of ["", "__other__"]) {
          const lbl = JSON.stringify(extra);
          if (!seen.has(lbl)) {
            seen.add(lbl);
            out.push([lbl, () => extra]);
          }
        }
      }
      if (out.length === 0) out.push(["''", () => ""]);
      break;
    }
    case "array":
      if (hint.tupleHints && hint.tupleHints.length > 0) {
        const tDefs = hint.tupleHints.map((th) => pickDefaultFor(th));
        out.push([
          `[${tDefs.map(([l]) => l).join(", ")}]`,
          () => tDefs.map(([, mk]) => mk()),
        ]);
        for (let ti = 0; ti < Math.min(hint.tupleHints.length, 3); ti++) {
          const altVals = sampleValuesForHint(hint.tupleHints[ti]!, depth + 1).slice(0, 3);
          for (const [al, amk] of altVals) {
            const copy = tDefs.slice();
            copy[ti] = [al, amk];
            const lbl = `[${copy.map(([l]) => l).join(", ")}]`;
            if (!out.some(([el]) => el === lbl)) {
              out.push([lbl, () => copy.map(([, mk]) => mk())]);
            }
          }
        }
      } else if (hint.elemHint && hint.elemHint.kind !== "unknown" && hint.elemHint.kind !== "number") {
        const elemSamples = sampleValuesForHint(hint.elemHint, depth + 1).slice(0, 5);
        out.push(["[]", () => []]);
        if (elemSamples.length >= 1) {
          const [l0, mk0] = elemSamples[0]!;
          out.push([`[${l0}]`, () => [mk0()]]);
        }
        if (elemSamples.length >= 2) {
          const [l0, mk0] = elemSamples[0]!;
          const [l1, mk1] = elemSamples[1]!;
          out.push([`[${l0}, ${l1}]`, () => [mk0(), mk1()]]);
          out.push([`[${l1}, ${l0}]`, () => [mk1(), mk0()]]);
        }
        if (elemSamples.length >= 3) {
          const [l0, mk0] = elemSamples[0]!;
          const [l1, mk1] = elemSamples[1]!;
          const [l2, mk2] = elemSamples[2]!;
          out.push([`[${l0}, ${l1}, ${l2}]`, () => [mk0(), mk1(), mk2()]]);
        }
      } else {
        out.push(["[]", () => []], ["[1, 2, 3]", () => [1, 2, 3]], ["[0, '', null, undefined, false]", () => [0, "", null, undefined, false]], ["sparse [1,,3]", () => makeSparse()]);
      }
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
      if (fields.length === 0 && hint.valueHint) {
        const vSamples = sampleValuesForHint(hint.valueHint, depth + 1).slice(0, 4);
        const [v0l, v0mk] = vSamples.find(([l]) => l !== "undefined" && l !== "null") ?? vSamples[0] ?? ["1", () => 1];
        const [v1l, v1mk] = vSamples[1] ?? [v0l, v0mk];
        out.push(
          ["{}", () => ({})],
          [`{a: ${v0l}}`, () => ({ a: v0mk() })],
          [`{a: ${v0l}, b: ${v1l}}`, () => ({ a: v0mk(), b: v1mk() })],
          [`{fallback: ${v0l}}`, () => ({ fallback: v0mk() })],
          [`null-proto {a: ${v0l}}`, () => Object.assign(Object.create(null) as Record<string, unknown>, { a: v0mk() })],
        );
        break;
      }
      const baseEntries = fields.map((f) => [f.name, pickDefaultFor(f.hint)] as const);
      const makeBase = (): Record<string, unknown> => {
        const obj: Record<string, unknown> = {};
        for (const [name, [, mk]] of baseEntries) obj[name] = mk();
        return obj;
      };
      const baseLabel = `{${baseEntries.map(([name, [lbl]]) => `${name}: ${lbl}`).join(", ")}}`;
      out.push([baseLabel, makeBase]);
      if (hint.extraKeyAllowed) {
        out.push([
          `{${baseEntries.map(([name, [lbl]]) => `${name}: ${lbl}`).concat(["__extra: 'x'"]).join(", ")}}`,
          () => ({ ...makeBase(), __extra: "x" }),
        ]);
      }
      for (const f of fields) {
        const fieldVals = f.hint.kind === "fn"
          ? ADVERSARIAL_FN_PROBES.slice(0, 14).map((fp): [string, () => unknown] => [fp.name, () => fp.mk()])
          : sampleValuesForHint(f.hint, depth + 1).slice(0, 4);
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
        ["true", () => true],
        ["1", () => 1],
        ["-1", () => -1],
        ["'a'", () => "a"],
        ["{}", () => ({})],
        ["{id: 1}", () => ({ id: 1 })],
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

function buildProbes(sig: SandboxFnSignatureHints): ProbeCase[] {
  const hints = sig.params;
  const cases: ProbeCase[] = [];

  if (hints.length === 0) {
    return [{ label: "()", makeArgs: () => [] }];
  }
  if (hints.length === 1 && hints[0]!.kind === "number" && !hints[0]!.nullable) {
    for (const n of [0, -0, 1, -1, 2, 2.5, 0.1, -9.9, NaN, Infinity, -Infinity]) {
      cases.push({ label: `(${Object.is(n, -0) ? "-0" : String(n)})`, makeArgs: () => [n] });
    }
    return cases;
  }
  if (hints.length === 1 && hints[0]!.kind === "string" && !hints[0]!.nullable) {
    for (const s of ["", "a", "A", "a,b", "a,b,c", "0", "toString", "constructor", "__proto__", "hasOwnProperty", "valueOf"]) {
      cases.push({ label: `(${JSON.stringify(s)})`, makeArgs: () => [s] });
    }
    return cases;
  }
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
  if (hints.length === 2 && hints[0]!.kind === "string" && hints[1]!.kind === "number") {
    const pairs: [string, number][] = [
      ["", 0], ["", -1], ["a", 0], ["a", 1], ["a", -1], ["ab", 2], ["ab", 5], ["a", NaN], ["abc", 1.5],
    ];
    for (const [s, n] of pairs) {
      cases.push({ label: `(${JSON.stringify(s)}, ${n})`, makeArgs: () => [s, n] });
    }
    return cases;
  }
  if (
    hints.length === 1 &&
    hints[0]!.kind === "array" &&
    !hints[0]!.nullable &&
    !hints[0]!.tupleHints &&
    (!hints[0]!.elemHint || hints[0]!.elemHint.kind === "number" || hints[0]!.elemHint.kind === "unknown")
  ) {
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
  if (hints.length === 1) {
    for (const [lbl, mk] of sampleValuesForHint(hints[0]!)) {
      cases.push({ label: `(${lbl})`, makeArgs: () => [mk()] });
    }
    return cases;
  }

  const perParam = hints.map((h) => sampleValuesForHint(h));
  const defaults = perParam.map((vals, i) => {
    const h = hints[i]!;
    if (h.kind === "fn") return vals.find(([l]) => l === "sync id") ?? vals[0]!;
    if (h.kind === "string") return vals.find(([l]) => l === "'fallback'") ?? vals[0]!;
    if (h.kind === "literal-union") return vals.find(([l]) => l !== "undefined" && l !== "null") ?? vals[0]!;
    if (h.kind === "number") return vals.find(([l]) => l === "1") ?? vals[0]!;
    if (h.kind === "array") return vals.find(([l]) => l !== "undefined" && l !== "null" && l !== "[]") ?? vals[0]!;
    if (h.kind === "record") return vals.find(([l]) => l.includes("fallback")) ?? vals.find(([l]) => l !== "undefined" && l !== "null" && l !== "{}") ?? vals[0]!;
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
  host: SandboxHostBridge,
  ctx: vmTypes.Context,
  fn: (...args: unknown[]) => unknown,
  args: unknown[],
  curriedArgs: unknown[] | undefined,
  timeoutMs: number,
  thisArg: unknown = undefined,
): Promise<Outcome> {
  ctx.__reproof_fn = fn;
  ctx.__reproof_this = thisArg;
  ctx.__reproof_args = args;
  ctx.__reproof_curried = curriedArgs;
  const script = new host.vm.Script(
    `(function() {
      var r = __reproof_fn.apply(__reproof_this, __reproof_args);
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

async function compareValuesAsync(
  host: SandboxHostBridge,
  ctxA: vmTypes.Context,
  ctxB: vmTypes.Context,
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
    if (fnDepth >= 1 || budget.remainingFnProbes <= 0) return { equal: true };
    const arity = Math.max(a.length, b.length);
    for (const probe of buildReturnedFnProbes(arity)) {
      if (budget.remainingFnProbes <= 0) break;
      budget.remainingFnProbes -= 1;
      budget.extraTried += 1;
      const argsA = probe.makeArgs();
      const argsB = probe.makeArgs();
      const resA = await runOne(host, ctxA, a as (...args: unknown[]) => unknown, argsA, undefined, timeoutMs);
      const resB = await runOne(host, ctxB, b as (...args: unknown[]) => unknown, argsB, undefined, timeoutMs);
      const resCmp = await compareOutcomesAsync(host, ctxA, ctxB, resA, resB, timeoutMs, budget, fnDepth + 1);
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
        const argCmp = await compareValuesAsync(host, ctxA, ctxB, argsA, argsB, timeoutMs, budget, 0, fnDepth + 1);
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
        const cmp = await compareValuesAsync(host, ctxA, ctxB, ra.value, rb.value, timeoutMs, budget, depth + 1, fnDepth);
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
    const cmp = await compareValuesAsync(
      host,
      ctxA,
      ctxB,
      ra.value,
      rb.value,
      timeoutMs,
      budget,
      depth + 1,
      fnDepth,
    );
    if (!cmp.equal) return cmp;
  }
  return { equal: true };
}

async function compareOutcomesAsync(
  host: SandboxHostBridge,
  ctxA: vmTypes.Context,
  ctxB: vmTypes.Context,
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
  return compareValuesAsync(host, ctxA, ctxB, a.value, b.value, timeoutMs, budget, 0, fnDepth);
}

async function runFuzzJob(host: SandboxHostBridge, job: FuzzSandboxJob): Promise<unknown> {
  const sbA = makeSandboxContext(host, job.beforeBundle.reflectSource, job.ambientGlobals);
  const sbB = makeSandboxContext(host, job.afterBundle.reflectSource, job.ambientGlobals);
  try {
    let modA: Record<string, unknown>;
    let modB: Record<string, unknown>;
    try {
      modA = loadBundleInVm(host, job.beforeBundle, sbA.ctx);
      modB = loadBundleInVm(host, job.afterBundle, sbB.ctx);
    } catch (e) {
      return { ok: false, tried: 0, error: `failed to load modules: ${isErrorObject(e) ? e.message : String(e)}` };
    }
    let fnA: unknown;
    let fnB: unknown;
    let clsA: Record<string, unknown> | undefined;
    let clsB: Record<string, unknown> | undefined;
    const ci = job.classInvoke;
    if (ci) {
      const rawClsA = modA[`__reproof_cls_${ci.beforeClassName}`] ?? modA[ci.beforeClassName];
      const rawClsB = modB[`__reproof_cls_${ci.afterClassName}`] ?? modB[ci.afterClassName];
      if (typeof rawClsA !== "function") {
        return { ok: false, tried: 0, error: `before file does not expose class '${ci.beforeClassName}'` };
      }
      if (typeof rawClsB !== "function") {
        return { ok: false, tried: 0, error: `after file does not expose class '${ci.afterClassName}'` };
      }
      clsA = rawClsA as unknown as Record<string, unknown>;
      clsB = rawClsB as unknown as Record<string, unknown>;
      if (ci.kind === "static") {
        fnA = clsA[ci.beforeMemberName];
        fnB = clsB[ci.afterMemberName];
      } else if (ci.kind === "getter") {
        const protoA = (rawClsA as { prototype?: object }).prototype;
        const protoB = (rawClsB as { prototype?: object }).prototype;
        fnA = protoA ? Object.getOwnPropertyDescriptor(protoA, ci.beforeMemberName)?.get : undefined;
        fnB = protoB ? Object.getOwnPropertyDescriptor(protoB, ci.afterMemberName)?.get : undefined;
      } else {
        const protoA = (rawClsA as { prototype?: Record<string, unknown> }).prototype;
        const protoB = (rawClsB as { prototype?: Record<string, unknown> }).prototype;
        fnA = protoA?.[ci.beforeMemberName];
        fnB = protoB?.[ci.afterMemberName];
      }
      if (typeof fnA !== "function") {
        return { ok: false, tried: 0, error: `before class '${ci.beforeClassName}' does not expose ${ci.kind} '${ci.beforeMemberName}'` };
      }
      if (typeof fnB !== "function") {
        return { ok: false, tried: 0, error: `after class '${ci.afterClassName}' does not expose ${ci.kind} '${ci.afterMemberName}'` };
      }
    } else {
      fnA = modA[job.entry];
      fnB = modB[job.afterEntry];
      if (typeof fnA !== "function") return { ok: false, tried: 0, error: `before file does not expose function '${job.entry}'` };
      if (typeof fnB !== "function") return { ok: false, tried: 0, error: `after file does not expose function '${job.afterEntry}'` };
    }

    const makeProtoReceiver = (
      ctx: vmTypes.Context,
      clsObj: Record<string, unknown>,
      fieldsObj: unknown,
    ): unknown => {
      ctx.__reproof_proto_cls = clsObj;
      ctx.__reproof_proto_fields = fieldsObj;
      try {
        return new host.vm.Script(
          `Object.assign(Object.create(__reproof_proto_cls.prototype), __reproof_proto_fields || {})`,
        ).runInContext(ctx, { timeout: 500 });
      } finally {
        delete ctx.__reproof_proto_cls;
        delete ctx.__reproof_proto_fields;
      }
    };

    const probes = buildProbes(job.sigHints);
    let tried = 0;
    const budget: CompareBudget = { remainingFnProbes: MAX_CLOSURE_PROBES_PER_ENTRY, extraTried: 0 };
    const isInstanceLike = ci?.kind === "instance" || ci?.kind === "getter";
    for (const probe of probes) {
      tried += 1;
      const rawArgsA = probe.makeArgs();
      const rawArgsB = probe.makeArgs();
      let thisA: unknown = undefined;
      let thisB: unknown = undefined;
      let callArgsA = rawArgsA;
      let callArgsB = rawArgsB;
      if (ci?.kind === "static") {
        thisA = clsA;
        thisB = clsB;
      } else if (isInstanceLike && clsA && clsB) {
        thisA = makeProtoReceiver(sbA.ctx, clsA, rawArgsA[0]);
        thisB = makeProtoReceiver(sbB.ctx, clsB, rawArgsB[0]);
        callArgsA = rawArgsA.slice(1);
        callArgsB = rawArgsB.slice(1);
      }
      const outA = await runOne(host, sbA.ctx, fnA as (...a: unknown[]) => unknown, callArgsA, probe.makeCurriedArgs?.(), job.timeoutMs, thisA);
      const outB = await runOne(host, sbB.ctx, fnB as (...a: unknown[]) => unknown, callArgsB, probe.makeCurriedArgs?.(), job.timeoutMs, thisB);
      const cmp = await compareOutcomesAsync(host, sbA.ctx, sbB.ctx, outA, outB, job.timeoutMs, budget);
      if (!cmp.equal) {
        const label = cmp.detailLabel ? `${job.entry}${probe.label} -> ${cmp.detailLabel}` : `${job.entry}${probe.label}`;
        return {
          ok: false,
          tried: tried + budget.extraTried,
          discrepancy: {
            label,
            before: cmp.before ?? formatOutcome(outA),
            after: cmp.after ?? formatOutcome(outB),
            tried: tried + budget.extraTried,
          },
        };
      }
      // For synthesized `this` receivers (and static class state), verify post-call own state matches
      // for all non-timeout outcomes (including matching throws/rejections after partial mutation).
      if (isInstanceLike && outA.kind !== "timeout") {
        const recvCmp = await compareValuesAsync(host, sbA.ctx, sbB.ctx, thisA, thisB, job.timeoutMs, budget);
        if (!recvCmp.equal) {
          const detail = recvCmp.detailLabel ? `this${recvCmp.detailLabel}` : "this";
          return {
            ok: false,
            tried: tried + budget.extraTried,
            discrepancy: {
              label: `${job.entry}${probe.label} [${detail}]`,
              before: recvCmp.before ?? formatVal(thisA),
              after: recvCmp.after ?? formatVal(thisB),
              tried: tried + budget.extraTried,
            },
          };
        }
      } else if (ci?.kind === "static" && clsA && clsB && outA.kind !== "timeout") {
        const staticStateOf = (c: Record<string, unknown>): Record<string, unknown> => {
          const st: Record<string, unknown> = {};
          for (const k of Object.keys(c)) {
            if (typeof c[k] !== "function") st[k] = c[k];
          }
          return st;
        };
        const stA = staticStateOf(clsA);
        const stB = staticStateOf(clsB);
        if (Object.keys(stA).length > 0 || Object.keys(stB).length > 0) {
          const stCmp = await compareValuesAsync(host, sbA.ctx, sbB.ctx, stA, stB, job.timeoutMs, budget);
          if (!stCmp.equal) {
            const detail = stCmp.detailLabel ? `static${stCmp.detailLabel}` : "static state";
            return {
              ok: false,
              tried: tried + budget.extraTried,
              discrepancy: {
                label: `${job.entry}${probe.label} [${detail}]`,
                before: stCmp.before ?? formatVal(stA),
                after: stCmp.after ?? formatVal(stB),
                tried: tried + budget.extraTried,
              },
            };
          }
        }
      }
    }
    return { ok: true, tried: tried + budget.extraTried };
  } finally {
    sbA.cleanup();
    sbB.cleanup();
  }
}

export async function runSandboxJob(job: SandboxJob, host: SandboxHostBridge): Promise<unknown> {
  if (job.mode === "counterexample") {
    return runCounterexampleJob(host, job);
  }
  return runFuzzJob(host, job);
}
