// Counterexample search: when no proof is found, a behaviour-changing commit
// should usually be *refutable* by a concrete input. We statically bundle both
// TS versions in the parent and execute them inside an isolated zero-permission
// `node --permission` subprocess (`env: {}`, no fs/child_process/net/worker) so
// untrusted PR code can never execute in the host Node.js process.
import ts from "typescript";
import type { VirtualFileReader } from "./resolve-types.js";
import { collectTranspiledBundle, runSandboxSync } from "./sandbox-exec.js";
import type { CounterexampleSandboxJob } from "./sandbox-worker.js";
import type { ParamMeta } from "./translate.js";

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

function deserializeCxValue(v: unknown): unknown {
  if (Array.isArray(v)) return v.map(deserializeCxValue);
  if (v !== null && typeof v === "object") {
    const obj = v as Record<string, unknown>;
    if (typeof obj.__reproofVal === "string") {
      switch (obj.__reproofVal) {
        case "undefined":
          return undefined;
        case "NaN":
          return NaN;
        case "Infinity":
          return Infinity;
        case "-Infinity":
          return -Infinity;
        case "-0":
          return -0;
        case "BigInt":
          return BigInt(String(obj.value ?? "0"));
        case "Function":
          return tagFn(String(obj.label ?? "[Function]"), () => undefined);
        case "Thrown":
          return { __reproofThrown: true, error: deserializeCxValue(obj.error) } satisfies ThrownOutcome;
        case "Error": {
          const err = new Error(String(obj.message ?? ""));
          err.name = String(obj.name ?? "Error");
          return err;
        }
      }
    }
    const out: Record<string, unknown> = {};
    for (const [k, val] of Object.entries(obj)) {
      out[k] = deserializeCxValue(val);
    }
    return out;
  }
  return v;
}

interface CounterexampleSandboxResult {
  ok: boolean;
  counterexample?: {
    args: unknown[];
    oldValue: unknown;
    newValue: unknown;
    tried: number;
  } | null;
  error?: string;
}

function extractRegexSeedStrings(sources: string[]): string[] {
  const tokens: string[] = [];
  const seen = new Set<string>();
  const push = (s: string): void => {
    if (!s || s.length > 32 || seen.has(s) || tokens.length >= 24) return;
    seen.add(s);
    tokens.push(s);
  };
  const baseWords: string[] = [];
  for (const src of sources) {
    const sf = ts.createSourceFile("cx.ts", src, ts.ScriptTarget.Latest, false);
    const walk = (n: ts.Node): void => {
      if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) {
        if (n.text.length > 0 && n.text.length <= 24) {
          push(n.text);
          if (n.text.length === 1 && n.text >= "a" && n.text <= "z") {
            push(n.text.toUpperCase());
          }
        }
      } else if (ts.isPropertyAssignment(n) && ts.isIdentifier(n.name)) {
        const k = n.name.text;
        if (k.length > 0 && k.length <= 24) {
          push(k);
          if (k.length === 1 && k >= "a" && k <= "z") {
            push(k.toUpperCase());
          }
        }
      } else if (ts.isRegularExpressionLiteral(n)) {
        const raw = n.text;
        const lastSlash = raw.lastIndexOf("/");
        if (lastSlash > 1) {
          const pat = raw.slice(1, lastSlash);
          const cleaned = pat
            .replace(/^\^+|\$+$/g, "")
            .replace(/\\([./_-])/g, "$1")
            .replace(/\\d/g, "0")
            .replace(/\\w/g, "a")
            .replace(/\\s/g, " ");
          if (!/[\\[\](){}*+?|^$]/.test(cleaned)) {
            if (cleaned.length > 0 && cleaned.length <= 24) {
              push(cleaned);
              if (baseWords.length < 8 && !baseWords.includes(cleaned)) baseWords.push(cleaned);
            }
          } else {
            for (const m of cleaned.matchAll(/[A-Za-z0-9._-]{2,16}/g)) {
              push(m[0]!);
              if (baseWords.length < 8 && !baseWords.includes(m[0]!)) baseWords.push(m[0]!);
            }
          }
        }
      }
      ts.forEachChild(n, walk);
    };
    walk(sf);
  }
  for (let i = 0; i < baseWords.length && tokens.length < 24; i++) {
    for (let j = i + 1; j < baseWords.length && tokens.length < 24; j++) {
      push(`${baseWords[i]}${baseWords[j]}`);
      push(`${baseWords[i]}_${baseWords[j]}`);
    }
  }
  return tokens;
}

export function findCounterexample(
  beforeText: string,
  afterText: string,
  beforeFile: string,
  afterFile: string,
  _beforeNames: string[],
  _afterNames: string[],
  entry: string,
  params: ParamMeta[],
  maxCombos = 20000,
  intBounds?: ({ lo: number; hi: number } | undefined)[],
  afterEntry = entry,
  beforeReadFile?: VirtualFileReader,
  afterReadFile?: VirtualFileReader,
): Counterexample | null {
  const beforeBundle = collectTranspiledBundle(beforeText, beforeFile, {
    entryName: entry,
    desugarMode: "always",
    readFile: beforeReadFile,
    pruneUnusedImports: true,
  });
  const afterBundle = collectTranspiledBundle(afterText, afterFile, {
    entryName: afterEntry,
    desugarMode: "always",
    readFile: afterReadFile,
    pruneUnusedImports: true,
  });

  const sourceUsesOptionalOrDefault = (src: string): boolean => {
    if (/\bundefined\b/.test(src)) return true;
    const sf = ts.createSourceFile("cx_opt.ts", src, ts.ScriptTarget.Latest, false);
    let found = false;
    const scan = (n: ts.Node): void => {
      if (found) return;
      if (
        (ts.isParameter(n) && (n.initializer !== undefined || n.questionToken !== undefined)) ||
        (ts.isBindingElement(n) && n.initializer !== undefined) ||
        (ts.isPropertySignature(n) && n.questionToken !== undefined)
      ) {
        found = true;
        return;
      }
      ts.forEachChild(n, scan);
    };
    scan(sf);
    return found;
  };
  const allowUndefined = sourceUsesOptionalOrDefault(beforeText) || sourceUsesOptionalOrDefault(afterText);
  const extraStrings = extractRegexSeedStrings([beforeText, afterText]);
  const probeUnsafeInts = /\bisSafeInteger\b/.test(beforeText) || /\bisSafeInteger\b/.test(afterText);
  const probeNonFinite = /\bisFinite\b/.test(beforeText) || /\bisFinite\b/.test(afterText);
  const probeFloats = /\bisInteger\b/.test(beforeText) || /\bisInteger\b/.test(afterText);
  const numberProbes =
    probeUnsafeInts || probeNonFinite || probeFloats
      ? {
          ...(probeUnsafeInts ? { unsafeInts: true } : {}),
          ...(probeNonFinite ? { nonFinite: true } : {}),
          ...(probeFloats ? { floats: true } : {}),
        }
      : undefined;
  const job: CounterexampleSandboxJob = {
    mode: "counterexample",
    beforeBundle,
    afterBundle,
    entry,
    afterEntry,
    params: params.map((p) => ({ tsName: p.tsName, leanName: p.leanName, type: p.type })),
    allowUndefined,
    maxCombos,
    intBounds,
    ...(extraStrings.length ? { extraStrings } : {}),
    ...(numberProbes ? { numberProbes } : {}),
  };

  const res = runSandboxSync<CounterexampleSandboxResult>(job, 10000);
  if (!res.ok || !res.counterexample) return null;
  return {
    args: res.counterexample.args.map(deserializeCxValue),
    oldValue: deserializeCxValue(res.counterexample.oldValue),
    newValue: deserializeCxValue(res.counterexample.newValue),
    tried: res.counterexample.tried,
  };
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
