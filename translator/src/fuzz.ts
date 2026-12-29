// Adversarial JS differential checker (`reproof fuzz`).
//
// Complements the Lean prover by executing the *real* before and after TS
// implementations inside an isolated zero-permission `node --permission`
// child subprocess (`env: {}`, no fs/child_process/net/worker) over adversarial
// JS edge cases (IEEE-754 floats, sparse arrays, Symbol.isConcatSpreadable,
// Promises/thenables, sync/async throws, closures, timeouts).
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import ts from "typescript";
import { desugarClasses } from "./desugar-classes.js";
import { resolveAmbientGlobalDecls } from "./resolve-types.js";
import { collectTranspiledBundle, runSandboxAsync } from "./sandbox-exec.js";
import type { FuzzSandboxJob, SandboxFnSignatureHints, SandboxParamHint } from "./sandbox-worker.js";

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

type ParamHint = SandboxParamHint;
type FnSignatureHints = SandboxFnSignatureHints;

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

  let beforeBundle;
  let afterBundle;
  try {
    beforeBundle = collectTranspiledBundle(beforeText, beforePath, {
      entryName: entry,
      desugarMode: "class-method-only",
      resolveDir,
      readFile: options?.beforeReadFile,
    });
    afterBundle = collectTranspiledBundle(afterText, afterPath, {
      entryName: afterEntry,
      desugarMode: "class-method-only",
      resolveDir,
      readFile: options?.afterReadFile,
    });
  } catch (e) {
    return { ok: false, tried: 0, error: `failed to load modules: ${e instanceof Error ? e.message : String(e)}` };
  }

  const beforeDir = resolveDir ? resolve(resolveDir) : dirname(resolve(beforePath));
  const afterDir = resolveDir ? resolve(resolveDir) : dirname(resolve(afterPath));
  const beforeAmbients = resolveAmbientGlobalDecls(beforeDir, options?.beforeReadFile);
  const afterAmbients = resolveAmbientGlobalDecls(afterDir, options?.afterReadFile);
  const ambientBase: Record<string, boolean | string | number> = Object.create(null);
  const referencedBoolAmbients: string[] = [];
  for (const name of new Set([...beforeAmbients.keys(), ...afterAmbients.keys()])) {
    const decl = beforeAmbients.get(name) ?? afterAmbients.get(name);
    if (!decl) continue;
    ambientBase[name] = decl.type === "boolean" ? false : decl.type === "number" ? 0 : "";
    if (decl.type === "boolean") {
      const escaped = name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
      const re = new RegExp(`\\b${escaped}\\b`);
      if (re.test(beforeText) || re.test(afterText)) {
        referencedBoolAmbients.push(name);
      }
    }
  }
  const hasAmbients = Object.keys(ambientBase).length > 0;
  const ambientPasses: Array<{ suffix: string; ambientGlobals?: Record<string, boolean | string | number> }> =
    referencedBoolAmbients.length > 0
      ? [
          {
            suffix: ` [${referencedBoolAmbients.map((n) => `${n}=false`).join(",")}]`,
            ambientGlobals: { ...ambientBase, ...Object.fromEntries(referencedBoolAmbients.map((n) => [n, false])) },
          },
          {
            suffix: ` [${referencedBoolAmbients.map((n) => `${n}=true`).join(",")}]`,
            ambientGlobals: { ...ambientBase, ...Object.fromEntries(referencedBoolAmbients.map((n) => [n, true])) },
          },
        ]
      : [{ suffix: "", ambientGlobals: hasAmbients ? { ...ambientBase } : undefined }];

  let totalTried = 0;
  const overallTimeoutMs = Math.max(20000, timeoutMs * 250);
  for (const pass of ambientPasses) {
    const job: FuzzSandboxJob = {
      mode: "fuzz",
      beforeBundle,
      afterBundle,
      entry,
      afterEntry,
      sigHints,
      timeoutMs,
      ...(pass.ambientGlobals ? { ambientGlobals: pass.ambientGlobals } : {}),
    };
    let res: FuzzResult;
    try {
      res = await runSandboxAsync<FuzzResult>(job, overallTimeoutMs);
    } catch (e) {
      return { ok: false, tried: totalTried, error: e instanceof Error ? e.message : String(e) };
    }
    totalTried += res.tried;
    if (!res.ok) {
      if (res.discrepancy && pass.suffix) {
        return {
          ok: false,
          tried: totalTried,
          discrepancy: {
            ...res.discrepancy,
            label: `${res.discrepancy.label}${pass.suffix}`,
            tried: totalTried,
          },
        };
      }
      return { ...res, tried: totalTried };
    }
  }
  return { ok: true, tried: totalTried };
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
