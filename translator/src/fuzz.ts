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
import {
  collectModuleTypes,
  CrossFileTypeLoader,
  resolveAmbientGlobalDecls,
  resolveConstInitCrossFile,
  resolveEnumCrossFile,
  type ModuleTypeEnv,
} from "./resolve-types.js";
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

function evalConstEnumNumber(
  expr: ts.Expression,
  prevMembers: ReadonlyMap<string, string | number>,
): number | undefined {
  const u = unwrapConstExpr(expr);
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text);
    return Number.isFinite(n) ? n : undefined;
  }
  if (ts.isIdentifier(u)) {
    const v = prevMembers.get(u.text);
    return typeof v === "number" ? v : undefined;
  }
  if (ts.isPrefixUnaryExpression(u)) {
    const inner = evalConstEnumNumber(u.operand, prevMembers);
    if (inner === undefined) return undefined;
    if (u.operator === ts.SyntaxKind.PlusToken) return +inner;
    if (u.operator === ts.SyntaxKind.MinusToken) return -inner;
    if (u.operator === ts.SyntaxKind.TildeToken) return ~inner;
    return undefined;
  }
  if (ts.isBinaryExpression(u)) {
    const l = evalConstEnumNumber(u.left, prevMembers);
    const r = evalConstEnumNumber(u.right, prevMembers);
    if (l === undefined || r === undefined) return undefined;
    switch (u.operatorToken.kind) {
      case ts.SyntaxKind.PlusToken: return l + r;
      case ts.SyntaxKind.MinusToken: return l - r;
      case ts.SyntaxKind.AsteriskToken: return l * r;
      case ts.SyntaxKind.SlashToken: return r !== 0 ? l / r : undefined;
      case ts.SyntaxKind.PercentToken: return r !== 0 ? l % r : undefined;
      case ts.SyntaxKind.LessThanLessThanToken: return l << r;
      case ts.SyntaxKind.GreaterThanGreaterThanToken: return l >> r;
      case ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken: return l >>> r;
      case ts.SyntaxKind.BarToken: return l | r;
      case ts.SyntaxKind.AmpersandToken: return l & r;
      case ts.SyntaxKind.CaretToken: return l ^ r;
      default: return undefined;
    }
  }
  return undefined;
}

function extractEnumMemberLiterals(decl: ts.EnumDeclaration): Map<string, string | number> {
  const out = new Map<string, string | number>();
  let nextNum: number | undefined = 0;
  for (const m of decl.members) {
    const memberName =
      ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) || ts.isNumericLiteral(m.name)
        ? m.name.text
        : undefined;
    if (!m.initializer) {
      if (nextNum !== undefined) {
        if (memberName !== undefined) out.set(memberName, nextNum);
        nextNum += 1;
      }
    } else {
      const init = unwrapConstExpr(m.initializer);
      if (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) {
        if (memberName !== undefined) out.set(memberName, init.text);
        nextNum = undefined;
      } else {
        const n = evalConstEnumNumber(init, out);
        if (n !== undefined && Number.isFinite(n)) {
          if (memberName !== undefined) out.set(memberName, n);
          nextNum = n + 1;
        } else {
          nextNum = undefined;
        }
      }
    }
  }
  return out;
}

function extractEnumLiterals(decl: ts.EnumDeclaration): Array<string | number> {
  return [...extractEnumMemberLiterals(decl).values()];
}

function unwrapConstExpr(e: ts.Expression): ts.Expression {
  let cur = e;
  for (;;) {
    if (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isSatisfiesExpression(cur) || ts.isTypeAssertionExpression(cur)) {
      cur = cur.expression;
      continue;
    }
    break;
  }
  return cur;
}

function extractLiteralFromExpr(e: ts.Expression): string | number | boolean | undefined {
  const u = unwrapConstExpr(e);
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return u.text;
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text);
    return Number.isFinite(n) ? n : undefined;
  }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(u.operand)) {
    const n = -Number(u.operand.text);
    return Number.isFinite(n) ? n : undefined;
  }
  if (u.kind === ts.SyntaxKind.TrueKeyword) return true;
  if (u.kind === ts.SyntaxKind.FalseKeyword) return false;
  return undefined;
}

function resolveTypeDeclCrossFile(
  env: ModuleTypeEnv,
  name: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): { decl: ts.TypeNode | ts.InterfaceDeclaration | ts.EnumDeclaration; env: ModuleTypeEnv } | undefined {
  const key = `${env.sf.fileName}:${name}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  const alias = env.typeAliases.get(name);
  if (alias) return { decl: alias, env };
  const iface = env.interfaces.get(name);
  if (iface) return { decl: iface, env };
  const enm = env.enums.get(name);
  if (enm) return { decl: enm, env };

  const localAlias = env.localExports.get(name);
  if (localAlias && localAlias !== name) {
    const hit = resolveTypeDeclCrossFile(env, localAlias, loader, visited);
    if (hit) return hit;
  }

  const imp = env.importedFrom.get(name);
  if (imp) {
    const next = loader.loadModule(env.dir, imp.spec);
    if (next) return resolveTypeDeclCrossFile(next, imp.exportedName, loader, visited);
  }

  const reexp = env.reexports.get(name);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveTypeDeclCrossFile(next, reexp.exportedName, loader, visited);
  }

  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveTypeDeclCrossFile(next, name, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

function classifyTypeNode(
  t: ts.TypeNode | undefined,
  env: ModuleTypeEnv,
  loader: CrossFileTypeLoader,
  seen = new Set<string>(),
): ParamHint {
  if (!t) return { kind: "unknown", nullable: true };
  if (ts.isParenthesizedTypeNode(t)) return classifyTypeNode(t.type, env, loader, seen);
  if (t.kind === ts.SyntaxKind.NumberKeyword || t.kind === ts.SyntaxKind.BigIntKeyword) return { kind: "number" };
  if (t.kind === ts.SyntaxKind.StringKeyword) return { kind: "string" };
  if (t.kind === ts.SyntaxKind.BooleanKeyword) return { kind: "boolean" };
  if (t.kind === ts.SyntaxKind.AnyKeyword || t.kind === ts.SyntaxKind.UnknownKeyword) {
    return { kind: "unknown", nullable: true };
  }
  if (ts.isLiteralTypeNode(t)) {
    const lit = t.literal;
    if (ts.isStringLiteral(lit) || ts.isNoSubstitutionTemplateLiteral(lit)) {
      return { kind: "literal-union", literals: [lit.text] };
    }
    if (ts.isNumericLiteral(lit)) {
      const n = Number(lit.text);
      if (Number.isFinite(n)) return { kind: "literal-union", literals: [n] };
    }
    if (ts.isPrefixUnaryExpression(lit) && lit.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(lit.operand)) {
      const n = -Number(lit.operand.text);
      if (Number.isFinite(n)) return { kind: "literal-union", literals: [n] };
    }
    if (lit.kind === ts.SyntaxKind.TrueKeyword) return { kind: "literal-union", literals: [true] };
    if (lit.kind === ts.SyntaxKind.FalseKeyword) return { kind: "literal-union", literals: [false] };
    return { kind: "unknown", nullable: true };
  }
  if (ts.isTypeOperatorNode(t)) {
    if (t.operator === ts.SyntaxKind.ReadonlyKeyword) {
      return classifyTypeNode(t.type, env, loader, seen);
    }
    if (t.operator === ts.SyntaxKind.KeyOfKeyword && ts.isTypeQueryNode(t.type) && ts.isIdentifier(t.type.exprName)) {
      const hit = resolveConstInitCrossFile(env, t.type.exprName.text, loader);
      if (hit) {
        const obj = unwrapConstExpr(hit.init);
        if (ts.isObjectLiteralExpression(obj)) {
          const keys: string[] = [];
          for (const p of obj.properties) {
            if ((ts.isPropertyAssignment(p) || ts.isMethodDeclaration(p) || ts.isShorthandPropertyAssignment(p)) && p.name) {
              if (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name) || ts.isNoSubstitutionTemplateLiteral(p.name)) {
                keys.push(p.name.text);
              }
            }
          }
          if (keys.length > 0) return { kind: "literal-union", literals: keys.slice(0, 24) };
        }
      }
    }
  }
  if (
    ts.isIndexedAccessTypeNode(t) &&
    ts.isTypeQueryNode(t.objectType) &&
    ts.isIdentifier(t.objectType.exprName) &&
    t.indexType.kind === ts.SyntaxKind.NumberKeyword
  ) {
    const hit = resolveConstInitCrossFile(env, t.objectType.exprName.text, loader);
    if (hit) {
      const arr = unwrapConstExpr(hit.init);
      if (ts.isArrayLiteralExpression(arr)) {
        const lits: Array<string | number | boolean> = [];
        let allLit = true;
        for (const el of arr.elements) {
          const v = extractLiteralFromExpr(el);
          if (v === undefined) {
            allLit = false;
            break;
          }
          lits.push(v);
        }
        if (allLit && lits.length > 0) return { kind: "literal-union", literals: lits.slice(0, 24) };
      }
    }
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
      const inner = classifyTypeNode(nonNull[0], env, loader, seen);
      return { ...inner, nullable: inner.nullable || nullable };
    }
    if (nonNull.length > 1) {
      const parts = nonNull.map((part) => classifyTypeNode(part, env, loader, seen));
      const mergedLits: Array<string | number | boolean> = [];
      let allLiterals = true;
      let anyNullable = nullable;
      for (const p of parts) {
        if (p.nullable) anyNullable = true;
        if (p.kind === "literal-union" && p.literals && p.literals.length > 0) {
          for (const lit of p.literals) {
            if (!mergedLits.includes(lit) && mergedLits.length < 24) mergedLits.push(lit);
          }
        } else if (p.kind === "boolean") {
          for (const b of [false, true]) {
            if (!mergedLits.includes(b) && mergedLits.length < 24) mergedLits.push(b);
          }
        } else {
          allLiterals = false;
          break;
        }
      }
      if (allLiterals && mergedLits.length > 0) {
        return { kind: "literal-union", literals: mergedLits, ...(anyNullable ? { nullable: true } : {}) };
      }
    }
    return { kind: "unknown", nullable: true };
  }
  const text = t.getText(env.sf);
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
        const hint = classifyTypeNode(m.type, env, loader, seen);
        fields.push({ name: m.name.text, hint: m.questionToken ? { ...hint, nullable: true } : hint });
      } else if (ts.isMethodSignature(m) && ts.isIdentifier(m.name)) {
        fields.push({ name: m.name.text, hint: { kind: "fn" } });
      }
    }
    return { kind: "record", fields };
  }
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName)) {
    const refName = t.typeName.text;
    const seenKey = `${env.sf.fileName}:${refName}`;
    if (!seen.has(seenKey)) {
      const hit = resolveTypeDeclCrossFile(env, refName, loader);
      if (hit) {
        const nextSeen = new Set(seen);
        nextSeen.add(seenKey);
        if (ts.isEnumDeclaration(hit.decl)) {
          const lits = extractEnumLiterals(hit.decl);
          if (lits.length > 0) return { kind: "literal-union", literals: lits.slice(0, 24) };
        } else if (ts.isInterfaceDeclaration(hit.decl)) {
          const fields: Array<{ name: string; hint: ParamHint }> = [];
          for (const m of hit.decl.members) {
            if (ts.isPropertySignature(m) && ts.isIdentifier(m.name)) {
              const hint = classifyTypeNode(m.type, hit.env, loader, nextSeen);
              fields.push({ name: m.name.text, hint: m.questionToken ? { ...hint, nullable: true } : hint });
            } else if (ts.isMethodSignature(m) && ts.isIdentifier(m.name)) {
              fields.push({ name: m.name.text, hint: { kind: "fn" } });
            }
          }
          return { kind: "record", fields };
        } else {
          return classifyTypeNode(hit.decl, hit.env, loader, nextSeen);
        }
      }
    }
  } else if (ts.isTypeReferenceNode(t) && ts.isQualifiedName(t.typeName) && ts.isIdentifier(t.typeName.left)) {
    const leftName = t.typeName.left.text;
    const rightName = t.typeName.right.text;
    const enm = resolveEnumCrossFile(env, leftName, loader);
    if (enm) {
      const byName = extractEnumMemberLiterals(enm.node);
      if (byName.has(rightName)) {
        return { kind: "literal-union", literals: [byName.get(rightName)!] };
      }
    }
    const nsSpec = env.namespaceImports.get(leftName);
    if (nsSpec) {
      const next = loader.loadModule(env.dir, nsSpec);
      if (next) {
        const seenKey = `${next.sf.fileName}:${rightName}`;
        if (!seen.has(seenKey)) {
          const hit = resolveTypeDeclCrossFile(next, rightName, loader);
          if (hit) {
            const nextSeen = new Set(seen);
            nextSeen.add(seenKey);
            if (ts.isEnumDeclaration(hit.decl)) {
              const lits = extractEnumLiterals(hit.decl);
              if (lits.length > 0) return { kind: "literal-union", literals: lits.slice(0, 24) };
            } else if (ts.isInterfaceDeclaration(hit.decl)) {
              const fields: Array<{ name: string; hint: ParamHint }> = [];
              for (const m of hit.decl.members) {
                if (ts.isPropertySignature(m) && ts.isIdentifier(m.name)) {
                  const hint = classifyTypeNode(m.type, hit.env, loader, nextSeen);
                  fields.push({ name: m.name.text, hint: m.questionToken ? { ...hint, nullable: true } : hint });
                } else if (ts.isMethodSignature(m) && ts.isIdentifier(m.name)) {
                  fields.push({ name: m.name.text, hint: { kind: "fn" } });
                }
              }
              return { kind: "record", fields };
            } else {
              return classifyTypeNode(hit.decl, hit.env, loader, nextSeen);
            }
          }
        }
      }
    }
  }
  return { kind: "unknown", nullable: true };
}

/** Inspect the entry function's TS AST (plus cross-file type imports) to pick targeted adversarial probes. */
function inferParamHints(
  sourceText: string,
  fileName: string,
  entry: string,
  resolveDir?: string,
  readFile?: VirtualFileReader,
): FnSignatureHints {
  const effectiveSource = maybeDesugarForEntry(sourceText, fileName, entry, resolveDir, readFile);
  const abs = resolve(fileName);
  const dir = resolveDir ? resolve(resolveDir) : dirname(abs);
  const sf = ts.createSourceFile(abs, effectiveSource, ts.ScriptTarget.Latest, true);
  const env = collectModuleTypes(sf, dir);
  const loader = new CrossFileTypeLoader([dir, dirname(abs)], readFile);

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
      const hint = classifyTypeNode(p.type, env, loader);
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
      pruneUnusedImports: true,
    });
    afterBundle = collectTranspiledBundle(afterText, afterPath, {
      entryName: afterEntry,
      desugarMode: "class-method-only",
      resolveDir,
      readFile: options?.afterReadFile,
      pruneUnusedImports: true,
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
