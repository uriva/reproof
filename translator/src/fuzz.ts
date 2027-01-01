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
  resolveReturnTypeNode,
  unwrapSubstTypeNode,
  type ModuleTypeEnv,
  type TypeArgSubst,
} from "./resolve-types.js";
import { collectTranspiledBundle, runSandboxAsync } from "./sandbox-exec.js";
import type {
  FuzzSandboxJob,
  SandboxClassInvokeSpec,
  SandboxFnSignatureHints,
  SandboxParamHint,
} from "./sandbox-worker.js";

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
): { source: string; desugared: boolean } {
  if (!entryName || !entryName.includes("__")) return { source: sourceText, desugared: false };
  const abs = resolve(filePath);
  const dirs = resolveDir ? [resolve(resolveDir), dirname(abs)] : [dirname(abs)];
  try {
    const out = desugarClasses(
      sourceText,
      abs,
      entryName,
      (_node, msg) => {
        throw new Error(msg);
      },
      { resolveDirs: dirs, readFile },
    ).source;
    const sf = ts.createSourceFile(abs, out, ts.ScriptTarget.Latest, false);
    const hasFn = sf.statements.some((s) => ts.isFunctionDeclaration(s) && s.name?.text === entryName);
    return { source: out, desugared: hasFn };
  } catch {
    return { source: sourceText, desugared: false };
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
    if (
      ts.isCallExpression(cur) &&
      ts.isPropertyAccessExpression(cur.expression) &&
      ts.isIdentifier(cur.expression.expression) &&
      cur.expression.expression.text === "Object" &&
      cur.expression.name.text === "freeze" &&
      cur.arguments.length === 1
    ) {
      cur = cur.arguments[0]!;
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

function resolveGenericTypeDeclCrossFile(
  env: ModuleTypeEnv,
  name: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): { decl: ts.TypeAliasDeclaration | ts.InterfaceDeclaration; env: ModuleTypeEnv } | undefined {
  const key = `${env.sf.fileName}:gen:${name}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  const alias = env.genericTypeAliases.get(name);
  if (alias) return { decl: alias, env };
  const iface = env.genericInterfaces.get(name);
  if (iface) return { decl: iface, env };

  const localAlias = env.localExports.get(name);
  if (localAlias && localAlias !== name) {
    const hit = resolveGenericTypeDeclCrossFile(env, localAlias, loader, visited);
    if (hit) return hit;
  }
  const imp = env.importedFrom.get(name);
  if (imp) {
    const next = loader.loadModule(env.dir, imp.spec);
    if (next) return resolveGenericTypeDeclCrossFile(next, imp.exportedName, loader, visited);
  }
  const reexp = env.reexports.get(name);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveGenericTypeDeclCrossFile(next, reexp.exportedName, loader, visited);
  }
  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveGenericTypeDeclCrossFile(next, name, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

interface ClassifyTypeContext {
  typeParams?: ReadonlyMap<string, ts.TypeNode | undefined>;
  resolvedTypeArgs?: ReadonlyMap<string, ParamHint>;
}

function classifyInterfaceMembers(
  members: readonly ts.TypeElement[],
  env: ModuleTypeEnv,
  loader: CrossFileTypeLoader,
  seen: Set<string>,
  ctx: ClassifyTypeContext,
): ParamHint {
  const fields: Array<{ name: string; hint: ParamHint }> = [];
  for (const m of members) {
    if (ts.isPropertySignature(m) && (ts.isIdentifier(m.name) || ts.isStringLiteral(m.name))) {
      const hint = classifyTypeNode(m.type, env, loader, seen, ctx);
      fields.push({ name: m.name.text, hint: m.questionToken ? { ...hint, nullable: true } : hint });
    } else if (ts.isMethodSignature(m) && (ts.isIdentifier(m.name) || ts.isStringLiteral(m.name))) {
      fields.push({ name: m.name.text, hint: { kind: "fn" } });
    }
  }
  return { kind: "record", fields };
}

function classifyTypeNode(
  t: ts.TypeNode | undefined,
  env: ModuleTypeEnv,
  loader: CrossFileTypeLoader,
  seen = new Set<string>(),
  ctx: ClassifyTypeContext = {},
): ParamHint {
  if (!t) return { kind: "unknown", nullable: true };
  if (ts.isParenthesizedTypeNode(t)) return classifyTypeNode(t.type, env, loader, seen, ctx);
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
      return classifyTypeNode(t.type, env, loader, seen, ctx);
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
    if (t.operator === ts.SyntaxKind.KeyOfKeyword) {
      const targetHint = classifyTypeNode(t.type, env, loader, seen, ctx);
      if (targetHint.kind === "record" && targetHint.fields && targetHint.fields.length > 0) {
        return { kind: "literal-union", literals: targetHint.fields.map((f) => f.name).slice(0, 24) };
      }
      return { kind: "string" };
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
  if (
    ts.isIndexedAccessTypeNode(t) &&
    ts.isLiteralTypeNode(t.indexType) &&
    (ts.isStringLiteral(t.indexType.literal) || ts.isNoSubstitutionTemplateLiteral(t.indexType.literal))
  ) {
    const keyText = t.indexType.literal.text;
    const objHint = classifyTypeNode(t.objectType, env, loader, seen, ctx);
    if (objHint.kind === "record" && objHint.fields) {
      const f = objHint.fields.find((ff) => ff.name === keyText);
      if (f) return f.hint;
    }
  }
  if (ts.isIntersectionTypeNode(t)) {
    const mergedFields = new Map<string, ParamHint>();
    let anyRecord = false;
    for (const part of t.types) {
      const ph = classifyTypeNode(part, env, loader, seen, ctx);
      if (ph.kind === "record" && ph.fields) {
        anyRecord = true;
        for (const f of ph.fields) mergedFields.set(f.name, f.hint);
      }
    }
    if (anyRecord) {
      return {
        kind: "record",
        fields: [...mergedFields.entries()].map(([name, hint]) => ({ name, hint })),
      };
    }
    return classifyTypeNode(t.types[0], env, loader, seen, ctx);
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
      const inner = classifyTypeNode(nonNull[0], env, loader, seen, ctx);
      return { ...inner, nullable: inner.nullable || nullable };
    }
    if (nonNull.length > 1) {
      const parts = nonNull.map((part) => classifyTypeNode(part, env, loader, seen, ctx));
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
  if (ts.isArrayTypeNode(t)) {
    const elemHint = classifyTypeNode(t.elementType, env, loader, seen, ctx);
    return { kind: "array", elemHint };
  }
  if (ts.isTupleTypeNode(t)) {
    const tupleHints: ParamHint[] = [];
    for (const el of t.elements) {
      if (ts.isRestTypeNode(el)) continue;
      if (ts.isNamedTupleMember(el)) {
        const h = classifyTypeNode(el.type, env, loader, seen, ctx);
        tupleHints.push(el.questionToken ? { ...h, nullable: true } : h);
      } else if (ts.isOptionalTypeNode(el)) {
        const h = classifyTypeNode(el.type, env, loader, seen, ctx);
        tupleHints.push({ ...h, nullable: true });
      } else {
        tupleHints.push(classifyTypeNode(el, env, loader, seen, ctx));
      }
    }
    return tupleHints.length > 0 ? { kind: "array", tupleHints } : { kind: "array" };
  }
  const text = t.getText(env.sf);
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName)) {
    const refName = t.typeName.text;
    const tArgs = t.typeArguments;
    if ((refName === "Array" || refName === "ReadonlyArray") && tArgs && tArgs.length >= 1) {
      return { kind: "array", elemHint: classifyTypeNode(tArgs[0], env, loader, seen, ctx) };
    }
    if (refName === "Record" && tArgs && tArgs.length === 2) {
      const kHint = classifyTypeNode(tArgs[0], env, loader, seen, ctx);
      const vHint = classifyTypeNode(tArgs[1], env, loader, seen, ctx);
      if (kHint.kind === "literal-union" && kHint.literals && kHint.literals.length > 0) {
        return {
          kind: "record",
          fields: kHint.literals.slice(0, 16).map((lit) => ({ name: String(lit), hint: vHint })),
        };
      }
      return { kind: "record", fields: [], valueHint: vHint };
    }
    if (refName === "Partial" && tArgs && tArgs.length === 1) {
      const inner = classifyTypeNode(tArgs[0], env, loader, seen, ctx);
      if (inner.kind === "record" && inner.fields) {
        return { ...inner, fields: inner.fields.map((f) => ({ name: f.name, hint: { ...f.hint, nullable: true } })) };
      }
      return inner;
    }
    if (refName === "Required" && tArgs && tArgs.length === 1) {
      const inner = classifyTypeNode(tArgs[0], env, loader, seen, ctx);
      if (inner.kind === "record" && inner.fields) {
        return { ...inner, fields: inner.fields.map((f) => ({ name: f.name, hint: { ...f.hint, nullable: false } })) };
      }
      return inner;
    }
    if (refName === "Readonly" && tArgs && tArgs.length === 1) {
      return classifyTypeNode(tArgs[0], env, loader, seen, ctx);
    }
    if (refName === "NonNullable" && tArgs && tArgs.length === 1) {
      const inner = classifyTypeNode(tArgs[0], env, loader, seen, ctx);
      return { ...inner, nullable: false };
    }
    if (refName === "ReturnType" && tArgs && tArgs.length === 1) {
      const ret = resolveReturnTypeNode(tArgs[0]!, env, loader);
      if (ret) {
        const unwrapped = unwrapSubstTypeNode(ret.node, ret.env, ret.subst);
        const retKey = `ReturnType:${env.sf.fileName}:${t.pos >= 0 ? t.pos : refName}`;
        if (!seen.has(retKey)) {
          const nextSeen = new Set(seen);
          nextSeen.add(retKey);
          const classifyWithSubst = (
            n: ts.TypeNode,
            nEnv: ModuleTypeEnv,
            nSubst: TypeArgSubst | undefined,
          ): ParamHint => {
            if (!nSubst || nSubst.size === 0) {
              return classifyTypeNode(n, nEnv, loader, nextSeen, ctx);
            }
            const resolvedTypeArgs = new Map<string, ParamHint>(ctx.resolvedTypeArgs ?? []);
            for (const [tpName, entry] of nSubst) {
              resolvedTypeArgs.set(tpName, classifyWithSubst(entry.node, entry.env, entry.subst));
            }
            return classifyTypeNode(n, nEnv, loader, nextSeen, { ...ctx, resolvedTypeArgs });
          };
          return classifyWithSubst(unwrapped.node, unwrapped.env, unwrapped.subst);
        }
      }
    }
    if ((refName === "Pick" || refName === "Omit") && tArgs && tArgs.length === 2) {
      const inner = classifyTypeNode(tArgs[0], env, loader, seen, ctx);
      const kHint = classifyTypeNode(tArgs[1], env, loader, seen, ctx);
      if (inner.kind === "record" && inner.fields && kHint.kind === "literal-union" && kHint.literals) {
        const keySet = new Set(kHint.literals.map((l) => String(l)));
        return {
          ...inner,
          fields: inner.fields.filter((f) => (refName === "Pick" ? keySet.has(f.name) : !keySet.has(f.name))),
        };
      }
      return inner;
    }
    if (refName === "Map" || refName === "ReadonlyMap") return { kind: "map" };
    if (refName === "Set" || refName === "ReadonlySet") return { kind: "set" };
    if (refName === "WeakSet") return { kind: "weakset" };
    if (refName === "WeakMap") return { kind: "weakmap" };

    // Resolve instantiated generic type arguments first, then in-scope generic type parameters `<T extends ...>`.
    if (ctx.resolvedTypeArgs?.has(refName)) {
      return ctx.resolvedTypeArgs.get(refName)!;
    }
    if (ctx.typeParams?.has(refName)) {
      const constraint = ctx.typeParams.get(refName);
      const tpKey = `tp:${refName}`;
      if (constraint && !seen.has(tpKey)) {
        const nextSeen = new Set(seen);
        nextSeen.add(tpKey);
        const ch = classifyTypeNode(constraint, env, loader, nextSeen, ctx);
        return ch.kind === "record" ? { ...ch, extraKeyAllowed: true } : ch;
      }
      return { kind: "unknown", nullable: true };
    }

    // Resolve instantiated generic user type alias / interface (`Box<T>`).
    if (tArgs && tArgs.length > 0) {
      const genHit = resolveGenericTypeDeclCrossFile(env, refName, loader);
      if (genHit && genHit.decl.typeParameters && genHit.decl.typeParameters.length > 0) {
        const seenKey = `${genHit.env.sf.fileName}:gen:${refName}`;
        if (!seen.has(seenKey)) {
          const nextSeen = new Set(seen);
          nextSeen.add(seenKey);
          const argMap = new Map<string, ParamHint>();
          for (let i = 0; i < genHit.decl.typeParameters.length; i++) {
            const tp = genHit.decl.typeParameters[i]!;
            const argNode = tArgs[i];
            if (argNode) {
              argMap.set(tp.name.text, classifyTypeNode(argNode, env, loader, nextSeen, ctx));
            } else if (tp.default) {
              argMap.set(tp.name.text, classifyTypeNode(tp.default, genHit.env, loader, nextSeen, { resolvedTypeArgs: argMap }));
            } else if (tp.constraint) {
              argMap.set(tp.name.text, classifyTypeNode(tp.constraint, genHit.env, loader, nextSeen, { resolvedTypeArgs: argMap }));
            } else {
              argMap.set(tp.name.text, { kind: "unknown", nullable: true });
            }
          }
          const innerCtx: ClassifyTypeContext = { resolvedTypeArgs: argMap };
          if (ts.isInterfaceDeclaration(genHit.decl)) {
            return classifyInterfaceMembers(genHit.decl.members, genHit.env, loader, nextSeen, innerCtx);
          }
          return classifyTypeNode(genHit.decl.type, genHit.env, loader, nextSeen, innerCtx);
        }
      }
    }
  }
  if (text.endsWith("[]")) return { kind: "array" };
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
    return classifyInterfaceMembers(t.members, env, loader, seen, ctx);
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
          return classifyInterfaceMembers(hit.decl.members, hit.env, loader, nextSeen, {});
        } else {
          return classifyTypeNode(hit.decl, hit.env, loader, nextSeen, {});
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
        if (t.typeArguments && t.typeArguments.length > 0) {
          const genHit = resolveGenericTypeDeclCrossFile(next, rightName, loader);
          if (genHit && genHit.decl.typeParameters && genHit.decl.typeParameters.length > 0) {
            const genKey = `${genHit.env.sf.fileName}:gen:${rightName}`;
            if (!seen.has(genKey)) {
              const nextSeen = new Set(seen);
              nextSeen.add(genKey);
              const argMap = new Map<string, ParamHint>();
              for (let i = 0; i < genHit.decl.typeParameters.length; i++) {
                const tp = genHit.decl.typeParameters[i]!;
                const argNode = t.typeArguments[i];
                if (argNode) {
                  argMap.set(tp.name.text, classifyTypeNode(argNode, env, loader, nextSeen, ctx));
                } else if (tp.default) {
                  argMap.set(tp.name.text, classifyTypeNode(tp.default, genHit.env, loader, nextSeen, { resolvedTypeArgs: argMap }));
                } else if (tp.constraint) {
                  argMap.set(tp.name.text, classifyTypeNode(tp.constraint, genHit.env, loader, nextSeen, { resolvedTypeArgs: argMap }));
                } else {
                  argMap.set(tp.name.text, { kind: "unknown", nullable: true });
                }
              }
              const innerCtx: ClassifyTypeContext = { resolvedTypeArgs: argMap };
              if (ts.isInterfaceDeclaration(genHit.decl)) {
                return classifyInterfaceMembers(genHit.decl.members, genHit.env, loader, nextSeen, innerCtx);
              }
              return classifyTypeNode(genHit.decl.type, genHit.env, loader, nextSeen, innerCtx);
            }
          }
        }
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
              return classifyInterfaceMembers(hit.decl.members, hit.env, loader, nextSeen, {});
            } else {
              return classifyTypeNode(hit.decl, hit.env, loader, nextSeen, {});
            }
          }
        }
      }
    }
  }
  return { kind: "unknown", nullable: true };
}

function collectTypeParamMap(
  ...lists: Array<ts.NodeArray<ts.TypeParameterDeclaration> | undefined>
): Map<string, ts.TypeNode | undefined> {
  const out = new Map<string, ts.TypeNode | undefined>();
  for (const list of lists) {
    if (!list) continue;
    for (const tp of list) out.set(tp.name.text, tp.constraint);
  }
  return out;
}

/** Inspect the entry function's TS AST (plus cross-file type imports and generic
 *  type parameter constraints) to pick targeted adversarial probes. */
function inferParamHints(
  sourceText: string,
  fileName: string,
  entry: string,
  resolveDir?: string,
  readFile?: VirtualFileReader,
): { hints: FnSignatureHints; desugared: boolean } {
  const desug = maybeDesugarForEntry(sourceText, fileName, entry, resolveDir, readFile);
  const abs = resolve(fileName);
  const dir = resolveDir ? resolve(resolveDir) : dirname(abs);
  const sf = ts.createSourceFile(abs, desug.source, ts.ScriptTarget.Latest, true);
  const env = collectModuleTypes(sf, dir);
  const loader = new CrossFileTypeLoader([dir, dirname(abs)], readFile);

  let params: readonly ts.ParameterDeclaration[] | undefined;
  let typeParams: Map<string, ts.TypeNode | undefined> = new Map();
  let isCurried = false;
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name?.text === entry) {
      params = stmt.parameters;
      typeParams = collectTypeParamMap(stmt.typeParameters);
      if (stmt.type && ts.isFunctionTypeNode(stmt.type)) isCurried = true;
      break;
    }
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.name.text === entry && d.initializer) {
          if (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)) {
            params = d.initializer.parameters;
            typeParams = collectTypeParamMap(d.initializer.typeParameters);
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
  if (!params) return { hints: { params: [], isCurried: false }, desugared: desug.desugared };
  const hasSyntheticSelf =
    params.length > 0 && ts.isIdentifier(params[0]!.name) && params[0]!.name.text === "__self";
  return {
    hints: {
      params: params.map((p): ParamHint => {
        const hint = classifyTypeNode(p.type, env, loader, new Set(), { typeParams });
        return p.questionToken || p.initializer ? { ...hint, nullable: true } : hint;
      }),
      isCurried,
      hasSyntheticSelf,
    },
    desugared: desug.desugared,
  };
}

// ---------------------------------------------------------------------------
// Sound direct class-method / static-method `this`-receiver synthesis fallback
// ---------------------------------------------------------------------------

function parseClassEntryName(entry: string): { className: string; memberName: string; forceStatic: boolean } | undefined {
  const staticSep = entry.indexOf("__static__");
  if (staticSep > 0) {
    const className = entry.slice(0, staticSep);
    const memberName = entry.slice(staticSep + "__static__".length);
    if (/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(className) && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(memberName)) {
      return { className, memberName, forceStatic: true };
    }
    return undefined;
  }
  const idx = entry.indexOf("__");
  if (idx <= 0) return undefined;
  const className = entry.slice(0, idx);
  const memberName = entry.slice(idx + 2);
  if (memberName.includes("__")) return undefined;
  if (/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(className) && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(memberName)) {
    return { className, memberName, forceStatic: false };
  }
  return undefined;
}

function hasMod(node: ts.Node, kind: ts.SyntaxKind): boolean {
  return ts.canHaveModifiers(node) && Boolean(ts.getModifiers(node)?.some((m) => m.kind === kind));
}

function inferHintFromInitializer(expr: ts.Expression): ParamHint | undefined {
  const u = unwrapConstExpr(expr);
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return { kind: "string" };
  if (ts.isNumericLiteral(u) || (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(u.operand))) {
    return { kind: "number" };
  }
  if (u.kind === ts.SyntaxKind.TrueKeyword || u.kind === ts.SyntaxKind.FalseKeyword) return { kind: "boolean" };
  if (ts.isArrayLiteralExpression(u)) return { kind: "array" };
  if (ts.isNewExpression(u) && ts.isIdentifier(u.expression)) {
    if (u.expression.text === "Map") return { kind: "map" };
    if (u.expression.text === "Set") return { kind: "set" };
    if (u.expression.text === "WeakSet") return { kind: "weakset" };
    if (u.expression.text === "WeakMap") return { kind: "weakmap" };
  }
  if (ts.isObjectLiteralExpression(u)) {
    const fields: Array<{ name: string; hint: ParamHint }> = [];
    for (const p of u.properties) {
      if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) {
        fields.push({ name: p.name.text, hint: inferHintFromInitializer(p.initializer) ?? { kind: "unknown", nullable: true } });
      }
    }
    return { kind: "record", fields };
  }
  return undefined;
}

function isTypeExplicitlyUnknownOrAny(
  t: ts.TypeNode | undefined,
  typeParams: ReadonlyMap<string, ts.TypeNode | undefined>,
): boolean {
  if (!t) return false;
  if (ts.isParenthesizedTypeNode(t)) return isTypeExplicitlyUnknownOrAny(t.type, typeParams);
  if (t.kind === ts.SyntaxKind.UnknownKeyword || t.kind === ts.SyntaxKind.AnyKeyword) return true;
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && typeParams.has(t.typeName.text) && !typeParams.get(t.typeName.text)) {
    return true;
  }
  if (ts.isUnionTypeNode(t)) {
    return t.types.some((part) => isTypeExplicitlyUnknownOrAny(part, typeParams));
  }
  return false;
}

function isTrivialFieldInitExpr(expr: ts.Expression, ctorParamNames: ReadonlySet<string>): { ok: boolean; fromParam?: string } {
  const u = unwrapConstExpr(expr);
  if (ts.isIdentifier(u) && ctorParamNames.has(u.text)) return { ok: true, fromParam: u.text };
  if (
    ts.isStringLiteral(u) ||
    ts.isNoSubstitutionTemplateLiteral(u) ||
    ts.isNumericLiteral(u) ||
    u.kind === ts.SyntaxKind.TrueKeyword ||
    u.kind === ts.SyntaxKind.FalseKeyword ||
    u.kind === ts.SyntaxKind.NullKeyword ||
    (ts.isIdentifier(u) && u.text === "undefined") ||
    (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(u.operand))
  ) {
    return { ok: true };
  }
  if (ts.isArrayLiteralExpression(u) && u.elements.length === 0) return { ok: true };
  if (ts.isObjectLiteralExpression(u) && u.properties.length === 0) return { ok: true };
  if (
    ts.isNewExpression(u) &&
    ts.isIdentifier(u.expression) &&
    (u.expression.text === "Map" || u.expression.text === "Set" || u.expression.text === "WeakMap" || u.expression.text === "WeakSet") &&
    (!u.arguments || u.arguments.length === 0)
  ) {
    return { ok: true };
  }
  return { ok: false };
}

function scanCodeTokens(text: string, isJsx = false): string {
  const scanner = ts.createScanner(
    ts.ScriptTarget.Latest,
    true,
    isJsx ? ts.LanguageVariant.JSX : ts.LanguageVariant.Standard,
    text,
  );
  const toks: string[] = [];
  while (scanner.scan() !== ts.SyntaxKind.EndOfFileToken) {
    toks.push(scanner.getTokenText());
  }
  return toks.join(" ");
}

interface DirectClassAnalysis {
  kind: "instance" | "static" | "getter";
  className: string;
  memberName: string;
  methodParams: ParamHint[];
  isCurried: boolean;
  receiverFields: Array<{ name: string; hint: ParamHint }>;
  ctorTokenSig: string;
  fieldDeclsSig: string;
}

function analyzeDirectClassMember(
  sourceText: string,
  filePath: string,
  entry: string,
  resolveDir?: string,
  readFile?: VirtualFileReader,
): { ok: true; analysis: DirectClassAnalysis } | { ok: false; reason: string } {
  const parsed = parseClassEntryName(entry);
  if (!parsed) return { ok: false, reason: "entry is not a class member" };

  const abs = resolve(filePath);
  const dir = resolveDir ? resolve(resolveDir) : dirname(abs);
  const sf = ts.createSourceFile(abs, sourceText, ts.ScriptTarget.Latest, true);
  const env = collectModuleTypes(sf, dir);
  const loader = new CrossFileTypeLoader([dir, dirname(abs)], readFile);

  let clsDecl: ts.ClassDeclaration | undefined;
  for (const stmt of sf.statements) {
    if (ts.isClassDeclaration(stmt) && stmt.name?.text === parsed.className) {
      clsDecl = stmt;
      break;
    }
  }
  if (!clsDecl) return { ok: false, reason: `class '${parsed.className}' not found` };

  let targetMember: ts.MethodDeclaration | ts.GetAccessorDeclaration | ts.PropertyDeclaration | undefined;
  let targetKind: "instance" | "static" | "getter" | undefined;
  let staticCandidate: ts.MethodDeclaration | ts.GetAccessorDeclaration | ts.PropertyDeclaration | undefined;
  for (const m of clsDecl.members) {
    const isStatic = hasMod(m, ts.SyntaxKind.StaticKeyword);
    if (parsed.forceStatic && !isStatic) continue;
    if (ts.isMethodDeclaration(m) && m.body && ts.isIdentifier(m.name) && m.name.text === parsed.memberName) {
      if (!isStatic) {
        targetMember = m;
        targetKind = "instance";
        break;
      }
      if (!staticCandidate) staticCandidate = m;
    } else if (ts.isGetAccessorDeclaration(m) && m.body && ts.isIdentifier(m.name) && m.name.text === parsed.memberName) {
      if (!isStatic) {
        targetMember = m;
        targetKind = "getter";
        break;
      }
      if (!staticCandidate) staticCandidate = m;
    } else if (
      ts.isPropertyDeclaration(m) &&
      isStatic &&
      ts.isIdentifier(m.name) &&
      m.name.text === parsed.memberName &&
      m.initializer &&
      ts.isArrowFunction(m.initializer)
    ) {
      if (!staticCandidate) staticCandidate = m;
    }
  }
  if (!targetMember && staticCandidate) {
    targetMember = staticCandidate;
    targetKind = "static";
  }
  if (!targetMember || !targetKind) {
    return { ok: false, reason: `member '${parsed.memberName}' not found on class '${parsed.className}'` };
  }
  if (targetKind === "static" && ts.isGetAccessorDeclaration(targetMember)) {
    return { ok: false, reason: "static getters are not supported for direct class invocation" };
  }

  // Reject ES `#private` fields/methods on the class for instance synthesis (Object.create lacks private brands).
  const hasPrivateHash = clsDecl.members.some((m) => m.name && ts.isPrivateIdentifier(m.name));
  if (targetKind !== "static" && hasPrivateHash) {
    return { ok: false, reason: "class declares private '#' members (incompatible with prototype receiver synthesis)" };
  }
  if (targetKind !== "static") {
    if (hasMod(clsDecl, ts.SyntaxKind.AbstractKeyword)) {
      return { ok: false, reason: "abstract class cannot be directly synthesized" };
    }
    if (clsDecl.heritageClauses?.some((hc) => hc.token === ts.SyntaxKind.ExtendsKeyword)) {
      return { ok: false, reason: "class 'extends' inheritance cannot be safely synthesized without desugaring" };
    }
  }

  // Collect all instance methods/getters/fields (or static methods) declared on `clsDecl`.
  const instanceMethods = new Map<string, ts.MethodDeclaration | ts.GetAccessorDeclaration>();
  const staticMethods = new Map<string, ts.MethodDeclaration | ts.PropertyDeclaration>();
  const declaredFields = new Map<
    string,
    { typeNode?: ts.TypeNode; init?: ts.Expression; optional: boolean; isReadonly: boolean; fromCtorParam?: string }
  >();
  const setterNames = new Set<string>();
  let ctorDecl: ts.ConstructorDeclaration | undefined;

  for (const m of clsDecl.members) {
    const isStatic = hasMod(m, ts.SyntaxKind.StaticKeyword);
    if (ts.isConstructorDeclaration(m) && m.body) {
      ctorDecl = m;
      for (const p of m.parameters) {
        const isParamProp =
          hasMod(p, ts.SyntaxKind.PrivateKeyword) ||
          hasMod(p, ts.SyntaxKind.PublicKeyword) ||
          hasMod(p, ts.SyntaxKind.ProtectedKeyword) ||
          hasMod(p, ts.SyntaxKind.ReadonlyKeyword);
        if (isParamProp && ts.isIdentifier(p.name)) {
          declaredFields.set(p.name.text, {
            typeNode: p.type,
            init: p.initializer,
            optional: Boolean(p.questionToken || p.initializer),
            isReadonly: hasMod(p, ts.SyntaxKind.ReadonlyKeyword),
            fromCtorParam: p.name.text,
          });
        }
      }
    } else if (!isStatic && ts.isSetAccessorDeclaration(m) && ts.isIdentifier(m.name)) {
      setterNames.add(m.name.text);
    } else if (!isStatic && ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name)) {
      declaredFields.set(m.name.text, {
        typeNode: m.type,
        init: m.initializer,
        optional: Boolean(m.questionToken),
        isReadonly: hasMod(m, ts.SyntaxKind.ReadonlyKeyword),
      });
    } else if (!isStatic && (ts.isMethodDeclaration(m) || ts.isGetAccessorDeclaration(m)) && m.body && ts.isIdentifier(m.name)) {
      instanceMethods.set(m.name.text, m);
    } else if (isStatic && ts.isMethodDeclaration(m) && m.body && ts.isIdentifier(m.name)) {
      staticMethods.set(m.name.text, m);
    } else if (isStatic && ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name) && m.initializer && ts.isArrowFunction(m.initializer)) {
      staticMethods.set(m.name.text, m);
    }
  }

  // Walk the target method's `this`-call closure to detect:
  //   - escaping/dynamic `this`, `super`, `eval`, `with`, `#private` references
  //   - accessed `this.<field>` names and called `this.<method>()` names
  const accessedFields = new Set<string>();
  const calledThisMethods = new Set<string>();
  const visitedMembers = new Set<string>();
  const worklist: Array<{ name: string; body: ts.Node }> = [];
  const bodyOf = (m: ts.MethodDeclaration | ts.GetAccessorDeclaration | ts.PropertyDeclaration): ts.Node | undefined => {
    if (ts.isPropertyDeclaration(m)) return m.initializer && ts.isArrowFunction(m.initializer) ? m.initializer.body : undefined;
    return m.body;
  };
  const initBody = bodyOf(targetMember);
  if (!initBody) return { ok: false, reason: "target member has no body" };
  worklist.push({ name: parsed.memberName, body: initBody });

  let unsafeReason: string | undefined;
  while (worklist.length > 0 && !unsafeReason) {
    const cur = worklist.pop()!;
    if (visitedMembers.has(cur.name)) continue;
    visitedMembers.add(cur.name);

    const walkBody = (n: ts.Node): void => {
      if (unsafeReason) return;
      if (ts.isWithStatement(n)) {
        unsafeReason = "'with' statement inside class method";
        return;
      }
      if (ts.isIdentifier(n) && n.text === "eval") {
        unsafeReason = "'eval' inside class method";
        return;
      }
      if (ts.isPrivateIdentifier(n)) {
        unsafeReason = "private '#' member access inside class method";
        return;
      }
      if (n.kind === ts.SyntaxKind.SuperKeyword) {
        unsafeReason = "'super' inside class method";
        return;
      }
      // Do not descend into nested function/class declarations with their own dynamic `this`.
      if (
        n !== cur.body &&
        (ts.isFunctionExpression(n) ||
          ts.isFunctionDeclaration(n) ||
          ts.isClassDeclaration(n) ||
          ts.isClassExpression(n) ||
          ts.isMethodDeclaration(n) ||
          ts.isGetAccessorDeclaration(n) ||
          ts.isSetAccessorDeclaration(n))
      ) {
        return;
      }
      if (ts.isPropertyAccessExpression(n) && n.expression.kind === ts.SyntaxKind.ThisKeyword) {
        if (ts.isPrivateIdentifier(n.name)) {
          unsafeReason = "private '#' member access";
          return;
        }
        const prop = n.name.text;
        if (targetKind === "static") {
          if (staticMethods.has(prop)) {
            calledThisMethods.add(prop);
            const sub = bodyOf(staticMethods.get(prop)!);
            if (sub && !visitedMembers.has(prop)) worklist.push({ name: prop, body: sub });
          } else {
            calledThisMethods.add(prop);
          }
        } else {
          if (instanceMethods.has(prop)) {
            calledThisMethods.add(prop);
            const sub = bodyOf(instanceMethods.get(prop)!);
            if (sub && !visitedMembers.has(prop)) worklist.push({ name: prop, body: sub });
          } else {
            accessedFields.add(prop);
          }
        }
        return;
      }
      if (n.kind === ts.SyntaxKind.ThisKeyword) {
        unsafeReason = "escaping or dynamically-indexed 'this'";
        return;
      }
      ts.forEachChild(n, walkBody);
    };
    walkBody(cur.body);
  }
  if (unsafeReason) return { ok: false, reason: unsafeReason };

  // Subclass override guard: fail closed if ANY same-file subclass overrides a `this.<m>()` called in the closure.
  const baseBySub = new Map<string, string>();
  const subDecls = new Map<string, ts.ClassDeclaration>();
  for (const stmt of sf.statements) {
    if (!ts.isClassDeclaration(stmt) || !stmt.name) continue;
    subDecls.set(stmt.name.text, stmt);
    for (const hc of stmt.heritageClauses ?? []) {
      if (hc.token !== ts.SyntaxKind.ExtendsKeyword) continue;
      for (const t of hc.types) {
        if (ts.isIdentifier(t.expression)) baseBySub.set(stmt.name.text, t.expression.text);
      }
    }
  }
  const isSubclassOfTarget = (subName: string): boolean => {
    const seen = new Set<string>([subName]);
    let cur = baseBySub.get(subName);
    while (cur && !seen.has(cur)) {
      if (cur === parsed.className) return true;
      seen.add(cur);
      cur = baseBySub.get(cur);
    }
    return false;
  };
  if (calledThisMethods.size > 0) {
    for (const [subName, subCls] of subDecls) {
      if (!isSubclassOfTarget(subName)) continue;
      for (const m of subCls.members) {
        const isStatic = hasMod(m, ts.SyntaxKind.StaticKeyword);
        if ((targetKind === "static") !== isStatic) continue;
        if (m.name && ts.isIdentifier(m.name) && calledThisMethods.has(m.name.text)) {
          return {
            ok: false,
            reason: `subclass '${subName}' overrides called member '${m.name.text}'`,
          };
        }
      }
    }
  }

  const clsTypeParams = collectTypeParamMap(
    clsDecl.typeParameters,
    ts.isMethodDeclaration(targetMember)
      ? targetMember.typeParameters
      : ts.isPropertyDeclaration(targetMember) && targetMember.initializer && ts.isArrowFunction(targetMember.initializer)
        ? targetMember.initializer.typeParameters
        : undefined,
  );

  // For instance methods & getters: verify every accessed `this.<field>` is declared, has a
  // concrete synthesizable type, and is NOT constrained/transformed by constructor invariants.
  const receiverFields: Array<{ name: string; hint: ParamHint }> = [];
  if (targetKind !== "static") {
    const ctorParamNames = new Set<string>();
    const fieldAssignedFromParam = new Map<string, Set<string>>();
    for (const [fName, info] of declaredFields) {
      if (info.fromCtorParam) fieldAssignedFromParam.set(fName, new Set([info.fromCtorParam]));
    }
    if (ctorDecl) {
      for (const p of ctorDecl.parameters) {
        if (ts.isIdentifier(p.name)) ctorParamNames.add(p.name.text);
      }
    }

    // Inspect constructor assignments & guards affecting accessed fields:
    //   1. Any `this.<m>(...)` call or escaping `this` in the constructor can mutate/constrain any field -> fail closed.
    //   2. Any non-trivial assignment to `this.<f>` (not `this.<f> = param` or literal/empty container) -> fail closed.
    //   3. Any reference to a constructor parameter `p` (or `this.<f>`) anywhere in the constructor body
    //      OUTSIDE a plain top-level `this.<f> = p` assignment -> fail closed (catches `const x = p; if (x <= 0) throw`,
    //      `assertValid(p)`, `if (this.f ...)`, etc., while still allowing unrelated `db.connect()`!).
    if (ctorDecl?.body && accessedFields.size > 0) {
      const nonTrivialFields = new Set<string>();
      const extraReferencedIds = new Set<string>();
      const extraReferencedFields = new Set<string>();
      let ctorTouchesThisOpaque = false;

      const walkCtor = (n: ts.Node, inControlFlow: boolean): void => {
        if (
          ts.isFunctionExpression(n) ||
          ts.isFunctionDeclaration(n) ||
          ts.isClassDeclaration(n) ||
          ts.isClassExpression(n)
        ) {
          // Still check if a closure captures a ctor parameter.
          ts.forEachChild(n, (c) => walkCtor(c, true));
          return;
        }
        if (
          ts.isIfStatement(n) ||
          ts.isSwitchStatement(n) ||
          ts.isConditionalExpression(n) ||
          ts.isForStatement(n) ||
          ts.isForInStatement(n) ||
          ts.isForOfStatement(n) ||
          ts.isWhileStatement(n) ||
          ts.isDoStatement(n) ||
          ts.isTryStatement(n) ||
          ts.isThrowStatement(n)
        ) {
          ts.forEachChild(n, (c) => walkCtor(c, true));
          return;
        }
        if (
          ts.isBinaryExpression(n) &&
          (n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ||
            n.operatorToken.kind === ts.SyntaxKind.BarBarToken ||
            n.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken)
        ) {
          walkCtor(n.left, inControlFlow);
          walkCtor(n.right, true);
          return;
        }
        if (
          ts.isBinaryExpression(n) &&
          n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
          n.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
          ts.isPropertyAccessExpression(n.left) &&
          n.left.expression.kind === ts.SyntaxKind.ThisKeyword &&
          ts.isIdentifier(n.left.name)
        ) {
          const fName = n.left.name.text;
          if (inControlFlow || n.operatorToken.kind !== ts.SyntaxKind.EqualsToken) {
            nonTrivialFields.add(fName);
            walkCtor(n.right, true);
          } else {
            const tr = isTrivialFieldInitExpr(n.right, ctorParamNames);
            if (!tr.ok) {
              nonTrivialFields.add(fName);
              walkCtor(n.right, true);
            } else if (tr.fromParam) {
              const s = fieldAssignedFromParam.get(fName) ?? new Set<string>();
              s.add(tr.fromParam);
              fieldAssignedFromParam.set(fName, s);
            }
          }
          return;
        }
        if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.expression.kind === ts.SyntaxKind.ThisKeyword) {
          ctorTouchesThisOpaque = true;
          for (const a of n.arguments) walkCtor(a, true);
          return;
        }
        if (ts.isPropertyAccessExpression(n) && n.expression.kind === ts.SyntaxKind.ThisKeyword && ts.isIdentifier(n.name)) {
          extraReferencedFields.add(n.name.text);
          return;
        }
        if (n.kind === ts.SyntaxKind.ThisKeyword) {
          ctorTouchesThisOpaque = true;
          return;
        }
        if (ts.isIdentifier(n)) {
          const p = n.parent;
          const isPropName =
            p &&
            ((ts.isPropertyAccessExpression(p) && p.name === n) ||
              (ts.isPropertyAssignment(p) && p.name === n));
          if (!isPropName) extraReferencedIds.add(n.text);
          return;
        }
        ts.forEachChild(n, (c) => walkCtor(c, inControlFlow));
      };
      walkCtor(ctorDecl.body, false);

      if (ctorTouchesThisOpaque) {
        return {
          ok: false,
          reason: "constructor invokes methods on or escapes 'this' (cannot safely bypass constructor invariants)",
        };
      }
      for (const fName of accessedFields) {
        if (nonTrivialFields.has(fName) || extraReferencedFields.has(fName)) {
          return {
            ok: false,
            reason: `constructor enforces invariants on accessed field '${fName}'`,
          };
        }
        const paramsForField = fieldAssignedFromParam.get(fName);
        if (paramsForField) {
          for (const pn of paramsForField) {
            if (extraReferencedIds.has(pn)) {
              return {
                ok: false,
                reason: `constructor enforces invariants on accessed field '${fName}'`,
              };
            }
          }
        }
      }
    }

    for (const fName of [...accessedFields].sort()) {
      if (setterNames.has(fName)) {
        return { ok: false, reason: `accessed field '${fName}' has a setter accessor` };
      }
      const info = declaredFields.get(fName);
      if (!info) {
        return { ok: false, reason: `accessed field '${fName}' is not declared on class '${parsed.className}'` };
      }
      if (info.init && !isTrivialFieldInitExpr(info.init, new Set()).ok) {
        return { ok: false, reason: `field '${fName}' has a non-trivial initializer` };
      }
      let fHint: ParamHint;
      const constLit = info.isReadonly && !info.fromCtorParam && info.init && !fieldAssignedFromParam.has(fName)
        ? extractLiteralFromExpr(info.init)
        : undefined;
      if (constLit !== undefined) {
        fHint = { kind: "literal-union", literals: [constLit] };
      } else if (info.typeNode) {
        fHint = classifyTypeNode(info.typeNode, env, loader, new Set(), { typeParams: clsTypeParams });
        if (fHint.kind === "unknown" && !isTypeExplicitlyUnknownOrAny(info.typeNode, clsTypeParams)) {
          return {
            ok: false,
            reason: `cannot synthesize opaque class field '${fName}'`,
          };
        }
      } else if (info.init) {
        const inferred = inferHintFromInitializer(info.init);
        if (!inferred) {
          return {
            ok: false,
            reason: `cannot synthesize opaque class field '${fName}'`,
          };
        }
        fHint = inferred;
      } else {
        return {
          ok: false,
          reason: `cannot synthesize untyped class field '${fName}'`,
        };
      }
      if (info.optional) fHint = { ...fHint, nullable: true };
      receiverFields.push({ name: fName, hint: fHint });
    }
  }

  const rawParams: readonly ts.ParameterDeclaration[] =
    ts.isMethodDeclaration(targetMember)
      ? targetMember.parameters
      : ts.isPropertyDeclaration(targetMember) && targetMember.initializer && ts.isArrowFunction(targetMember.initializer)
        ? targetMember.initializer.parameters
        : [];
  const isCurried =
    (ts.isMethodDeclaration(targetMember) && Boolean(targetMember.type && ts.isFunctionTypeNode(targetMember.type))) ||
    (ts.isPropertyDeclaration(targetMember) &&
      Boolean(
        targetMember.initializer &&
          ts.isArrowFunction(targetMember.initializer) &&
          (ts.isArrowFunction(targetMember.initializer.body) || ts.isFunctionExpression(targetMember.initializer.body)),
      ));
  const methodParams = rawParams.map((p): ParamHint => {
    const h = classifyTypeNode(p.type, env, loader, new Set(), { typeParams: clsTypeParams });
    return p.questionToken || p.initializer ? { ...h, nullable: true } : h;
  });

  const isJsxFile = /\.[cm]?[jt]sx$/i.test(abs);
  const ctorTokenSig = ctorDecl ? scanCodeTokens(ctorDecl.getText(sf), isJsxFile) : "";

  const fieldDeclSigs: string[] = [];
  for (const m of clsDecl.members) {
    if (ts.isPropertyDeclaration(m) && !hasMod(m, ts.SyntaxKind.StaticKeyword)) {
      const nameTok = scanCodeTokens(m.name.getText(sf), isJsxFile);
      const runtimeMods = (ts.getModifiers(m) ?? [])
        .map((mod) => mod.getText(sf))
        .filter((k) => k === "readonly" || k === "accessor" || k === "override")
        .sort()
        .join(" ");
      const initTok = m.initializer ? scanCodeTokens(m.initializer.getText(sf), isJsxFile) : "";
      fieldDeclSigs.push(`prop:${runtimeMods}|${nameTok}${m.questionToken ? "?" : ""}=${initTok}`);
    }
  }
  if (ctorDecl) {
    for (const p of ctorDecl.parameters) {
      const isParamProp =
        hasMod(p, ts.SyntaxKind.PrivateKeyword) ||
        hasMod(p, ts.SyntaxKind.PublicKeyword) ||
        hasMod(p, ts.SyntaxKind.ProtectedKeyword) ||
        hasMod(p, ts.SyntaxKind.ReadonlyKeyword);
      if (isParamProp && ts.isIdentifier(p.name)) {
        const initTok = p.initializer ? scanCodeTokens(p.initializer.getText(sf), isJsxFile) : "";
        fieldDeclSigs.push(`param:${hasMod(p, ts.SyntaxKind.ReadonlyKeyword) ? "readonly" : ""}|${p.name.text}${p.questionToken ? "?" : ""}=${initTok}`);
      }
    }
  }
  fieldDeclSigs.sort();
  const fieldDeclsSig = fieldDeclSigs.join("\n");

  return {
    ok: true,
    analysis: {
      kind: targetKind,
      className: parsed.className,
      memberName: parsed.memberName,
      methodParams,
      isCurried,
      receiverFields,
      ctorTokenSig,
      fieldDeclsSig,
    },
  };
}

function hintShapeSig(h: ParamHint): string {
  if (h.kind === "record") {
    const fs = (h.fields ?? []).map((f) => `${f.name}:${hintShapeSig(f.hint)}`).sort().join(",");
    const vh = h.valueHint ? `|val:${hintShapeSig(h.valueHint)}` : "";
    return `record{${fs}${vh}}`;
  }
  if (h.kind === "array") {
    if (h.tupleHints) return `tuple[${h.tupleHints.map(hintShapeSig).join(",")}]`;
    if (h.elemHint) return `array<${hintShapeSig(h.elemHint)}>`;
    return "array";
  }
  if (h.kind === "literal-union") {
    return `lit(${(h.literals ?? []).map((v) => JSON.stringify(v)).join("|")})`;
  }
  return h.kind;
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
  const beforeInf = inferParamHints(beforeText, beforePath, entry, resolveDir, options?.beforeReadFile);
  const afterInf = inferParamHints(afterText, afterPath, afterEntry, resolveDir, options?.afterReadFile);
  let sigHints = beforeInf.hints;
  const sigHintsAfter = afterInf.hints;
  let classInvoke: SandboxClassInvokeSpec | undefined;

  if (beforeInf.desugared && afterInf.desugared) {
    if (sigHints.hasSyntheticSelf && sigHintsAfter.hasSyntheticSelf) {
      const pA = sigHints.params[0];
      const pB = sigHintsAfter.params[0];
      const layoutA = pA?.kind === "record" ? hintShapeSig(pA) : "";
      const layoutB = pB?.kind === "record" ? hintShapeSig(pB) : "";
      if (layoutA !== layoutB) {
        return {
          ok: false,
          tried: 0,
          error: "class instance state layout changed between before and after (cannot directly fuzz desugared __self state records)",
        };
      }
    }
  } else if (entry.includes("__") || afterEntry.includes("__")) {
    const dirA = analyzeDirectClassMember(beforeText, beforePath, entry, resolveDir, options?.beforeReadFile);
    const dirB = analyzeDirectClassMember(afterText, afterPath, afterEntry, resolveDir, options?.afterReadFile);
    if (!dirA.ok || !dirB.ok) {
      const reason = !dirA.ok ? dirA.reason : (!dirB.ok ? dirB.reason : "unsupported class member");
      return {
        ok: false,
        tried: 0,
        error: `file does not expose function '${entry}' (direct class invocation blocked: ${reason})`,
      };
    }
    const a = dirA.analysis;
    const b = dirB.analysis;
    if (a.kind !== b.kind) {
      return {
        ok: false,
        tried: 0,
        error: `file does not expose function '${entry}' (direct class invocation blocked: member kind changed ${a.kind} -> ${b.kind})`,
      };
    }
    if (a.kind !== "static") {
      if (a.ctorTokenSig !== b.ctorTokenSig) {
        return {
          ok: false,
          tried: 0,
          error: `file does not expose function '${entry}' (direct class invocation blocked: constructor changed between before and after)`,
        };
      }
      if (a.fieldDeclsSig !== b.fieldDeclsSig) {
        return {
          ok: false,
          tried: 0,
          error: `file does not expose function '${entry}' (direct class invocation blocked: instance field initializers changed between before and after)`,
        };
      }
      const layoutA = hintShapeSig({ kind: "record", fields: a.receiverFields });
      const layoutB = hintShapeSig({ kind: "record", fields: b.receiverFields });
      if (layoutA !== layoutB) {
        return {
          ok: false,
          tried: 0,
          error: "class instance state layout changed between before and after (cannot synthesize matching 'this' receivers)",
        };
      }
      sigHints = {
        params: [{ kind: "record", fields: a.receiverFields }, ...a.methodParams],
        isCurried: a.isCurried,
        hasSyntheticSelf: true,
      };
    } else {
      sigHints = {
        params: a.methodParams,
        isCurried: a.isCurried,
      };
    }
    classInvoke = {
      kind: a.kind,
      beforeClassName: a.className,
      afterClassName: b.className,
      beforeMemberName: a.memberName,
      afterMemberName: b.memberName,
    };
  }

  let beforeBundle;
  let afterBundle;
  try {
    beforeBundle = collectTranspiledBundle(beforeText, beforePath, {
      entryName: entry,
      desugarMode: classInvoke ? "never" : "class-method-only",
      exposeClassName: classInvoke?.beforeClassName,
      resolveDir,
      readFile: options?.beforeReadFile,
      pruneUnusedImports: true,
    });
    afterBundle = collectTranspiledBundle(afterText, afterPath, {
      entryName: afterEntry,
      desugarMode: classInvoke ? "never" : "class-method-only",
      exposeClassName: classInvoke?.afterClassName,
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
      ...(classInvoke ? { classInvoke } : {}),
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
