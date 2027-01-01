// Parent-side static module bundler + zero-permission subprocess executor.
//
// Untrusted target code (PR before/after files and their dependencies) NEVER
// executes in the host Node.js process for counterexample search or fuzzing.
// Instead:
//   1. The parent statically desugars, transpiles, and bundles all required
//      modules to CommonJS without executing any target code.
//   2. The parent spawns an isolated child `node --permission` process with:
//        - `env: {}` (zero host secrets / GITHUB_TOKEN / credentials)
//        - zero `--allow-fs-read`, `--allow-fs-write`, `--allow-child-process`,
//          `--allow-worker`, `--allow-addons`, `--allow-net` permissions
//        - locked-down `Module._load` allowing only pure Node built-ins
//        - deleted `fetch` / `WebSocket` / `XMLHttpRequest`
//        - hard wall-clock timeout with SIGKILL
//   3. If the Node permission model is unavailable, execution fails closed
//      (never falls back to in-process `new Function`).
import { spawn, spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { existsSync, readFileSync, statSync } from "node:fs";
import { isBuiltin } from "node:module";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { desugarClasses } from "./desugar-classes.js";
import {
  isPathContainedIn,
  isSafeNodeBuiltin,
  makeImportMeta,
  normalizeBuiltinSpecifier,
  resolveLibrary,
  resolvePackageImports,
  resolveReflectMetadataEntry,
  SAFE_NODE_BUILTINS,
  transpileToCommonJs,
  tryResolveFileCandidate,
} from "./libload.js";
import { resolveTsConfigPathTargets, type VirtualFileReader } from "./resolve-types.js";
import type { BundledModule, ModuleBundle, SandboxJob } from "./sandbox-worker.js";

function makeResultMarker(): string {
  return `__REPROOF_SANDBOX_RESULT_${randomBytes(16).toString("hex")}__:`;
}

let cachedPermFlag: string | null | undefined;
let cachedWorkerCode: string | undefined;

function detectPermissionFlag(): string {
  if (cachedPermFlag !== undefined) {
    if (cachedPermFlag === null) {
      throw new Error("Node.js permission model (--permission) is required for sandboxed JS evaluation");
    }
    return cachedPermFlag;
  }
  for (const flag of ["--permission", "--experimental-permission"]) {
    const res = spawnSync(process.execPath, [flag, "-e", "process.exit(0)"], {
      env: {},
      stdio: "ignore",
      timeout: 3000,
    });
    if (!res.error && res.status === 0) {
      cachedPermFlag = flag;
      return flag;
    }
  }
  cachedPermFlag = null;
  throw new Error("Node.js permission model (--permission) is required for sandboxed JS evaluation");
}

function getWorkerCode(): string {
  if (cachedWorkerCode !== undefined) return cachedWorkerCode;
  const selfDir = dirname(fileURLToPath(import.meta.url));
  const jsPath = resolve(selfDir, "sandbox-worker.js");
  const tsPath = resolve(selfDir, "sandbox-worker.ts");
  let srcPath: string;
  if (existsSync(jsPath)) srcPath = jsPath;
  else if (existsSync(tsPath)) srcPath = tsPath;
  else throw new Error(`reproof sandbox worker not found at ${jsPath} or ${tsPath}`);
  const raw = readFileSync(srcPath, "utf8");
  cachedWorkerCode = transpileToCommonJs(raw, srcPath);
  return cachedWorkerCode;
}

function readDiskFile(absPath: string): string | null {
  try {
    if (!statSync(absPath).isFile()) return null;
    return readFileSync(absPath, "utf8");
  } catch {
    return null;
  }
}

function unwrapCallTarget(expr: ts.Expression): ts.Expression {
  let cur = expr;
  for (;;) {
    if (ts.isParenthesizedExpression(cur)) {
      cur = cur.expression;
      continue;
    }
    if (ts.isBinaryExpression(cur) && cur.operatorToken.kind === ts.SyntaxKind.CommaToken) {
      cur = cur.right;
      continue;
    }
    break;
  }
  return cur;
}

function extractRequireSpecifiers(cjsCode: string, fileName: string): string[] {
  const sf = ts.createSourceFile(fileName, cjsCode, ts.ScriptTarget.ES2022, false, ts.ScriptKind.JS);
  const reqFnNames = new Set<string>(["require"]);
  const findReqAliases = (node: ts.Node): void => {
    if (
      ts.isVariableDeclaration(node) &&
      ts.isIdentifier(node.name) &&
      node.initializer &&
      ts.isCallExpression(node.initializer)
    ) {
      const callee = unwrapCallTarget(node.initializer.expression);
      if (
        (ts.isIdentifier(callee) && callee.text === "createRequire") ||
        (ts.isPropertyAccessExpression(callee) && callee.name.text === "createRequire")
      ) {
        reqFnNames.add(node.name.text);
      }
    }
    ts.forEachChild(node, findReqAliases);
  };
  findReqAliases(sf);

  const specs = new Set<string>();
  const visit = (node: ts.Node): void => {
    if (
      ts.isCallExpression(node) &&
      ts.isIdentifier(node.expression) &&
      (reqFnNames.has(node.expression.text) || node.expression.text.startsWith("__reproof_esm_require")) &&
      node.arguments.length >= 1
    ) {
      const arg = node.arguments[0]!;
      if (ts.isStringLiteral(arg) || ts.isNoSubstitutionTemplateLiteral(arg)) {
        specs.add(arg.text);
      }
    }
    ts.forEachChild(node, visit);
  };
  visit(sf);
  return [...specs];
}

function isPureLazyFunctionInit(expr: ts.Expression): boolean {
  let cur = expr;
  while (
    ts.isParenthesizedExpression(cur) ||
    ts.isAsExpression(cur) ||
    ts.isSatisfiesExpression(cur) ||
    ts.isTypeAssertionExpression(cur)
  ) {
    cur = cur.expression;
  }
  return ts.isArrowFunction(cur) || ts.isFunctionExpression(cur);
}

function collectBindingIds(b: ts.BindingName, out: Set<string>): void {
  if (ts.isIdentifier(b)) out.add(b.text);
  else if (ts.isObjectBindingPattern(b)) {
    for (const el of b.elements) collectBindingIds(el.name, out);
  } else if (ts.isArrayBindingPattern(b)) {
    for (const el of b.elements) {
      if (ts.isBindingElement(el)) collectBindingIds(el.name, out);
    }
  }
}

/** Conservatively collect all value-position identifier references within `root`
 *  (skipping only pure type positions; ALWAYS walking `ExpressionWithTypeArguments.expression`,
 *  decorators, JSX tags, shorthand properties, and computed property names). */
function collectValueIdentifiers(root: ts.Node, out: Set<string>): void {
  const walk = (n: ts.Node): void => {
    if (ts.isExpressionWithTypeArguments(n)) {
      walk(n.expression);
      return;
    }
    if (
      ts.isTypeNode(n) ||
      ts.isTypeAliasDeclaration(n) ||
      ts.isInterfaceDeclaration(n) ||
      ts.isTypeParameterDeclaration(n)
    ) {
      return;
    }
    if (ts.isAsExpression(n) || ts.isSatisfiesExpression(n) || ts.isTypeAssertionExpression(n)) {
      walk(n.expression);
      return;
    }
    if (ts.isIdentifier(n)) {
      out.add(n.text);
      return;
    }
    if (ts.isPropertyAccessExpression(n)) {
      walk(n.expression);
      return;
    }
    if (ts.isPropertyAssignment(n)) {
      if (ts.isComputedPropertyName(n.name)) walk(n.name.expression);
      walk(n.initializer);
      return;
    }
    if (ts.isShorthandPropertyAssignment(n)) {
      out.add(n.name.text);
      if (n.objectAssignmentInitializer) walk(n.objectAssignmentInitializer);
      return;
    }
    if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) {
      out.add("React");
    }
    if (ts.isJsxAttribute(n)) {
      if (n.initializer) walk(n.initializer);
      return;
    }
    if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
      if (!ts.isIdentifier(n.tagName) || !/^[a-z]/.test(n.tagName.text)) {
        walk(n.tagName);
      }
      walk(n.attributes);
      return;
    }
    if (ts.isJsxClosingElement(n)) {
      return;
    }
    if (ts.isLabeledStatement(n)) {
      walk(n.statement);
      return;
    }
    if (ts.isBreakOrContinueStatement(n)) {
      return;
    }
    if (ts.isImportDeclaration(n) || ts.isImportEqualsDeclaration(n)) {
      return;
    }
    ts.forEachChild(n, walk);
  };
  walk(root);
}

function fileHasEvalOrWith(sf: ts.SourceFile): boolean {
  let bad = false;
  const walk = (n: ts.Node): void => {
    if (bad) return;
    if (ts.isWithStatement(n)) {
      bad = true;
      return;
    }
    if (ts.isExpressionWithTypeArguments(n)) {
      walk(n.expression);
      return;
    }
    if (
      ts.isTypeNode(n) ||
      ts.isTypeAliasDeclaration(n) ||
      ts.isInterfaceDeclaration(n) ||
      ts.isTypeParameterDeclaration(n)
    ) {
      return;
    }
    if (ts.isPropertyAccessExpression(n)) {
      walk(n.expression);
      return;
    }
    if (ts.isPropertyAssignment(n)) {
      if (ts.isComputedPropertyName(n.name)) walk(n.name.expression);
      walk(n.initializer);
      return;
    }
    if (ts.isIdentifier(n) && n.text === "eval") {
      bad = true;
      return;
    }
    ts.forEachChild(n, walk);
  };
  walk(sf);
  return bad;
}

/** True iff `sourceText` contains only lazy/pure top-level declarations, imports, and
 *  exports (zero load-time side-effect statements, zero non-lazy variable initializers,
 *  zero class heritage/static initializers/blocks, zero `eval`/`with`). */
function isModuleLoadSideEffectFree(sourceText: string, fileName: string): boolean {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  if (fileHasEvalOrWith(sf)) return false;
  for (const stmt of sf.statements) {
    if (
      ts.isEmptyStatement(stmt) ||
      ts.isTypeAliasDeclaration(stmt) ||
      ts.isInterfaceDeclaration(stmt) ||
      ts.isImportDeclaration(stmt) ||
      ts.isImportEqualsDeclaration(stmt) ||
      ts.isExportDeclaration(stmt)
    ) {
      if (ts.isImportDeclaration(stmt)) {
        // Bare side-effect import `import "./init"` or `import {} from "./init"` is NOT side-effect-free.
        const cl = stmt.importClause;
        if (!cl) return false;
        if (
          !cl.isTypeOnly &&
          !cl.name &&
          cl.namedBindings &&
          ts.isNamedImports(cl.namedBindings) &&
          cl.namedBindings.elements.length === 0
        ) {
          return false;
        }
      }
      continue;
    }
    if (ts.isFunctionDeclaration(stmt)) {
      if (ts.canHaveDecorators(stmt) && (ts.getDecorators(stmt)?.length ?? 0) > 0) return false;
      continue;
    }
    if (ts.isVariableStatement(stmt)) {
      const ok = stmt.declarationList.declarations.every(
        (d) =>
          ts.isIdentifier(d.name) &&
          d.initializer !== undefined &&
          isPureLazyFunctionInit(d.initializer),
      );
      if (!ok) return false;
      continue;
    }
    if (ts.isClassDeclaration(stmt)) {
      if (ts.canHaveDecorators(stmt) && (ts.getDecorators(stmt)?.length ?? 0) > 0) return false;
      if (stmt.heritageClauses && stmt.heritageClauses.some((hc) => hc.token === ts.SyntaxKind.ExtendsKeyword)) {
        return false;
      }
      for (const m of stmt.members) {
        if (ts.canHaveDecorators(m) && (ts.getDecorators(m)?.length ?? 0) > 0) return false;
        if (
          ts.isMethodDeclaration(m) ||
          ts.isConstructorDeclaration(m) ||
          ts.isGetAccessorDeclaration(m) ||
          ts.isSetAccessorDeclaration(m)
        ) {
          for (const p of m.parameters) {
            if (ts.canHaveDecorators(p) && (ts.getDecorators(p)?.length ?? 0) > 0) return false;
          }
        }
        if (ts.isClassStaticBlockDeclaration(m)) return false;
        if ("name" in m && m.name && ts.isComputedPropertyName(m.name)) return false;
        if (
          ts.isPropertyDeclaration(m) &&
          ts.canHaveModifiers(m) &&
          ts.getModifiers(m)?.some((mod) => mod.kind === ts.SyntaxKind.StaticKeyword) &&
          m.initializer
        ) {
          return false;
        }
      }
      continue;
    }
    return false;
  }
  return true;
}

/** Collect exported-name -> local-binding mapping for a local module. Returns `null`
 *  for any requested export that cannot be resolved to a local declaration (e.g. re-export). */
function resolveLocalExportRoots(
  sf: ts.SourceFile,
  requestedExports: ReadonlySet<string>,
): Set<string> | null {
  const localDecls = new Set<string>();
  const exportToLocal = new Map<string, string>();
  const hasExportMod = (n: ts.Node): boolean =>
    ts.canHaveModifiers(n) && Boolean(ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword));
  const hasDefaultMod = (n: ts.Node): boolean =>
    ts.canHaveModifiers(n) && Boolean(ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword));

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name) {
      localDecls.add(stmt.name.text);
      if (hasExportMod(stmt)) {
        if (hasDefaultMod(stmt)) exportToLocal.set("default", stmt.name.text);
        else exportToLocal.set(stmt.name.text, stmt.name.text);
      }
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      localDecls.add(stmt.name.text);
      if (hasExportMod(stmt)) {
        if (hasDefaultMod(stmt)) exportToLocal.set("default", stmt.name.text);
        else exportToLocal.set(stmt.name.text, stmt.name.text);
      }
    } else if (ts.isEnumDeclaration(stmt)) {
      localDecls.add(stmt.name.text);
      if (hasExportMod(stmt)) exportToLocal.set(stmt.name.text, stmt.name.text);
    } else if (ts.isModuleDeclaration(stmt) && ts.isIdentifier(stmt.name)) {
      localDecls.add(stmt.name.text);
      if (hasExportMod(stmt)) exportToLocal.set(stmt.name.text, stmt.name.text);
    } else if (ts.isVariableStatement(stmt)) {
      const exp = hasExportMod(stmt);
      for (const d of stmt.declarationList.declarations) {
        const ids = new Set<string>();
        collectBindingIds(d.name, ids);
        for (const id of ids) {
          localDecls.add(id);
          if (exp) exportToLocal.set(id, id);
        }
      }
    }
  }
  for (const stmt of sf.statements) {
    if (
      ts.isExportDeclaration(stmt) &&
      !stmt.isTypeOnly &&
      !stmt.moduleSpecifier &&
      stmt.exportClause &&
      ts.isNamedExports(stmt.exportClause)
    ) {
      for (const el of stmt.exportClause.elements) {
        if (el.isTypeOnly) continue;
        const localName = (el.propertyName ?? el.name).text;
        if (localDecls.has(localName)) exportToLocal.set(el.name.text, localName);
      }
    } else if (ts.isExportAssignment(stmt) && !stmt.isExportEquals && ts.isIdentifier(stmt.expression)) {
      if (localDecls.has(stmt.expression.text)) exportToLocal.set("default", stmt.expression.text);
    }
  }

  const out = new Set<string>();
  for (const exp of requestedExports) {
    const local = exportToLocal.get(exp);
    if (!local) return null;
    out.add(local);
  }
  return out;
}

/** Extract strictly-named imported symbols per specifier from a TS source file.
 *  Any specifier imported via default, namespace (`* as`), bare side-effect, `export ... from`,
 *  or direct `require(...)` is mapped to `"ALL"` so no pruning happens on that dependency. */
function collectNamedImportsBySpec(sourceText: string, fileName: string): Map<string, Set<string> | "ALL"> {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const out = new Map<string, Set<string> | "ALL">();
  const markAll = (spec: string): void => {
    out.set(spec, "ALL");
  };
  const addName = (spec: string, name: string): void => {
    const cur = out.get(spec);
    if (cur === "ALL") return;
    if (cur) cur.add(name);
    else out.set(spec, new Set([name]));
  };

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const spec = stmt.moduleSpecifier.text;
      const cl = stmt.importClause;
      if (!cl) {
        markAll(spec);
        continue;
      }
      if (cl.isTypeOnly) continue;
      if (cl.name) {
        markAll(spec);
        continue;
      }
      const nb = cl.namedBindings;
      if (!nb) {
        markAll(spec);
        continue;
      }
      if (ts.isNamespaceImport(nb)) {
        markAll(spec);
        continue;
      }
      if (nb.elements.length === 0) {
        markAll(spec);
        continue;
      }
      const runtimeEls = nb.elements.filter((el) => !el.isTypeOnly);
      if (runtimeEls.length === 0) continue;
      for (const el of runtimeEls) {
        addName(spec, (el.propertyName ?? el.name).text);
      }
    } else if (
      ts.isImportEqualsDeclaration(stmt) &&
      !stmt.isTypeOnly &&
      ts.isExternalModuleReference(stmt.moduleReference) &&
      ts.isStringLiteral(stmt.moduleReference.expression)
    ) {
      markAll(stmt.moduleReference.expression.text);
    } else if (ts.isExportDeclaration(stmt) && !stmt.isTypeOnly && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
      markAll(stmt.moduleSpecifier.text);
    }
  }

  // Also detect any raw `require("...")`, `createRequire`-derived calls, or dynamic `import("...")`.
  const reqFns = new Set<string>(["require"]);
  const findReqFns = (n: ts.Node): void => {
    if (
      ts.isVariableDeclaration(n) &&
      ts.isIdentifier(n.name) &&
      n.initializer &&
      ts.isCallExpression(n.initializer)
    ) {
      const callee = unwrapCallTarget(n.initializer.expression);
      if (
        (ts.isIdentifier(callee) && callee.text === "createRequire") ||
        (ts.isPropertyAccessExpression(callee) && callee.name.text === "createRequire")
      ) {
        reqFns.add(n.name.text);
      }
    }
    ts.forEachChild(n, findReqFns);
  };
  findReqFns(sf);
  const scanRequireCalls = (n: ts.Node): void => {
    if (ts.isCallExpression(n) && n.arguments.length >= 1) {
      const arg = n.arguments[0]!;
      if (ts.isStringLiteral(arg) || ts.isNoSubstitutionTemplateLiteral(arg)) {
        if (
          n.expression.kind === ts.SyntaxKind.ImportKeyword ||
          (ts.isIdentifier(n.expression) && reqFns.has(n.expression.text))
        ) {
          markAll(arg.text);
        }
      }
    }
    ts.forEachChild(n, scanRequireCalls);
  };
  scanRequireCalls(sf);
  return out;
}

/** Blank out unreachable top-level import declarations whose target specifiers would
 *  fail to load in the zero-permission sandbox (e.g. unused `import fs from "node:fs/promises"`
 *  or unresolvable/native packages), while NEVER pruning bare side-effect imports,
 *  imports reachable from `rootNames` or load-time top-level code, or healthy loadable modules. */
function pruneUnusedBlockedImports(
  rawSource: string,
  fileName: string,
  rootNames: ReadonlySet<string>,
  shouldPruneSpec: (spec: string) => boolean,
): string {
  if (rootNames.size === 0) return rawSource;
  const sf = ts.createSourceFile(fileName, rawSource, ts.ScriptTarget.Latest, true);
  if (fileHasEvalOrWith(sf)) return rawSource;

  const declNodesByName = new Map<string, ts.Node[]>();
  const addDecl = (name: string, node: ts.Node): void => {
    const arr = declNodesByName.get(name);
    if (arr) arr.push(node);
    else declNodesByName.set(name, [node]);
  };
  const importedLocalNames = new Set<string>();
  const candidateImports: Array<{ stmt: ts.Statement; spec: string; bindings: string[] }> = [];

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const cl = stmt.importClause;
      if (!cl || cl.isTypeOnly) continue;
      const bindings: string[] = [];
      if (cl.name) bindings.push(cl.name.text);
      const nb = cl.namedBindings;
      if (nb && ts.isNamespaceImport(nb)) {
        bindings.push(nb.name.text);
      } else if (nb && ts.isNamedImports(nb)) {
        if (nb.elements.length === 0 && !cl.name) continue; // bare `import {} from "..."`
        for (const el of nb.elements) {
          if (!el.isTypeOnly) bindings.push(el.name.text);
        }
      }
      if (bindings.length === 0) continue;
      for (const b of bindings) importedLocalNames.add(b);
      candidateImports.push({ stmt, spec: stmt.moduleSpecifier.text, bindings });
    } else if (
      ts.isImportEqualsDeclaration(stmt) &&
      !stmt.isTypeOnly &&
      ts.isExternalModuleReference(stmt.moduleReference) &&
      ts.isStringLiteral(stmt.moduleReference.expression)
    ) {
      importedLocalNames.add(stmt.name.text);
      candidateImports.push({
        stmt,
        spec: stmt.moduleReference.expression.text,
        bindings: [stmt.name.text],
      });
    } else if (ts.isFunctionDeclaration(stmt) && stmt.name) {
      addDecl(stmt.name.text, stmt);
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      addDecl(stmt.name.text, stmt);
    } else if (ts.isEnumDeclaration(stmt)) {
      addDecl(stmt.name.text, stmt);
    } else if (ts.isModuleDeclaration(stmt) && ts.isIdentifier(stmt.name)) {
      addDecl(stmt.name.text, stmt);
    } else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        const ids = new Set<string>();
        collectBindingIds(d.name, ids);
        for (const id of ids) addDecl(id, d);
      }
    }
  }

  if (candidateImports.length === 0) return rawSource;
  // Every root must map to a local declaration (never an imported binding or missing name).
  for (const r of rootNames) {
    if (!declNodesByName.has(r) || importedLocalNames.has(r)) return rawSource;
  }

  const reachable = new Set<string>(rootNames);
  const queue: string[] = [...rootNames];
  const markReachable = (id: string): void => {
    if (!reachable.has(id)) {
      reachable.add(id);
      queue.push(id);
    }
  };
  const markNodeRefs = (node: ts.Node): void => {
    const refs = new Set<string>();
    collectValueIdentifiers(node, refs);
    for (const r of refs) markReachable(r);
  };

  // Seed reachable set with all load-time-executing top-level statements/initializers/headers.
  for (const stmt of sf.statements) {
    if (
      ts.isEmptyStatement(stmt) ||
      ts.isTypeAliasDeclaration(stmt) ||
      ts.isInterfaceDeclaration(stmt) ||
      ts.isImportDeclaration(stmt) ||
      ts.isImportEqualsDeclaration(stmt)
    ) {
      continue;
    }
    if (ts.isFunctionDeclaration(stmt)) {
      if (ts.canHaveDecorators(stmt)) {
        for (const dec of ts.getDecorators(stmt) ?? []) markNodeRefs(dec);
      }
      continue;
    }
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.initializer && isPureLazyFunctionInit(d.initializer)) {
          continue;
        }
        markNodeRefs(d);
      }
      continue;
    }
    if (ts.isClassDeclaration(stmt)) {
      if (ts.canHaveDecorators(stmt)) {
        for (const dec of ts.getDecorators(stmt) ?? []) markNodeRefs(dec);
      }
      if (stmt.heritageClauses) {
        for (const hc of stmt.heritageClauses) {
          if (hc.token === ts.SyntaxKind.ExtendsKeyword) markNodeRefs(hc);
        }
      }
      for (const m of stmt.members) {
        if (ts.canHaveDecorators(m)) {
          for (const dec of ts.getDecorators(m) ?? []) markNodeRefs(dec);
        }
        if (
          ts.isMethodDeclaration(m) ||
          ts.isConstructorDeclaration(m) ||
          ts.isGetAccessorDeclaration(m) ||
          ts.isSetAccessorDeclaration(m)
        ) {
          for (const p of m.parameters) {
            if (ts.canHaveDecorators(p)) {
              for (const dec of ts.getDecorators(p) ?? []) markNodeRefs(dec);
            }
          }
        }
        if (ts.isClassStaticBlockDeclaration(m)) {
          markNodeRefs(m);
        } else {
          if ("name" in m && m.name && ts.isComputedPropertyName(m.name)) {
            markNodeRefs(m.name.expression);
          }
          if (
            ts.isPropertyDeclaration(m) &&
            ts.canHaveModifiers(m) &&
            ts.getModifiers(m)?.some((mod) => mod.kind === ts.SyntaxKind.StaticKeyword) &&
            m.initializer
          ) {
            markNodeRefs(m.initializer);
          }
        }
      }
      continue;
    }
    if (ts.isExportDeclaration(stmt)) {
      if (!stmt.isTypeOnly && !stmt.moduleSpecifier && stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
        for (const el of stmt.exportClause.elements) {
          if (el.isTypeOnly) continue;
          const localName = (el.propertyName ?? el.name).text;
          if (importedLocalNames.has(localName)) markReachable(localName);
        }
      }
      continue;
    }
    if (ts.isExportAssignment(stmt)) {
      if (ts.isIdentifier(stmt.expression)) {
        if (importedLocalNames.has(stmt.expression.text)) markReachable(stmt.expression.text);
      } else if (!isPureLazyFunctionInit(stmt.expression)) {
        markNodeRefs(stmt.expression);
      }
      continue;
    }
    // Any other top-level statement (`ExpressionStatement`, `IfStatement`, `Enum`, `Namespace`, etc.)
    markNodeRefs(stmt);
  }

  // Fixed-point reachability closure over local declarations.
  while (queue.length > 0) {
    const cur = queue.pop()!;
    const nodes = declNodesByName.get(cur);
    if (!nodes) continue;
    for (const n of nodes) markNodeRefs(n);
  }

  const pruneSpans: Array<{ start: number; end: number }> = [];
  for (const cand of candidateImports) {
    if (cand.bindings.some((b) => reachable.has(b))) continue;
    if (!shouldPruneSpec(cand.spec)) continue;
    pruneSpans.push({ start: cand.stmt.getStart(sf), end: cand.stmt.getEnd() });
  }
  if (pruneSpans.length === 0) return rawSource;

  pruneSpans.sort((a, b) => a.start - b.start);
  let out = "";
  let cursor = 0;
  for (const sp of pruneSpans) {
    out += rawSource.slice(cursor, sp.start);
    out += rawSource.slice(sp.start, sp.end).replace(/[^\r\n]/g, " ");
    cursor = sp.end;
  }
  out += rawSource.slice(cursor);
  return out;
}

function tryResolveVirtualLocal(
  baseAbs: string,
  readFile: VirtualFileReader,
): { filePath: string; text: string } | undefined {
  const stripped =
    baseAbs.endsWith(".js")
      ? baseAbs.slice(0, -3)
      : baseAbs.endsWith(".mjs") || baseAbs.endsWith(".cjs") || baseAbs.endsWith(".jsx")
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
    `${baseAbs}.jsx`,
    resolve(baseAbs, "index.ts"),
    resolve(baseAbs, "index.tsx"),
    resolve(baseAbs, "index.js"),
    resolve(baseAbs, "index.cjs"),
    resolve(baseAbs, "index.mjs"),
    resolve(baseAbs, "index.jsx"),
  ];
  for (const c of candidates) {
    const text = readFile(c);
    if (text !== null) return { filePath: c, text };
  }
  return undefined;
}

export interface BundleOptions {
  entryName?: string;
  desugarMode: "always" | "class-method-only" | "never";
  /** When fuzzing a class member directly without desugaring, expose this class binding
   *  on `exports.__reproof_cls_<name>` and root unused-import pruning at `<name>`. */
  exposeClassName?: string;
  resolveDir?: string;
  readFile?: VirtualFileReader;
  /** When true, strip top-level imports that are strictly unreachable from `entryName`
   *  (and all load-time top-level code) AND would fail to load in the zero-permission
   *  sandbox (e.g. unused `node:fs/promises` or missing/native packages). Never strips
   *  bare side-effect imports, reachable imports, or healthy loadable modules. */
  pruneUnusedImports?: boolean;
}

/** Statically collect and transpile the entry module plus all transitively
 *  imported local modules, tsconfig-aliased modules, and installed library
 *  modules WITHOUT executing a single line of target code. */
export function collectTranspiledBundle(
  entrySource: string,
  entryFilePath: string,
  opts: BundleOptions,
): ModuleBundle {
  const abs = resolve(entryFilePath);
  const readFile = opts.readFile ?? readDiskFile;
  const rootResolveDir = opts.resolveDir ? resolve(opts.resolveDir) : dirname(abs);

  let effectiveSource = entrySource;
  const shouldDesugar =
    opts.desugarMode !== "never" &&
    Boolean(opts.entryName) &&
    (opts.desugarMode === "always" || opts.entryName!.includes("__"));
  if (shouldDesugar && opts.entryName) {
    const dirs = opts.resolveDir ? [rootResolveDir, dirname(abs)] : [dirname(abs)];
    try {
      effectiveSource = desugarClasses(
        entrySource,
        abs,
        opts.entryName,
        (_node, msg) => {
          throw new Error(msg);
        },
        { resolveDirs: dirs, readFile },
      ).source;
    } catch {
      effectiveSource = entrySource;
    }
  }

  const modules: Record<string, BundledModule> = {};
  const resolveMap: Record<string, Record<string, { target: string } | { builtin: string } | { error: string }>> = {};
  const requestedLocalExports = new Map<string, Set<string> | "ALL">();
  const prunedLocalRoots = new Map<string, Set<string> | "ALL">();

  /** Bounded static check (zero execution) whether loading `spec` from `fromDir` would
   *  fail on a blocked unsafe Node builtin, absolute path, or unresolvable module, AND
   *  for any module-backed target, every module in its ENTIRE transitive closure (local
   *  and external packages alike, failing closed if the 64-module cap is reached) is
   *  verified load-time side-effect-free so pruning never drops a global mutation. */
  const specWouldFailInSandbox = (
    spec: string,
    fromDir: string,
    fromPkg: boolean,
    curPkgRoot?: string,
  ): boolean => {
    const checkModuleTransitiveFail = (
      startFile: string,
      startText: string,
      startFromPkg: boolean,
      startPkgRoot?: string,
    ): boolean => {
      const MAX_VISITED = 64;
      const seen = new Set<string>();
      const queue: Array<{ abs: string; text: string; fromPkg: boolean; pkgRoot?: string }> = [
        { abs: startFile, text: startText, fromPkg: startFromPkg, pkgRoot: startPkgRoot },
      ];
      let sawFailure = false;
      while (queue.length > 0) {
        const cur = queue.pop()!;
        if (seen.has(cur.abs)) continue;
        // Fail closed on cap: uninspected transitive dependencies may have load-time side effects.
        if (seen.size >= MAX_VISITED) return false;
        seen.add(cur.abs);
        if (cur.abs.endsWith(".json")) continue;
        // EVERY visited module (local AND external package) must be load-time side-effect-free.
        if (!isModuleLoadSideEffectFree(cur.text, cur.abs)) return false;
        let cjs: string;
        try {
          cjs = transpileToCommonJs(cur.text, cur.abs);
        } catch {
          sawFailure = true;
          continue;
        }
        const curDir = dirname(cur.abs);
        for (const s of extractRequireSpecifiers(cjs, cur.abs)) {
          const norm = normalizeBuiltinSpecifier(s);
          if (norm === "module" || isSafeNodeBuiltin(s)) continue;
          if (s.startsWith("node:") || isBuiltin(s)) {
            sawFailure = true;
            continue;
          }
          if (s.startsWith("/")) {
            sawFailure = true;
            continue;
          }
          if (s.startsWith("#")) {
            try {
              const hit = resolvePackageImports(s, curDir, {
                pkgRoot: cur.fromPkg ? cur.pkgRoot : undefined,
                readFile: cur.fromPkg ? undefined : readFile,
                resolveLocal: cur.fromPkg ? undefined : (b) => tryResolveVirtualLocal(b, readFile)?.filePath,
              });
              if (hit.kind === "builtin") continue;
              const txt = hit.isExternalPkg ? readDiskFile(hit.entryFile) : readFile(hit.entryFile);
              if (txt === null) {
                sawFailure = true;
                continue;
              }
              queue.push({
                abs: hit.entryFile,
                text: txt,
                fromPkg: hit.isExternalPkg,
                pkgRoot: hit.isExternalPkg ? hit.pkgDir : undefined,
              });
              continue;
            } catch {
              sawFailure = true;
              continue;
            }
          }
          if (s.startsWith("./") || s.startsWith("../") || s === "." || s === "..") {
            if (cur.fromPkg) {
              const hf = tryResolveFileCandidate(resolve(curDir, s));
              if (!hf || (cur.pkgRoot && !isPathContainedIn(cur.pkgRoot, hf))) {
                sawFailure = true;
                continue;
              }
              const txt = readDiskFile(hf);
              if (txt === null) {
                sawFailure = true;
                continue;
              }
              queue.push({ abs: hf, text: txt, fromPkg: true, pkgRoot: cur.pkgRoot });
            } else {
              const hit = tryResolveVirtualLocal(resolve(curDir, s), readFile);
              if (!hit) {
                sawFailure = true;
                continue;
              }
              queue.push({ abs: hit.filePath, text: hit.text, fromPkg: false });
            }
            continue;
          }
          try {
            const rp = resolveLibrary(s, curDir);
            const txt = readDiskFile(rp.entryFile);
            if (txt === null) {
              sawFailure = true;
              continue;
            }
            queue.push({ abs: rp.entryFile, text: txt, fromPkg: true, pkgRoot: rp.pkgDir });
          } catch {
            const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(
              curDir,
              s,
              cur.fromPkg ? readDiskFile : readFile,
            );
            let matched = false;
            for (const target of [...pathTargets, ...baseUrlTargets]) {
              const hit = tryResolveVirtualLocal(target, cur.fromPkg ? readDiskFile : readFile);
              if (hit) {
                queue.push({ abs: hit.filePath, text: hit.text, fromPkg: cur.fromPkg, pkgRoot: cur.pkgRoot });
                matched = true;
                break;
              }
            }
            if (!matched) sawFailure = true;
          }
        }
      }
      return sawFailure;
    };

    const norm = normalizeBuiltinSpecifier(spec);
    if (norm === "module" || isSafeNodeBuiltin(spec)) return false;
    if (spec.startsWith("node:") || isBuiltin(spec)) return true;
    if (spec.startsWith("/")) return true;
    if (spec.startsWith("#")) {
      try {
        const hit = resolvePackageImports(spec, fromDir, {
          pkgRoot: fromPkg ? curPkgRoot : undefined,
          readFile: fromPkg ? undefined : readFile,
          resolveLocal: fromPkg ? undefined : (b) => tryResolveVirtualLocal(b, readFile)?.filePath,
        });
        if (hit.kind === "builtin") return false;
        const txt = hit.isExternalPkg ? readDiskFile(hit.entryFile) : readFile(hit.entryFile);
        if (txt === null) return true;
        return checkModuleTransitiveFail(hit.entryFile, txt, hit.isExternalPkg, hit.isExternalPkg ? hit.pkgDir : undefined);
      } catch {
        return true;
      }
    }
    if (spec.startsWith("./") || spec.startsWith("../") || spec === "." || spec === "..") {
      const hit = tryResolveVirtualLocal(resolve(fromDir, spec), readFile);
      if (!hit) return true;
      return checkModuleTransitiveFail(hit.filePath, hit.text, false);
    }
    try {
      const rp = resolveLibrary(spec, fromDir);
      const txt = readDiskFile(rp.entryFile);
      if (txt === null) return true;
      return checkModuleTransitiveFail(rp.entryFile, txt, true, rp.pkgDir);
    } catch {
      const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(fromDir, spec, readFile);
      for (const target of [...pathTargets, ...baseUrlTargets]) {
        const hit = tryResolveVirtualLocal(target, readFile);
        if (hit) {
          return checkModuleTransitiveFail(hit.filePath, hit.text, false);
        }
      }
      return true;
    }
  };

  const mergeRequestedExports = (targetAbs: string, incoming: Set<string> | "ALL"): boolean => {
    const existing = requestedLocalExports.get(targetAbs);
    if (existing === "ALL") return false;
    if (incoming === "ALL") {
      requestedLocalExports.set(targetAbs, "ALL");
      return true;
    }
    if (!existing) {
      requestedLocalExports.set(targetAbs, new Set(incoming));
      return true;
    }
    let grew = false;
    for (const n of incoming) {
      if (!existing.has(n)) {
        existing.add(n);
        grew = true;
      }
    }
    return grew;
  };

  const addModule = (
    modAbs: string,
    rawSource: string,
    isEntry: boolean,
    fromPackage: boolean,
    modResolveDir?: string,
    pkgRoot?: string,
  ): void => {
    const desiredRoots = !isEntry && !fromPackage ? requestedLocalExports.get(modAbs) : undefined;
    if (Object.prototype.hasOwnProperty.call(modules, modAbs)) {
      if (isEntry || fromPackage || !opts.pruneUnusedImports) return;
      const prev = prunedLocalRoots.get(modAbs);
      if (prev === "ALL") return;
      if (desiredRoots !== "ALL" && prev && desiredRoots && [...desiredRoots].every((n) => prev.has(n))) {
        return;
      }
      // Requested export set grew for this local dependency: re-bundle with the enlarged set.
      delete modules[modAbs];
      delete resolveMap[modAbs];
    }
    if (modAbs.endsWith(".json")) {
      modules[modAbs] = {
        code: rawSource,
        isJson: true,
        dir: dirname(modAbs),
        importMeta: makeImportMeta(modAbs),
      };
      return;
    }

    const dir = modResolveDir ?? dirname(modAbs);
    let sourceForTranspile = rawSource;
    if (opts.pruneUnusedImports && !fromPackage) {
      const entryRootName = opts.exposeClassName ?? opts.entryName;
      if (isEntry && entryRootName) {
        sourceForTranspile = pruneUnusedBlockedImports(
          rawSource,
          modAbs,
          new Set([entryRootName]),
          (s) => specWouldFailInSandbox(s, dir, false),
        );
      } else if (!isEntry) {
        if (desiredRoots && desiredRoots !== "ALL") {
          const sfDep = ts.createSourceFile(modAbs, rawSource, ts.ScriptTarget.Latest, true);
          const localRoots = resolveLocalExportRoots(sfDep, desiredRoots);
          if (localRoots) {
            sourceForTranspile = pruneUnusedBlockedImports(
              rawSource,
              modAbs,
              localRoots,
              (s) => specWouldFailInSandbox(s, dir, false),
            );
            prunedLocalRoots.set(modAbs, new Set(desiredRoots));
          } else {
            prunedLocalRoots.set(modAbs, "ALL");
          }
        } else {
          prunedLocalRoots.set(modAbs, "ALL");
        }
      }
    }

    const namedBySpec =
      opts.pruneUnusedImports && !fromPackage
        ? collectNamedImportsBySpec(sourceForTranspile, modAbs)
        : undefined;

    const exposeEntry =
      isEntry && opts.exposeClassName && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(opts.exposeClassName)
        ? `\nif (typeof exports[${JSON.stringify(`__reproof_cls_${opts.exposeClassName}`)}] === "undefined") { try { if (typeof ${opts.exposeClassName} === "function") exports[${JSON.stringify(`__reproof_cls_${opts.exposeClassName}`)}] = ${opts.exposeClassName}; } catch (_) {} }\n`
        : isEntry && opts.entryName && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(opts.entryName)
          ? `\nif (typeof exports[${JSON.stringify(opts.entryName)}] === "undefined") { try { if (typeof ${opts.entryName} === "function") exports[${JSON.stringify(opts.entryName)}] = ${opts.entryName}; } catch (_) {} }\n`
          : "";
    const cjsCode = `${transpileToCommonJs(sourceForTranspile, modAbs)}${exposeEntry}`;
    modules[modAbs] = {
      code: cjsCode,
      dir: dirname(modAbs),
      importMeta: makeImportMeta(modAbs),
    };
    const perFile: Record<string, { target: string } | { builtin: string } | { error: string }> = {};
    resolveMap[modAbs] = perFile;

    const specs = extractRequireSpecifiers(cjsCode, modAbs);
    for (const spec of specs) {
      const norm = normalizeBuiltinSpecifier(spec);
      if (norm === "module" || isSafeNodeBuiltin(spec)) continue;
      if (spec.startsWith("node:") || isBuiltin(spec)) {
        perFile[spec] = { error: `blocked unsafe Node builtin '${spec}'` };
        continue;
      }
      if (spec.startsWith("#")) {
        try {
          const hit = resolvePackageImports(spec, dir, {
            pkgRoot: fromPackage ? pkgRoot : undefined,
            readFile: fromPackage ? undefined : readFile,
            resolveLocal: fromPackage ? undefined : (absBase) => tryResolveVirtualLocal(absBase, readFile)?.filePath,
          });
          if (hit.kind === "builtin") {
            perFile[spec] = { builtin: hit.spec };
            continue;
          }
          const text = hit.isExternalPkg ? readDiskFile(hit.entryFile) : readFile(hit.entryFile);
          if (text !== null) {
            perFile[spec] = { target: hit.entryFile };
            if (!hit.isExternalPkg && namedBySpec) {
              mergeRequestedExports(hit.entryFile, namedBySpec.get(spec) ?? "ALL");
            }
            addModule(
              hit.entryFile,
              text,
              false,
              hit.isExternalPkg,
              undefined,
              hit.isExternalPkg ? hit.pkgDir : undefined,
            );
            continue;
          }
          perFile[spec] = { error: `cannot read resolved package import '${spec}'` };
        } catch (e) {
          perFile[spec] = { error: e instanceof Error ? e.message : String(e) };
        }
        continue;
      }
      if (spec.startsWith("./") || spec.startsWith("../") || spec === "." || spec === "..") {
        if (fromPackage) {
          const hitFile = tryResolveFileCandidate(resolve(dir, spec));
          if (hitFile) {
            if (pkgRoot && !isPathContainedIn(pkgRoot, hitFile)) {
              perFile[spec] = { error: `blocked relative import '${spec}' escaping package root '${pkgRoot}'` };
              continue;
            }
            const text = readDiskFile(hitFile);
            if (text !== null) {
              perFile[spec] = { target: hitFile };
              addModule(hitFile, text, false, true, undefined, pkgRoot);
              continue;
            }
          }
        } else {
          const hit = tryResolveVirtualLocal(resolve(dir, spec), readFile);
          if (hit) {
            perFile[spec] = { target: hit.filePath };
            if (namedBySpec) {
              mergeRequestedExports(hit.filePath, namedBySpec.get(spec) ?? "ALL");
            }
            addModule(hit.filePath, hit.text, false, false);
            continue;
          }
        }
        perFile[spec] = { error: `cannot resolve relative import '${spec}' from '${dir}'` };
        continue;
      }
      if (spec.startsWith("/")) {
        perFile[spec] = { error: `blocked absolute import '${spec}'` };
        continue;
      }

      // Bare / package specifier: try installed library first, then tsconfig paths.
      let resolvedPkg: { pkgDir: string; entryFile: string } | undefined;
      let pkgErr: string | undefined;
      try {
        resolvedPkg = resolveLibrary(spec, dir);
      } catch (e) {
        pkgErr = e instanceof Error ? e.message : String(e);
      }
      if (resolvedPkg) {
        const text = readDiskFile(resolvedPkg.entryFile);
        if (text !== null) {
          perFile[spec] = { target: resolvedPkg.entryFile };
          addModule(resolvedPkg.entryFile, text, false, true, undefined, resolvedPkg.pkgDir);
          continue;
        }
      }
      const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(dir, spec, fromPackage ? readDiskFile : readFile);
      let matchedTsConfig = false;
      for (const target of [...pathTargets, ...baseUrlTargets]) {
        const hit = tryResolveVirtualLocal(target, fromPackage ? readDiskFile : readFile);
        if (hit) {
          perFile[spec] = { target: hit.filePath };
          if (!fromPackage && namedBySpec) {
            mergeRequestedExports(hit.filePath, namedBySpec.get(spec) ?? "ALL");
          }
          addModule(hit.filePath, hit.text, false, fromPackage, undefined, fromPackage ? pkgRoot : undefined);
          matchedTsConfig = true;
          break;
        }
      }
      if (!matchedTsConfig) {
        perFile[spec] = { error: pkgErr ?? `cannot resolve module '${spec}' from '${dir}'` };
      }
    }
  };

  addModule(abs, effectiveSource, true, false, rootResolveDir);

  let reflectSource: string | undefined;
  const reflectEntry = resolveReflectMetadataEntry(rootResolveDir);
  if (reflectEntry) {
    reflectSource = readDiskFile(reflectEntry) ?? undefined;
  }

  return { entryAbs: abs, modules, resolveMap, reflectSource };
}

// Bootstrap executed inside `node --permission` with `env: {}` and zero
// filesystem/process/worker/addon/net permissions.
//
// The per-invocation 128-bit CSPRNG result marker is passed on line 1 of stdin
// (never as a static string, never in process.argv, never inside msg) so
// untrusted code cannot forge IPC verdicts even if it reaches child stdout.
const SANDBOX_BOOTSTRAP = `
"use strict";
const Module = require("node:module");
const vm = require("node:vm");
const SAFE_NAMES = ${JSON.stringify([...SAFE_NODE_BUILTINS])};
const safeBuiltins = Object.create(null);
for (const name of SAFE_NAMES) {
  safeBuiltins[name] = require("node:" + name);
}
const writeOut = process.stdout.write.bind(process.stdout);
const realExit = typeof process.reallyExit === "function"
  ? process.reallyExit.bind(process)
  : process.exit.bind(process);
const nodeVersion = process.versions.node;
const platform = process.platform;
const arch = process.arch;

const blockedLoad = function blockedLoad(request) {
  const norm = typeof request === "string" && request.startsWith("node:") ? request.slice(5) : request;
  if (Object.prototype.hasOwnProperty.call(safeBuiltins, norm)) {
    return safeBuiltins[norm];
  }
  const err = new Error("Module '" + String(request) + "' is blocked inside reproof sandbox");
  err.code = "ERR_SANDBOX_BLOCKED";
  throw err;
};
Object.defineProperty(Module, "_load", { value: blockedLoad, configurable: false, writable: false });
for (const modProp of ["createRequire", "register", "registerHooks", "syncBuiltinESMExports", "findSourceMap"]) {
  try { Object.defineProperty(Module, modProp, { value: undefined, configurable: false, writable: false }); } catch (_) {}
}

for (const g of ["fetch", "WebSocket", "XMLHttpRequest", "EventSource"]) {
  try { delete globalThis[g]; } catch (_) {}
  try { Object.defineProperty(globalThis, g, { value: undefined, configurable: false, writable: false }); } catch (_) {}
}

const lockProcessSurface = () => {
  try { process.argv.length = 0; } catch (_) {}
  try { Object.defineProperty(process, "argv", { value: Object.freeze([]), configurable: false, writable: false }); } catch (_) {}
  try { Object.defineProperty(process, "execArgv", { value: Object.freeze([]), configurable: false, writable: false }); } catch (_) {}
  const procProto = Object.getPrototypeOf(process);
  for (const prop of [
    "getBuiltinModule",
    "binding",
    "_linkedBinding",
    "dlopen",
    "kill",
    "abort",
    "exit",
    "reallyExit",
    "setuid",
    "setgid",
    "seteuid",
    "setegid",
    "setgroups",
    "initgroups",
    "umask",
    "openStdin",
    "mainModule",
    "loadEnvFile",
  ]) {
    try { delete process[prop]; } catch (_) {}
    try { Object.defineProperty(process, prop, { value: undefined, configurable: false, writable: false }); } catch (_) {}
    if (procProto && prop in procProto) {
      try { delete procProto[prop]; } catch (_) {}
      try { Object.defineProperty(procProto, prop, { value: undefined, configurable: false, writable: false }); } catch (_) {}
    }
  }
};

process.on("unhandledRejection", () => {});

const chunks = [];
process.stdin.on("data", (c) => chunks.push(c));
process.stdin.on("end", async () => {
  const raw = Buffer.concat(chunks).toString("utf8");
  const nl = raw.indexOf("\\n");
  if (nl < 0) realExit(1);
  const resultMarker = raw.slice(0, nl);
  const bodyJson = raw.slice(nl + 1);
  lockProcessSurface();
  try {
    const msg = JSON.parse(bodyJson);
    const mod = { exports: {} };
    const fn = new Function("exports", "module", msg.workerCode);
    fn(mod.exports, mod);
    const res = await mod.exports.runSandboxJob(msg.job, {
      vm,
      safeBuiltins,
      safeBuiltinNames: SAFE_NAMES,
      nodeVersion,
      platform,
      arch,
    });
    writeOut("\\n" + resultMarker + JSON.stringify(res) + "\\n");
    realExit(0);
  } catch (err) {
    const out = { ok: false, error: err && err.message ? err.message : String(err) };
    writeOut("\\n" + resultMarker + JSON.stringify(out) + "\\n");
    realExit(0);
  }
});
`;

function parseMarkerLine(stdout: string, marker: string): unknown {
  const idx = stdout.lastIndexOf(marker);
  if (idx < 0) return undefined;
  const tail = stdout.slice(idx + marker.length);
  const nl = tail.indexOf("\n");
  const jsonText = nl >= 0 ? tail.slice(0, nl) : tail;
  return JSON.parse(jsonText);
}

export function runSandboxSync<T>(job: SandboxJob, timeoutMs = 10000): T {
  const permFlag = detectPermissionFlag();
  const workerCode = getWorkerCode();
  const marker = makeResultMarker();
  const input = `${marker}\n${JSON.stringify({ workerCode, job })}`;
  const res = spawnSync(process.execPath, [permFlag, "-e", SANDBOX_BOOTSTRAP], {
    input,
    env: {},
    encoding: "utf8",
    timeout: timeoutMs,
    killSignal: "SIGKILL",
    maxBuffer: 16 * 1024 * 1024,
  });
  if (res.error) {
    throw new Error(`sandboxed execution failed: ${res.error.message}`);
  }
  const parsed = parseMarkerLine(res.stdout ?? "", marker);
  if (parsed === undefined) {
    throw new Error(`sandboxed execution exited (${res.status ?? res.signal}) without result: ${(res.stderr ?? "").trim()}`);
  }
  return parsed as T;
}

export function runSandboxAsync<T>(job: SandboxJob, timeoutMs = 20000): Promise<T> {
  const permFlag = detectPermissionFlag();
  const workerCode = getWorkerCode();
  const marker = makeResultMarker();
  const input = `${marker}\n${JSON.stringify({ workerCode, job })}`;

  return new Promise<T>((resolvePromise, rejectPromise) => {
    const child = spawn(process.execPath, [permFlag, "-e", SANDBOX_BOOTSTRAP], {
      env: {},
      stdio: ["pipe", "pipe", "pipe"],
    });
    const outChunks: Buffer[] = [];
    const errChunks: Buffer[] = [];
    let settled = false;

    const finish = (fn: () => void): void => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      fn();
    };

    const timer = setTimeout(() => {
      child.kill("SIGKILL");
      finish(() => rejectPromise(new Error(`sandboxed execution timed out after ${timeoutMs}ms`)));
    }, timeoutMs);
    timer.unref?.();

    child.stdout.on("data", (chunk: Buffer) => outChunks.push(chunk));
    child.stderr.on("data", (chunk: Buffer) => errChunks.push(chunk));
    child.on("error", (err) => {
      finish(() => rejectPromise(new Error(`sandboxed execution failed: ${err.message}`)));
    });
    child.on("close", (code, signal) => {
      const stdout = Buffer.concat(outChunks).toString("utf8");
      const stderr = Buffer.concat(errChunks).toString("utf8");
      try {
        const parsed = parseMarkerLine(stdout, marker);
        if (parsed !== undefined) {
          finish(() => resolvePromise(parsed as T));
          return;
        }
      } catch (e) {
        finish(() => rejectPromise(e instanceof Error ? e : new Error(String(e))));
        return;
      }
      finish(() =>
        rejectPromise(
          new Error(`sandboxed execution exited (${code ?? signal}) without result: ${stderr.trim()}`),
        ),
      );
    });

    child.stdin.on("error", () => {});
    child.stdin.end(input, "utf8");
  });
}
