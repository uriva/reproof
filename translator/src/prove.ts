// Shared proving core: classify a (before, after, entry) triple as
// proven | refuted | inconclusive | unsupported. Used by both the
// single-pair CLI and the CI policy checker (`reproof check`).
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { findCounterexample, type Counterexample } from "./counterexample.js";
import { checkUntypedCallers, formatUntypedCallerRefutation } from "./export-check.js";
import { isPythonPath } from "./frontend.js";
import { erasedPyAstEqual } from "./frontends/python/py-ast.js";
import { fuzzPythonSourcePairSync } from "./frontends/python/py-fuzz.js";
import { pythonSourceHasRaise, translatePythonSource } from "./frontends/python/py-translate.js";
import { buildLeanFile, proofCandidates, runLean, type ParamBound } from "./proof.js";
import type { VirtualFileReader } from "./resolve-types.js";
import { TranslateError, leanTypeCode, sameLeanType, sourceHasTryOrThrow, translateSource, type LeanType, type TranslatedUnit } from "./translate.js";

export type Verdict = "proven" | "refuted" | "inconclusive" | "unsupported";

export interface ProveResult {
  verdict: Verdict;
  /** Human-readable explanation (counterexample, signature change, error, ...). */
  detail: string;
  proofMethod?: "lean" | "type-erasure";
  proofBody?: string;
  attempt?: number;
  totalAttempts?: number;
  axioms?: string[];
  customAxioms?: string[];
  beforeTranslateError?: string;
  afterTranslateError?: string;
  counterexample?: Counterexample | null;
  oldUnit?: TranslatedUnit;
  newUnit?: TranslatedUnit;
}

export interface ProveOptions {
  timeoutMs: number;
  leanCwd: string;
  /** If set, (over)write each attempt's Lean file here. Otherwise a temp file is used. */
  outFile?: string;
  counterexample: boolean;
  /** Optional entry name in `afterText` when checking a renamed function. */
  afterEntry?: string;
  /** Bounded-domain hypotheses by before-file parameter name, e.g.
   *  { day: { lo: 1, hi: 31 } } proves ∀ day, 1 ≤ day ≤ 31 → old = new. */
  bounds?: Record<string, { lo: number; hi: number }>;
  /** Optional virtual file readers for before/after git revisions (e.g. `reproof diff`). */
  beforeReadFile?: VirtualFileReader;
  afterReadFile?: VirtualFileReader;
  /** Set to false when imported local dependencies changed so an unchanged entry
   *  file cannot falsely pass via type-erasure. Defaults to true. */
  allowTypeErasure?: boolean;
  /** Set to true when comparing an unexported helper across two distinct files
   *  (e.g. local helper moved to an imported module) so whole-file export-surface
   *  diffing between unrelated files is skipped and relative imports stay scoped. */
  skipExportCheck?: boolean;
  onStart?: (info: { totalAttempts: number; oldLeanName: string; newLeanName: string }) => void;
  onAttemptFailed?: (info: { attempt: number; totalAttempts: number; proofBody: string }) => void;
}

export function findLeanCwd(start: string): string {
  const searchUp = (from: string): string | null => {
    let dir = resolve(from);
    for (;;) {
      if (existsSync(join(dir, "lean-toolchain")) || existsSync(join(dir, "lakefile.lean"))) return dir;
      const parent = dirname(dir);
      if (parent === dir) return null;
      dir = parent;
    }
  };
  return searchUp(start) ?? searchUp(dirname(fileURLToPath(import.meta.url))) ?? resolve(start);
}

/** True when `before` and `after` transpile to identical parsed JavaScript ASTs and
 *  grammar-lexed leaf tokens (after TypeScript type & comment erasure), proving zero
 *  runtime semantic change without losing regex/template whitespace or ASI structure. */
export function erasedJsTokensEqual(
  beforeText: string,
  afterText: string,
  beforeName = "before.ts",
  afterName = "after.ts",
): boolean {
  const compilerOptions: ts.CompilerOptions = {
    target: ts.ScriptTarget.ESNext,
    module: ts.ModuleKind.ESNext,
    removeComments: true,
    verbatimModuleSyntax: false,
  };
  const jsA = ts.transpileModule(beforeText, { fileName: beforeName, compilerOptions }).outputText;
  const jsB = ts.transpileModule(afterText, { fileName: afterName, compilerOptions }).outputText;
  const parseAndSerialize = (js: string, origName: string): string[] | null => {
    const isJsx = /\.[cm]?[jt]sx$/i.test(origName);
    const jsName = origName.replace(/\.[cm]?tsx?$/i, isJsx ? ".jsx" : ".js");
    const sf = ts.createSourceFile(
      jsName,
      js,
      ts.ScriptTarget.ESNext,
      true,
      isJsx ? ts.ScriptKind.JSX : ts.ScriptKind.JS,
    );
    const parseDiags = (sf as unknown as { parseDiagnostics?: unknown[] }).parseDiagnostics;
    if (parseDiags && parseDiags.length > 0) return null;
    const out: string[] = [];
    const walk = (node: ts.Node): void => {
      if (node.kind === ts.SyntaxKind.EndOfFileToken) return;
      const children = node.getChildren(sf);
      if (children.length === 0) {
        out.push(`T:${node.kind}:${node.getText(sf)}`);
        return;
      }
      out.push(`(${node.kind}`);
      for (const ch of children) walk(ch);
      out.push(")");
    };
    walk(sf);
    return out;
  };
  const tokA = parseAndSerialize(jsA, beforeName);
  const tokB = parseAndSerialize(jsB, afterName);
  if (!tokA || !tokB || tokA.length !== tokB.length) return false;
  for (let i = 0; i < tokA.length; i++) {
    if (tokA[i] !== tokB[i]) return false;
  }
  return true;
}

const MODULE_SENSITIVE_IDS = new Set([
  "eval",
  "require",
  "module",
  "exports",
  "__dirname",
  "__filename",
]);

function isModuleOrStrict(sf: ts.SourceFile): boolean {
  for (const stmt of sf.statements) {
    if (
      ts.isImportDeclaration(stmt) ||
      ts.isExportDeclaration(stmt) ||
      ts.isExportAssignment(stmt) ||
      ts.isImportEqualsDeclaration(stmt)
    ) {
      return true;
    }
    if (ts.canHaveModifiers(stmt) && ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword)) {
      return true;
    }
  }
  for (const stmt of sf.statements) {
    if (ts.isExpressionStatement(stmt) && ts.isStringLiteral(stmt.expression)) {
      if (stmt.expression.text === "use strict") return true;
    } else {
      break;
    }
  }
  return false;
}

/** Count runtime module-scope declarations per bound name (body-less function overload
 *  signatures register the name with 0 extra declarations). Any name whose count != 1 is
 *  ambiguous (declaration merging, duplicate `var`, overload + namespace, ...). */
function collectModuleScopeNameCounts(sf: ts.SourceFile): Map<string, number> {
  const counts = new Map<string, number>();
  const names = { add: (n: string, k = 1): void => void counts.set(n, (counts.get(n) ?? 0) + k) };
  const addBinding = (b: ts.BindingName): void => {
    if (ts.isIdentifier(b)) names.add(b.text);
    else if (ts.isObjectBindingPattern(b)) {
      for (const el of b.elements) addBinding(el.name);
    } else if (ts.isArrayBindingPattern(b)) {
      for (const el of b.elements) {
        if (ts.isBindingElement(el)) addBinding(el.name);
      }
    }
  };
  // Collect top-level declarations plus any function/module-hoisted `var` (or annex-B
  // block `function`) bindings inside top-level blocks/control-flow (without descending
  // into functions/classes).
  const collectHoistedVars = (node: ts.Node): void => {
    if (ts.isFunctionDeclaration(node)) {
      if (node.name) names.add(node.name.text, node.body ? 1 : 0);
      return;
    }
    if (
      ts.isFunctionLike(node) ||
      ts.isClassDeclaration(node) ||
      ts.isClassExpression(node) ||
      ts.isClassStaticBlockDeclaration(node) ||
      ts.isModuleDeclaration(node)
    ) {
      return;
    }
    if (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.BlockScoped) === 0) {
      for (const d of node.declarations) addBinding(d.name);
    }
    ts.forEachChild(node, collectHoistedVars);
  };
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name) names.add(stmt.name.text, stmt.body ? 1 : 0);
    else if (ts.isClassDeclaration(stmt) && stmt.name) names.add(stmt.name.text);
    else if (ts.isEnumDeclaration(stmt)) names.add(stmt.name.text);
    else if (ts.isModuleDeclaration(stmt) && ts.isIdentifier(stmt.name)) names.add(stmt.name.text);
    else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) addBinding(d.name);
    } else if (ts.isImportDeclaration(stmt) && stmt.importClause && !stmt.importClause.isTypeOnly) {
      if (stmt.importClause.name) names.add(stmt.importClause.name.text);
      const nb = stmt.importClause.namedBindings;
      if (nb && ts.isNamespaceImport(nb)) names.add(nb.name.text);
      else if (nb && ts.isNamedImports(nb)) {
        for (const el of nb.elements) {
          if (!el.isTypeOnly) names.add(el.name.text);
        }
      }
    } else if (ts.isImportEqualsDeclaration(stmt) && !stmt.isTypeOnly) {
      names.add(stmt.name.text);
    } else {
      collectHoistedVars(stmt);
    }
  }
  return counts;
}

/** Conservatively detect whether `name` is ever the target of an assignment, update, or
 *  destructuring/for-in/of assignment ANYWHERE in `sf` (regardless of lexical scope). */
function fileMayReassignName(sf: ts.SourceFile, name: string): boolean {
  const lhsMentions = (e: ts.Node): boolean => {
    if (ts.isIdentifier(e)) return e.text === name;
    if (
      ts.isParenthesizedExpression(e) ||
      ts.isAsExpression(e) ||
      ts.isSatisfiesExpression(e) ||
      ts.isNonNullExpression(e) ||
      ts.isTypeAssertionExpression(e)
    ) {
      return lhsMentions(e.expression);
    }
    if (ts.isArrayLiteralExpression(e)) return e.elements.some(lhsMentions);
    if (ts.isSpreadElement(e) || ts.isSpreadAssignment(e)) return lhsMentions(e.expression);
    if (ts.isObjectLiteralExpression(e)) {
      return e.properties.some((p) => {
        if (ts.isShorthandPropertyAssignment(p)) return p.name.text === name;
        if (ts.isPropertyAssignment(p)) return lhsMentions(p.initializer);
        if (ts.isSpreadAssignment(p)) return lhsMentions(p.expression);
        return false;
      });
    }
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken) return lhsMentions(e.left);
    return false;
  };
  let hit = false;
  const unwrapParens = (e: ts.Expression): ts.Expression => {
    let cur = e;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    return cur;
  };
  const walk = (n: ts.Node): void => {
    if (hit) return;
    if (ts.isWithStatement(n)) {
      hit = true;
      return;
    }
    if (ts.isCallExpression(n)) {
      const callee = unwrapParens(n.expression);
      if (ts.isIdentifier(callee) && callee.text === "eval") {
        hit = true;
        return;
      }
    }
    if (
      ts.isBinaryExpression(n) &&
      n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      n.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
      lhsMentions(n.left)
    ) {
      hit = true;
      return;
    }
    if (
      (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) &&
      (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) &&
      lhsMentions(n.operand)
    ) {
      hit = true;
      return;
    }
    if (
      (ts.isForInStatement(n) || ts.isForOfStatement(n)) &&
      !ts.isVariableDeclarationList(n.initializer) &&
      lhsMentions(n.initializer)
    ) {
      hit = true;
      return;
    }
    ts.forEachChild(n, walk);
  };
  walk(sf);
  return hit;
}

function findTopLevelCallableDecl(
  sf: ts.SourceFile,
  name: string,
): { node: ts.Node; strippedText: string } | undefined {
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name?.text === name && stmt.body) {
      const raw = stmt.getText(sf).replace(/^\s*export\s+(?:default\s+)?/, "");
      return { node: stmt, strippedText: raw };
    }
    if (ts.isVariableStatement(stmt) && (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0) {
      for (const decl of stmt.declarationList.declarations) {
        if (
          ts.isIdentifier(decl.name) &&
          decl.name.text === name &&
          decl.initializer &&
          (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))
        ) {
          return { node: decl, strippedText: `const ${decl.getText(sf)};` };
        }
      }
    }
  }
  return undefined;
}

function nodeUsesModuleOrThisSyntax(root: ts.Node): boolean {
  let bad = false;
  const walk = (n: ts.Node): void => {
    if (bad) return;
    if (
      n.kind === ts.SyntaxKind.ThisKeyword ||
      n.kind === ts.SyntaxKind.SuperKeyword ||
      n.kind === ts.SyntaxKind.ImportKeyword ||
      ts.isMetaProperty(n) ||
      ts.isDecorator(n) ||
      ts.isWithStatement(n) ||
      ts.isJsxElement(n) ||
      ts.isJsxSelfClosingElement(n) ||
      ts.isJsxFragment(n)
    ) {
      bad = true;
      return;
    }
    ts.forEachChild(n, walk);
  };
  walk(root);
  return bad;
}

/** Block-accurate lexical free-reference walker: invokes `onFree` for every value-position
 *  identifier in `names` that is NOT bound in an enclosing lexical scope (inside `root`) at
 *  the exact point of reference (handling left-to-right parameter defaults, block-scoped
 *  `let`/`const`, and body-hoisted `var`/`function` without leaking inner block bindings into
 *  earlier statements or parameter initializers). A top-level function declaration's own name
 *  is NOT bound inside its body (it lives in the enclosing module scope). Returns true iff
 *  `onFree` rejected some reference. */
function forEachFreeRef(
  root: ts.Node,
  names: ReadonlySet<string>,
  onFree: (id: ts.Identifier) => boolean,
): boolean {
  const scopes: Set<string>[] = [];
  let found = false;

  const isBound = (name: string): boolean => {
    for (let i = scopes.length - 1; i >= 0; i--) {
      if (scopes[i]!.has(name)) return true;
    }
    return false;
  };

  const bindPattern = (b: ts.BindingName, scope: Set<string>): void => {
    if (ts.isIdentifier(b)) {
      scope.add(b.text);
    } else if (ts.isObjectBindingPattern(b)) {
      for (const el of b.elements) {
        if (el.propertyName && ts.isComputedPropertyName(el.propertyName)) {
          walk(el.propertyName.expression);
        }
        if (el.initializer) walk(el.initializer);
        bindPattern(el.name, scope);
      }
    } else if (ts.isArrayBindingPattern(b)) {
      for (const el of b.elements) {
        if (ts.isBindingElement(el)) {
          if (el.initializer) walk(el.initializer);
          bindPattern(el.name, scope);
        }
      }
    }
  };

  // Collect function-body hoisted `var` bindings (recursing through nested blocks,
  // but NOT into nested functions/classes). Direct block-level `function` declarations
  // are hoisted only into their own immediate block (strict-mode semantics).
  const collectFunctionBodyHoistedVars = (node: ts.Node, fnScope: Set<string>): void => {
    if (
      ts.isFunctionLike(node) ||
      ts.isClassDeclaration(node) ||
      ts.isClassExpression(node) ||
      ts.isClassStaticBlockDeclaration(node) ||
      ts.isModuleDeclaration(node)
    ) {
      return;
    }
    if (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.BlockScoped) === 0) {
      for (const d of node.declarations) {
        const addOnlyNames = (b: ts.BindingName): void => {
          if (ts.isIdentifier(b)) fnScope.add(b.text);
          else if (ts.isObjectBindingPattern(b)) for (const el of b.elements) addOnlyNames(el.name);
          else if (ts.isArrayBindingPattern(b)) {
            for (const el of b.elements) if (ts.isBindingElement(el)) addOnlyNames(el.name);
          }
        };
        addOnlyNames(d.name);
      }
    }
    ts.forEachChild(node, (c) => collectFunctionBodyHoistedVars(c, fnScope));
  };

  const hoistDirectBlockFunctions = (stmts: readonly ts.Statement[], scope: Set<string>): void => {
    for (const st of stmts) {
      if (ts.isFunctionDeclaration(st) && st.name) scope.add(st.name.text);
    }
  };

  const walkFunctionLike = (
    fn: ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration | ts.GetAccessorDeclaration | ts.SetAccessorDeclaration | ts.ConstructorDeclaration,
  ): void => {
    const paramScope = new Set<string>();
    // Only a named function EXPRESSION binds its own name in its inner scope; declaration
    // names are bound in the enclosing scope (hoisted via `hoistDirectBlockFunctions`).
    if (ts.isFunctionExpression(fn) && fn.name) {
      paramScope.add(fn.name.text);
    }
    scopes.push(paramScope);
    try {
      for (const p of fn.parameters) {
        if (p.initializer) walk(p.initializer);
        bindPattern(p.name, paramScope);
      }
      if (fn.body) {
        const bodyScope = new Set<string>();
        collectFunctionBodyHoistedVars(fn.body, bodyScope);
        if (ts.isBlock(fn.body)) hoistDirectBlockFunctions(fn.body.statements, bodyScope);
        scopes.push(bodyScope);
        try {
          if (ts.isBlock(fn.body)) {
            for (const st of fn.body.statements) walk(st);
          } else {
            walk(fn.body);
          }
        } finally {
          scopes.pop();
        }
      }
    } finally {
      scopes.pop();
    }
  };

  const walkVarList = (list: ts.VariableDeclarationList, targetScope: Set<string>): void => {
    const isBlockScoped = (list.flags & ts.NodeFlags.BlockScoped) !== 0;
    for (const d of list.declarations) {
      if (d.initializer) walk(d.initializer);
      if (isBlockScoped) bindPattern(d.name, targetScope);
      else {
        // Still walk computed keys / default initializers in destructuring patterns for `var`.
        bindPattern(d.name, targetScope);
      }
    }
  };

  const walk = (n: ts.Node): void => {
    if (found) return;
    // `ExpressionWithTypeArguments` is BOTH a type node and (in heritage clauses / TS
    // instantiation expressions `f<T>`) a runtime reference: always walk its expression.
    if (ts.isExpressionWithTypeArguments(n)) {
      walk(n.expression);
      return;
    }
    if (ts.isDecorator(n)) {
      found = true;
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
      if (names.has(n.text) && !isBound(n.text) && !onFree(n)) found = true;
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
      walk(n.name);
      if (n.objectAssignmentInitializer) walk(n.objectAssignmentInitializer);
      return;
    }
    if (ts.isLabeledStatement(n)) {
      walk(n.statement);
      return;
    }
    if (ts.isBreakOrContinueStatement(n)) {
      return;
    }
    if (
      ts.isFunctionDeclaration(n) ||
      ts.isFunctionExpression(n) ||
      ts.isArrowFunction(n) ||
      ts.isMethodDeclaration(n) ||
      ts.isGetAccessorDeclaration(n) ||
      ts.isSetAccessorDeclaration(n) ||
      ts.isConstructorDeclaration(n)
    ) {
      if (
        (ts.isMethodDeclaration(n) || ts.isGetAccessorDeclaration(n) || ts.isSetAccessorDeclaration(n)) &&
        ts.isComputedPropertyName(n.name)
      ) {
        walk(n.name.expression);
      }
      walkFunctionLike(n);
      return;
    }
    if (ts.isBlock(n)) {
      const blockScope = new Set<string>();
      hoistDirectBlockFunctions(n.statements, blockScope);
      scopes.push(blockScope);
      try {
        for (const st of n.statements) walk(st);
      } finally {
        scopes.pop();
      }
      return;
    }
    if (ts.isCaseBlock(n)) {
      const blockScope = new Set<string>();
      for (const cl of n.clauses) hoistDirectBlockFunctions(cl.statements, blockScope);
      scopes.push(blockScope);
      try {
        for (const cl of n.clauses) {
          if (ts.isCaseClause(cl)) walk(cl.expression);
          for (const st of cl.statements) walk(st);
        }
      } finally {
        scopes.pop();
      }
      return;
    }
    if (ts.isVariableStatement(n)) {
      const curScope = scopes[scopes.length - 1] ?? new Set<string>();
      walkVarList(n.declarationList, curScope);
      return;
    }
    if (ts.isForStatement(n)) {
      const loopScope = new Set<string>();
      scopes.push(loopScope);
      try {
        if (n.initializer) {
          if (ts.isVariableDeclarationList(n.initializer)) walkVarList(n.initializer, loopScope);
          else walk(n.initializer);
        }
        if (n.condition) walk(n.condition);
        if (n.incrementor) walk(n.incrementor);
        walk(n.statement);
      } finally {
        scopes.pop();
      }
      return;
    }
    if (ts.isForInStatement(n) || ts.isForOfStatement(n)) {
      const loopScope = new Set<string>();
      scopes.push(loopScope);
      try {
        walk(n.expression);
        if (ts.isVariableDeclarationList(n.initializer)) walkVarList(n.initializer, loopScope);
        else walk(n.initializer);
        walk(n.statement);
      } finally {
        scopes.pop();
      }
      return;
    }
    if (ts.isCatchClause(n)) {
      const catchScope = new Set<string>();
      scopes.push(catchScope);
      try {
        if (n.variableDeclaration) bindPattern(n.variableDeclaration.name, catchScope);
        walk(n.block);
      } finally {
        scopes.pop();
      }
      return;
    }
    if (ts.isClassDeclaration(n) || ts.isClassExpression(n)) {
      const curScope = scopes[scopes.length - 1];
      if (ts.isClassDeclaration(n) && n.name && curScope) curScope.add(n.name.text);
      const clsScope = new Set<string>();
      if (n.name) clsScope.add(n.name.text);
      scopes.push(clsScope);
      try {
        if (n.heritageClauses) {
          for (const hc of n.heritageClauses) {
            if (hc.token === ts.SyntaxKind.ExtendsKeyword) {
              for (const t of hc.types) walk(t.expression);
            }
          }
        }
        for (const m of n.members) {
          if (ts.isPropertyDeclaration(m)) {
            if (ts.isComputedPropertyName(m.name)) walk(m.name.expression);
            if (m.initializer) walk(m.initializer);
          } else {
            walk(m);
          }
        }
      } finally {
        scopes.pop();
      }
      return;
    }
    if (ts.isVariableDeclaration(n) && n.initializer) {
      walk(n.initializer);
      return;
    }
    ts.forEachChild(n, walk);
  };

  walk(root);
  return found;
}

/** Type-erase a whole TS module to plain ES2022 JavaScript (decorators, enums, namespaces,
 *  parameter properties lowered; type arguments of instantiation expressions, type-only
 *  imports, and all type positions removed) and parse it, so lexical scope analysis runs on
 *  exactly the runtime syntax that executes. */
function parseErasedJs(text: string, fileName: string): ts.SourceFile {
  const { outputText } = ts.transpileModule(text, {
    fileName,
    compilerOptions: {
      target: ts.ScriptTarget.ES2022,
      module: ts.ModuleKind.ESNext,
      removeComments: true,
      verbatimModuleSyntax: false,
      useDefineForClassFields: true,
    },
  });
  return ts.createSourceFile(
    fileName.replace(/\.[cm]?tsx?$/i, ".js"),
    outputText,
    ts.ScriptTarget.Latest,
    true,
    ts.ScriptKind.JS,
  );
}

/** Soundly verify that a top-level function/const-function moved verbatim across two
 *  files has identical type-erased JavaScript tokens and that its free module-scope
 *  references form a closed, verbatim-identical call graph: every free reference to a
 *  module-scope binding (including itself) must be a direct call `g(...)` of a top-level
 *  function/const-function `g` that is declared exactly once and never reassigned in BOTH
 *  files, has identical erased tokens in both files, and recursively satisfies the same
 *  condition. Module-sensitive syntax (`import.meta`, `import()`, `eval`, `this`, `with`,
 *  `require`, `module`, ...) is rejected outright. */
function isSelfContainedVerbatimMove(
  beforeText: string,
  beforeName: string,
  beforeEntry: string,
  afterText: string,
  afterName: string,
  afterEntry: string,
): boolean {
  if (beforeEntry !== afterEntry) return false;
  const bTsSf = ts.createSourceFile(beforeName, beforeText, ts.ScriptTarget.Latest, true);
  const aTsSf = ts.createSourceFile(afterName, afterText, ts.ScriptTarget.Latest, true);
  if (isModuleOrStrict(bTsSf) !== isModuleOrStrict(aTsSf)) return false;
  // All scope analysis below runs on the type-erased runtime JavaScript.
  const bSf = parseErasedJs(beforeText, beforeName);
  const aSf = parseErasedJs(afterText, afterName);

  const bCounts = collectModuleScopeNameCounts(bSf);
  const aCounts = collectModuleScopeNameCounts(aSf);
  const bTsCounts = collectModuleScopeNameCounts(bTsSf);
  const aTsCounts = collectModuleScopeNameCounts(aTsSf);
  const moduleNames = new Set<string>([
    ...MODULE_SENSITIVE_IDS,
    ...bCounts.keys(),
    ...aCounts.keys(),
    ...bTsCounts.keys(),
    ...aTsCounts.keys(),
  ]);

  const verified = new Set<string>();
  const worklist: string[] = [beforeEntry];
  while (worklist.length > 0) {
    const name = worklist.pop()!;
    if (verified.has(name)) continue;
    verified.add(name);
    if (MODULE_SENSITIVE_IDS.has(name)) return false;
    if (
      bCounts.get(name) !== 1 ||
      aCounts.get(name) !== 1 ||
      bTsCounts.get(name) !== 1 ||
      aTsCounts.get(name) !== 1
    ) {
      return false;
    }
    const bDecl = findTopLevelCallableDecl(bSf, name);
    const aDecl = findTopLevelCallableDecl(aSf, name);
    if (!bDecl || !aDecl) return false;
    // Belt and braces: also reject decorators / module syntax in the original TS declarations.
    const bTsDecl = findTopLevelCallableDecl(bTsSf, name);
    const aTsDecl = findTopLevelCallableDecl(aTsSf, name);
    if (!bTsDecl || !aTsDecl) return false;
    if (nodeUsesModuleOrThisSyntax(bTsDecl.node) || nodeUsesModuleOrThisSyntax(aTsDecl.node)) return false;
    if (fileMayReassignName(bSf, name) || fileMayReassignName(aSf, name)) return false;
    if (nodeUsesModuleOrThisSyntax(bDecl.node) || nodeUsesModuleOrThisSyntax(aDecl.node)) return false;
    if (!erasedJsTokensEqual(bDecl.strippedText, aDecl.strippedText, beforeName, afterName)) return false;

    const onFree = (id: ts.Identifier): boolean => {
      if (MODULE_SENSITIVE_IDS.has(id.text)) return false;
      const parent = id.parent;
      if (!parent || !ts.isCallExpression(parent) || parent.expression !== id) return false;
      if (!verified.has(id.text)) worklist.push(id.text);
      return true;
    };
    if (forEachFreeRef(bDecl.node, moduleNames, onFree)) return false;
    if (forEachFreeRef(aDecl.node, moduleNames, onFree)) return false;
  }
  return true;
}

export function provePair(
  beforeText: string,
  afterText: string,
  beforeName: string,
  afterName: string,
  entry: string,
  opts: ProveOptions,
): ProveResult {
  const isPython = isPythonPath(beforeName) || isPythonPath(afterName);

  if (!isPython && !opts.skipExportCheck) {
    const untypedHits = checkUntypedCallers(beforeText, afterText, beforeName, afterName);
    if (untypedHits.length > 0) {
      return {
        verdict: "refuted",
        detail: formatUntypedCallerRefutation(untypedHits),
      };
    }
  }

  const afterEntry = opts.afterEntry ?? entry;
  let oldUnit: TranslatedUnit | undefined;
  let newUnit: TranslatedUnit | undefined;
  let beforeTranslateError: string | undefined;
  let afterTranslateError: string | undefined;

  if (isPython) {
    const enableExceptions =
      pythonSourceHasRaise(beforeText, entry) || pythonSourceHasRaise(afterText, afterEntry);
    try {
      oldUnit = translatePythonSource(beforeText, beforeName, "old_", entry, { enableExceptions });
    } catch (e) {
      if (e instanceof TranslateError) beforeTranslateError = e.message;
      else throw e;
    }
    try {
      newUnit = translatePythonSource(afterText, afterName, "new_", afterEntry, { enableExceptions });
    } catch (e) {
      if (e instanceof TranslateError) afterTranslateError = e.message;
      else throw e;
    }
  } else {
    const beforeDir = dirname(resolve(beforeName));
    const afterDir = dirname(resolve(afterName));
    const beforeResolveDirs = opts.skipExportCheck ? [beforeDir] : [beforeDir, afterDir];
    const afterResolveDirs = opts.skipExportCheck ? [afterDir] : [afterDir, beforeDir];
    const enableExceptions =
      sourceHasTryOrThrow(beforeText, beforeName, entry, beforeResolveDirs, opts.beforeReadFile) ||
      sourceHasTryOrThrow(afterText, afterName, afterEntry, afterResolveDirs, opts.afterReadFile);
    const beforeTranslateOpts = {
      ...(enableExceptions ? { enableExceptions: true } : {}),
      ...(opts.beforeReadFile ? { readFile: opts.beforeReadFile } : {}),
    };
    const afterTranslateOpts = {
      ...(enableExceptions ? { enableExceptions: true } : {}),
      ...(opts.afterReadFile ? { readFile: opts.afterReadFile } : {}),
    };
    try {
      oldUnit = translateSource(beforeText, beforeName, "old_", entry, beforeResolveDirs, beforeTranslateOpts);
    } catch (e) {
      if (e instanceof TranslateError) beforeTranslateError = e.message;
      else throw e;
    }
    try {
      newUnit = translateSource(afterText, afterName, "new_", afterEntry, afterResolveDirs, afterTranslateOpts);
    } catch (e) {
      if (e instanceof TranslateError) afterTranslateError = e.message;
      else throw e;
    }
  }
  if (!oldUnit || !newUnit) {
    if (isPython) {
      if (opts.allowTypeErasure !== false && afterEntry === entry && erasedPyAstEqual(beforeText, afterText)) {
        return {
          verdict: "proven",
          proofMethod: "type-erasure",
          detail: "type-erasure: identical Python AST after stripping type annotations and docstrings",
          proofBody: "type-erasure (identical Python AST)",
          axioms: [],
          customAxioms: [],
        };
      }
      const detail = beforeTranslateError ?? afterTranslateError ?? "Python translation failed";
      return {
        verdict: "unsupported",
        detail,
        beforeTranslateError,
        afterTranslateError,
      };
    }
    if (opts.allowTypeErasure !== false && afterEntry === entry && erasedJsTokensEqual(beforeText, afterText, beforeName, afterName)) {
      return {
        verdict: "proven",
        proofMethod: "type-erasure",
        detail: "type-erasure: identical emitted JavaScript (0 runtime tokens changed)",
        proofBody: "type-erasure (identical JS)",
        axioms: [],
        customAxioms: [],
      };
    }
    if (
      opts.skipExportCheck &&
      isSelfContainedVerbatimMove(beforeText, beforeName, entry, afterText, afterName, afterEntry)
    ) {
      return {
        verdict: "proven",
        proofMethod: "type-erasure",
        detail: "verbatim cross-file move: identical erased JavaScript with zero free module bindings",
        proofBody: "verbatim cross-file move (identical JS, 0 free module refs)",
        axioms: [],
        customAxioms: [],
      };
    }
    const detail = beforeTranslateError ?? afterTranslateError ?? "translation failed";
    return {
      verdict: "unsupported",
      detail,
      beforeTranslateError,
      afterTranslateError,
    };
  }

  const o = oldUnit.entry;
  const n = newUnit.entry;
  const sigOf = (params: { type: LeanType }[], ret: LeanType) => `(${params.map((p) => leanTypeCode(p.type)).join(", ")}) => ${leanTypeCode(ret)}`;
  const isWorldOpaque = (t: LeanType): boolean => typeof t !== "string" && t.kind === "opaque" && t.name === "TsWorld";
  const unwrapWorldRet = (t: LeanType): LeanType =>
    typeof t !== "string" && t.kind === "prod" && isWorldOpaque(t.fst) ? t.snd : t;
  const stripWorldParam = <T extends { leanName: string; type: LeanType }>(ps: T[]): T[] =>
    ps.filter((p) => !(p.leanName === "tsWorld_st" && isWorldOpaque(p.type)));
  const oUserParams = stripWorldParam(o.params);
  const nUserParams = stripWorldParam(n.params);
  const oUserRet = unwrapWorldRet(o.returnType);
  const nUserRet = unwrapWorldRet(n.returnType);
  if (
    oUserParams.length !== nUserParams.length ||
    oUserParams.some((p, i) => !sameLeanType(p.type, nUserParams[i]!.type)) ||
    !sameLeanType(oUserRet, nUserRet)
  ) {
    return {
      verdict: "refuted",
      detail:
        `the signature of '${entry}' changed\n  before: ${sigOf(oUserParams, oUserRet)}\n  after:  ${sigOf(nUserParams, nUserRet)}`,
      oldUnit,
      newUnit,
    };
  }

  const oAbs = o.abstractParams ?? [];
  const nAbs = n.abstractParams ?? [];
  const isRelaxedAbstract = (p: { leanName: string }): boolean =>
    p.leanName.startsWith("tsImplSort_") ||
    p.leanName === "tsNumberIsFinite" ||
    p.leanName === "tsNumberIsInteger";
  const oStrictAbs = oAbs.filter((p) => !isRelaxedAbstract(p));
  const nStrictAbs = nAbs.filter((p) => !isRelaxedAbstract(p));
  const sameAbstracts =
    oStrictAbs.length === nStrictAbs.length &&
    oStrictAbs.every((p, i) => p.leanName === nStrictAbs[i]!.leanName && sameLeanType(p.type, nStrictAbs[i]!.type)) &&
    oAbs
      .filter(isRelaxedAbstract)
      .every((p) => {
        const m = nAbs.find((q) => q.leanName === p.leanName);
        return !m || sameLeanType(p.type, m.type);
      });
  const sameWorldShape =
    o.params.length === n.params.length &&
    o.params.every((p, i) => sameLeanType(p.type, n.params[i]!.type)) &&
    sameLeanType(o.returnType, n.returnType);
  if (!sameAbstracts || !sameWorldShape) {
    const oNames = oAbs.map((p) => p.leanName).join(", ") || "none";
    const nNames = nAbs.map((p) => p.leanName).join(", ") || "none";
    return {
      verdict: "unsupported",
      detail:
        `opaque/world-threaded assumptions differ between before (${oNames}) and after (${nNames}); cannot soundly prove equivalence`,
      oldUnit,
      newUnit,
    };
  }

  const bounds: ParamBound[] = [];
  if (opts.bounds) {
    for (const [tsName, b] of Object.entries(opts.bounds)) {
      const p = o.params.find((pp) => pp.tsName === tsName);
      if (!p) {
        return { verdict: "unsupported", detail: `--bound refers to unknown entry parameter '${tsName}' (before-file params: ${o.params.map((pp) => pp.tsName).join(", ") || "none"})`, oldUnit, newUnit };
      }
      if (p.type !== "Int") {
        return { verdict: "unsupported", detail: `--bound parameter '${tsName}' must be a number parameter`, oldUnit, newUnit };
      }
      if (!Number.isInteger(b.lo) || !Number.isInteger(b.hi) || b.lo > b.hi) {
        return { verdict: "unsupported", detail: `--bound for '${tsName}' must be an integer range LO..HI with LO ≤ HI`, oldUnit, newUnit };
      }
      if (b.hi - b.lo > 4096) {
        return { verdict: "unsupported", detail: `--bound range for '${tsName}' is too large (max span 4096)`, oldUnit, newUnit };
      }
      bounds.push({ leanName: p.leanName, lo: b.lo, hi: b.hi });
    }
  }

  const candidates = proofCandidates(oldUnit, newUnit, bounds);

  // Fast pre-Lean refutation for unbounded Python functions (~40ms vs trying ~20 doomed Lean tactics).
  if (isPython && opts.counterexample && bounds.length === 0) {
    const pyFuzz = fuzzPythonSourcePairSync(beforeText, afterText, entry, 1500, afterEntry);
    if (!pyFuzz.ok && pyFuzz.discrepancy) {
      const d = pyFuzz.discrepancy;
      return {
        verdict: "refuted",
        detail: `counterexample found: ${d.label}: before = ${d.before}, after = ${d.after}`,
        totalAttempts: candidates.length,
        oldUnit,
        newUnit,
      };
    }
  }

  opts.onStart?.({ totalAttempts: candidates.length, oldLeanName: o.leanName, newLeanName: n.leanName });

  const tmpDir = opts.outFile ? undefined : mkdtempSync(join(tmpdir(), "reproof-"));
  const leanFile = opts.outFile ?? join(tmpDir!, "Proof.lean");
  try {
    for (const [i, proofBody] of candidates.entries()) {
      mkdirSync(dirname(leanFile), { recursive: true });
      writeFileSync(leanFile, buildLeanFile(oldUnit, newUnit, proofBody, bounds));
      const run = runLean(leanFile, opts.leanCwd, opts.timeoutMs);
      if (run.ok) {
        return {
          verdict: "proven",
          proofMethod: "lean",
          detail: `∀ ${o.params.map((p) => `(${p.leanName} : ${leanTypeCode(p.type)})`).join(" ") || "(no arguments)"}${bounds.map((b) => `, ${b.lo} ≤ ${b.leanName} ≤ ${b.hi}`).join("")}, ${o.leanName} = ${n.leanName}`,
          proofBody,
          attempt: i + 1,
          totalAttempts: candidates.length,
          axioms: run.axioms,
          customAxioms: run.customAxioms,
          oldUnit,
          newUnit,
        };
      }
      opts.onAttemptFailed?.({ attempt: i + 1, totalAttempts: candidates.length, proofBody });
    }
  } finally {
    if (tmpDir) rmSync(tmpDir, { recursive: true, force: true });
  }

  if (opts.counterexample) {
    if (isPython) {
      const pyFuzz = fuzzPythonSourcePairSync(beforeText, afterText, entry, 1500, afterEntry);
      if (!pyFuzz.ok && pyFuzz.discrepancy) {
        const d = pyFuzz.discrepancy;
        return {
          verdict: "refuted",
          detail: `counterexample found: ${d.label}: before = ${d.before}, after = ${d.after}`,
          totalAttempts: candidates.length,
          oldUnit,
          newUnit,
        };
      }
    } else {
      try {
        const cx = findCounterexample(
          beforeText, afterText, beforeName, afterName,
          oldUnit.functions.map((f) => f.tsName),
          newUnit.functions.map((f) => f.tsName),
          entry, o.params, undefined,
          o.params.map((p) => opts.bounds?.[p.tsName]),
          afterEntry,
          opts.beforeReadFile,
          opts.afterReadFile,
        );
        if (cx) {
          return { verdict: "refuted", detail: "counterexample found", counterexample: cx, totalAttempts: candidates.length, oldUnit, newUnit };
        }
      } catch {
        // Evaluation failed (e.g. the JS throws): fall through to inconclusive.
      }
    }
  }
  return {
    verdict: "inconclusive",
    detail: "no proof found, and no counterexample in the searched domain",
    totalAttempts: candidates.length,
    oldUnit,
    newUnit,
  };
}
