// Shared proving core: classify a (before, after, entry) triple as
// proven | refuted | inconclusive | unsupported. Used by both the
// single-pair CLI and the CI policy checker (`reproof check`).
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { findCounterexample, type Counterexample } from "./counterexample.js";
import { collectReferencedIds } from "./desugar-classes.js";
import { checkUntypedCallers, formatUntypedCallerRefutation } from "./export-check.js";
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

/** True when `before` and `after` transpile to identical JavaScript token streams
 *  (after TypeScript type & comment erasure), proving zero runtime semantic change. */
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
  const scanTokens = (js: string): string[] => {
    const sc = ts.createScanner(ts.ScriptTarget.ESNext, true);
    sc.setText(js);
    const out: string[] = [];
    while (sc.scan() !== ts.SyntaxKind.EndOfFileToken) {
      out.push(`${sc.getToken()}:${sc.getTokenText()}`);
    }
    return out;
  };
  const tokA = scanTokens(jsA);
  const tokB = scanTokens(jsB);
  if (tokA.length !== tokB.length) return false;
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

function collectModuleScopeNames(sf: ts.SourceFile): Set<string> {
  const names = new Set<string>();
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
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name) names.add(stmt.name.text);
    else if (ts.isClassDeclaration(stmt) && stmt.name) names.add(stmt.name.text);
    else if (ts.isEnumDeclaration(stmt)) names.add(stmt.name.text);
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
    }
  }
  return names;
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
      ts.isMetaProperty(n)
    ) {
      bad = true;
      return;
    }
    ts.forEachChild(n, walk);
  };
  walk(root);
  return bad;
}

/** Soundly verify that a top-level function/const-function moved verbatim across two
 *  files has identical type-erased JavaScript tokens and zero free references to any
 *  module-scope binding (or module-sensitive syntax like `import.meta`/`eval`/`this`). */
function isSelfContainedVerbatimMove(
  beforeText: string,
  beforeName: string,
  beforeEntry: string,
  afterText: string,
  afterName: string,
  afterEntry: string,
): boolean {
  if (beforeEntry !== afterEntry) return false;
  const bSf = ts.createSourceFile(beforeName, beforeText, ts.ScriptTarget.Latest, true);
  const aSf = ts.createSourceFile(afterName, afterText, ts.ScriptTarget.Latest, true);
  if (isModuleOrStrict(bSf) !== isModuleOrStrict(aSf)) return false;

  const bDecl = findTopLevelCallableDecl(bSf, beforeEntry);
  const aDecl = findTopLevelCallableDecl(aSf, afterEntry);
  if (!bDecl || !aDecl) return false;
  if (nodeUsesModuleOrThisSyntax(bDecl.node) || nodeUsesModuleOrThisSyntax(aDecl.node)) return false;

  if (!erasedJsTokensEqual(bDecl.strippedText, aDecl.strippedText, beforeName, afterName)) {
    return false;
  }

  const bScope = collectModuleScopeNames(bSf);
  const aScope = collectModuleScopeNames(aSf);
  bScope.delete(beforeEntry);
  aScope.delete(afterEntry);

  const bRefs = collectReferencedIds(bDecl.node);
  const aRefs = collectReferencedIds(aDecl.node);
  for (const r of [...bRefs, ...aRefs]) {
    if (r === beforeEntry) continue;
    if (MODULE_SENSITIVE_IDS.has(r) || bScope.has(r) || aScope.has(r)) return false;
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
  if (!opts.skipExportCheck) {
    const untypedHits = checkUntypedCallers(beforeText, afterText, beforeName, afterName);
    if (untypedHits.length > 0) {
      return {
        verdict: "refuted",
        detail: formatUntypedCallerRefutation(untypedHits),
      };
    }
  }

  const afterEntry = opts.afterEntry ?? entry;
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
  let oldUnit: TranslatedUnit | undefined;
  let newUnit: TranslatedUnit | undefined;
  let beforeTranslateError: string | undefined;
  let afterTranslateError: string | undefined;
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
  if (!oldUnit || !newUnit) {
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
  const sameAbstracts =
    oAbs.length === nAbs.length &&
    oAbs.every((p, i) => p.leanName === nAbs[i]!.leanName && sameLeanType(p.type, nAbs[i]!.type));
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
  return {
    verdict: "inconclusive",
    detail: "no proof found, and no counterexample in the searched domain",
    totalAttempts: candidates.length,
    oldUnit,
    newUnit,
  };
}
