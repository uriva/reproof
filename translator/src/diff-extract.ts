// Git diff extraction and TypeScript function/method pairing for `reproof diff`.
//
// Extracts every changed TypeScript function, const-arrow function, and class
// method/getter across modified `.ts`/`.tsx` files in a git diff range (or
// working tree against a base ref), handling added, removed, renamed, and
// transitively affected functions cleanly.
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync, realpathSync } from "node:fs";
import { isAbsolute, relative, resolve, sep } from "node:path";
import ts from "typescript";
import { collectReferencedIds } from "./desugar-classes.js";
import { erasedJsTokensEqual } from "./prove.js";

export interface DiffSpec {
  cwd: string;
  base: string;
  /** Undefined means compare `--base` against the current working tree. */
  head?: string;
  rangeLabel: string;
}

export interface ChangedFile {
  status: "A" | "M" | "D" | "R" | "C";
  beforePath: string;
  afterPath: string;
  beforeText: string | null;
  afterText: string | null;
}

export type CallableKind = "function" | "const-function" | "method" | "static-method" | "getter";

export interface CallableUnit {
  /** Reproof entry name (`fnName` or `ClassName__methodName`). */
  name: string;
  /** Human-readable name (`fnName` or `ClassName.methodName`). */
  displayName: string;
  kind: CallableKind;
  exported: boolean;
  startLine: number;
  endLine: number;
  normalizedTokens: string[];
  bodyTokens: string[];
  signatureKey: string;
  referencedIds: Set<string>;
}

export interface ChangedCallablePair {
  file: string;
  beforeFile: string;
  afterFile: string;
  changeKind: "modified" | "added" | "removed" | "renamed" | "top-level";
  beforeName?: string;
  afterName?: string;
  displayName: string;
  exported: boolean;
  beforeText: string | null;
  afterText: string | null;
  beforeLine?: number;
  afterLine?: number;
}

function runGit(cwd: string, args: string[]): { ok: boolean; stdout: string; stderr: string } {
  const res = spawnSync("git", ["-C", cwd, ...args], {
    encoding: "utf8",
    maxBuffer: 20 * 1024 * 1024,
  });
  return {
    ok: !res.error && res.status === 0,
    stdout: res.stdout ?? "",
    stderr: res.stderr ?? (res.error ? String(res.error) : ""),
  };
}

function verifyCommit(cwd: string, ref: string): void {
  const probe = runGit(cwd, ["rev-parse", "--verify", `${ref}^{commit}`]);
  if (!probe.ok) {
    throw new Error(`git ref '${ref}' is not a valid commit in ${cwd}`);
  }
}

export function resolveDiffSpec(cwd: string, range?: string, base?: string, head?: string): DiffSpec {
  const absCwd = resolve(cwd);
  if (range) {
    if (range.includes("...")) {
      const [left, right] = range.split("...", 2);
      const l = left || "HEAD";
      const r = right || "HEAD";
      verifyCommit(absCwd, l);
      verifyCommit(absCwd, r);
      const mb = runGit(absCwd, ["merge-base", l, r]);
      if (!mb.ok || !mb.stdout.trim()) {
        throw new Error(`could not compute merge-base for '${range}'`);
      }
      return { cwd: absCwd, base: mb.stdout.trim(), head: r, rangeLabel: range };
    }
    if (range.includes("..")) {
      const [left, right] = range.split("..", 2);
      const l = left || "HEAD";
      const r = right || "HEAD";
      verifyCommit(absCwd, l);
      verifyCommit(absCwd, r);
      return { cwd: absCwd, base: l, head: r, rangeLabel: range };
    }
    // Single positional ref treated as `--base <ref>` against working tree.
    verifyCommit(absCwd, range);
    return { cwd: absCwd, base: range, rangeLabel: `${range}..WORKTREE` };
  }

  const effectiveBase = base ?? "HEAD";
  verifyCommit(absCwd, effectiveBase);
  if (head) {
    verifyCommit(absCwd, head);
    return { cwd: absCwd, base: effectiveBase, head, rangeLabel: `${effectiveBase}..${head}` };
  }
  return { cwd: absCwd, base: effectiveBase, rangeLabel: `${effectiveBase}..WORKTREE` };
}

function gitShow(cwd: string, ref: string, path: string): string | null {
  const res = runGit(cwd, ["show", `${ref}:${path}`]);
  return res.ok ? res.stdout : null;
}

/** Build a cached virtual file reader backed by `git show <ref>:<repoRelPath>`
 *  so `reproof diff` resolves relative imports strictly from the commit under
 *  audit rather than leaking files from the checked-out working tree. */
export function createGitFileReader(cwd: string, ref: string): (absPath: string) => string | null {
  const absCwd = resolve(cwd);
  const topRes = runGit(absCwd, ["rev-parse", "--show-toplevel"]);
  const gitRoot = resolve(topRes.ok && topRes.stdout.trim() ? topRes.stdout.trim() : absCwd);
  let realCwd: string | undefined;
  try {
    realCwd = realpathSync(absCwd);
  } catch {
    realCwd = undefined;
  }
  const treeRes = runGit(gitRoot, ["ls-tree", "-r", "--name-only", "-z", ref]);
  const treeFiles = new Set<string>(
    treeRes.ok ? treeRes.stdout.split("\0").filter((p) => p.length > 0) : [],
  );
  const cache = new Map<string, string | null>();

  const toRepoRel = (abs: string): string | null => {
    for (const root of [absCwd, gitRoot, realCwd]) {
      if (!root) continue;
      const rel = relative(root, abs).split(sep).join("/");
      if (rel && !rel.startsWith("../") && rel !== ".." && !isAbsolute(rel)) {
        return rel;
      }
    }
    return null;
  };

  return (absPath: string): string | null => {
    const abs = resolve(absPath);
    if (cache.has(abs)) return cache.get(abs)!;
    const rel = toRepoRel(abs);
    if (!rel || !treeFiles.has(rel)) {
      cache.set(abs, null);
      return null;
    }
    const text = gitShow(gitRoot, ref, rel);
    cache.set(abs, text);
    return text;
  };
}

function isTargetTsFile(path: string): boolean {
  const lower = path.toLowerCase();
  if (lower.endsWith(".d.ts") || lower.endsWith(".d.mts") || lower.endsWith(".d.cts")) return false;
  return lower.endsWith(".ts") || lower.endsWith(".tsx");
}

export function getChangedTsFiles(spec: DiffSpec): ChangedFile[] {
  const diffArgs = spec.head
    ? ["diff", "--name-status", "-M", "-z", spec.base, spec.head]
    : ["diff", "--name-status", "-M", "-z", spec.base];
  const res = runGit(spec.cwd, diffArgs);
  if (!res.ok) {
    throw new Error(`git diff failed: ${res.stderr.trim()}`);
  }

  const tokens = res.stdout.split("\0").filter((t) => t.length > 0);
  const files: ChangedFile[] = [];
  const seenAfter = new Set<string>();

  for (let i = 0; i < tokens.length; ) {
    const rawStatus = tokens[i++]!;
    const code = rawStatus[0] as "A" | "M" | "D" | "R" | "C";
    if (code === "R" || code === "C") {
      const oldPath = tokens[i++]!;
      const newPath = tokens[i++]!;
      if (!isTargetTsFile(oldPath) && !isTargetTsFile(newPath)) continue;
      seenAfter.add(newPath);
      const beforeText = gitShow(spec.cwd, spec.base, oldPath);
      const afterText = spec.head
        ? gitShow(spec.cwd, spec.head, newPath)
        : existsSync(resolve(spec.cwd, newPath))
          ? readFileSync(resolve(spec.cwd, newPath), "utf8")
          : null;
      files.push({ status: code, beforePath: oldPath, afterPath: newPath, beforeText, afterText });
    } else {
      const p = tokens[i++]!;
      if (!isTargetTsFile(p)) continue;
      seenAfter.add(p);
      const beforeText = code === "A" ? null : gitShow(spec.cwd, spec.base, p);
      const afterText =
        code === "D"
          ? null
          : spec.head
            ? gitShow(spec.cwd, spec.head, p)
            : existsSync(resolve(spec.cwd, p))
              ? readFileSync(resolve(spec.cwd, p), "utf8")
              : null;
      files.push({ status: code, beforePath: p, afterPath: p, beforeText, afterText });
    }
  }

  // In working-tree mode, also include untracked `.ts`/`.tsx` files.
  if (!spec.head) {
    const untracked = runGit(spec.cwd, ["ls-files", "--others", "--exclude-standard", "-z"]);
    if (untracked.ok) {
      for (const p of untracked.stdout.split("\0").filter((t) => t.length > 0)) {
        if (!isTargetTsFile(p) || seenAfter.has(p)) continue;
        const abs = resolve(spec.cwd, p);
        if (!existsSync(abs)) continue;
        files.push({
          status: "A",
          beforePath: p,
          afterPath: p,
          beforeText: null,
          afterText: readFileSync(abs, "utf8"),
        });
      }
    }
  }

  return files;
}

function scanNormalizedTokens(text: string): string[] {
  const sc = ts.createScanner(ts.ScriptTarget.Latest, true);
  sc.setText(text);
  const out: string[] = [];
  while (sc.scan() !== ts.SyntaxKind.EndOfFileToken) {
    out.push(`${sc.getToken()}:${sc.getTokenText()}`);
  }
  return out;
}

function arraysEqual(a: readonly string[], b: readonly string[]): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function hasExportModifier(node: ts.Node): boolean {
  if (!ts.canHaveModifiers(node)) return false;
  return Boolean(ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword));
}

function hasModifier(node: ts.Node, kind: ts.SyntaxKind): boolean {
  if (!ts.canHaveModifiers(node)) return false;
  return Boolean(ts.getModifiers(node)?.some((m) => m.kind === kind));
}

function signatureKeyOf(
  params: readonly ts.ParameterDeclaration[],
  ret: ts.TypeNode | undefined,
  sf: ts.SourceFile,
): string {
  const ps = params.map((p) => (p.type ? p.type.getText(sf).replace(/\s+/g, " ") : "_")).join(",");
  const r = ret ? ret.getText(sf).replace(/\s+/g, " ") : "_";
  return `(${ps})=>${r}`;
}

export function extractCallables(sourceText: string, fileName: string): CallableUnit[] {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const reExportedNames = new Set<string>();
  for (const stmt of sf.statements) {
    if (ts.isExportDeclaration(stmt) && !stmt.isTypeOnly && stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
      for (const el of stmt.exportClause.elements) {
        if (!el.isTypeOnly) reExportedNames.add((el.propertyName ?? el.name).text);
      }
    } else if (ts.isExportAssignment(stmt) && ts.isIdentifier(stmt.expression)) {
      reExportedNames.add(stmt.expression.text);
    }
  }

  const units: CallableUnit[] = [];
  const lineOf = (pos: number) => sf.getLineAndCharacterOfPosition(pos).line + 1;

  for (const stmt of sf.statements) {
    if (hasModifier(stmt, ts.SyntaxKind.DeclareKeyword)) continue;
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      const name = stmt.name.text;
      units.push({
        name,
        displayName: name,
        kind: "function",
        exported: hasExportModifier(stmt) || reExportedNames.has(name),
        startLine: lineOf(stmt.getStart(sf)),
        endLine: lineOf(stmt.getEnd()),
        normalizedTokens: scanNormalizedTokens(stmt.getText(sf)),
        bodyTokens: scanNormalizedTokens(stmt.body.getText(sf)),
        signatureKey: signatureKeyOf(stmt.parameters, stmt.type, sf),
        referencedIds: collectReferencedIds(stmt),
      });
    } else if (ts.isVariableStatement(stmt)) {
      const stmtExported = hasExportModifier(stmt);
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || !decl.initializer) continue;
        if (!ts.isArrowFunction(decl.initializer) && !ts.isFunctionExpression(decl.initializer)) continue;
        const name = decl.name.text;
        const fn = decl.initializer;
        units.push({
          name,
          displayName: name,
          kind: "const-function",
          exported: stmtExported || reExportedNames.has(name),
          startLine: lineOf(decl.getStart(sf)),
          endLine: lineOf(decl.getEnd()),
          normalizedTokens: scanNormalizedTokens(decl.getText(sf)),
          bodyTokens: scanNormalizedTokens(fn.body.getText(sf)),
          signatureKey: signatureKeyOf(fn.parameters, fn.type, sf),
          referencedIds: collectReferencedIds(decl),
        });
      }
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      const clsName = stmt.name.text;
      const clsExported = hasExportModifier(stmt) || reExportedNames.has(clsName);
      for (const member of stmt.members) {
        if (ts.isMethodDeclaration(member) && member.body && ts.isIdentifier(member.name)) {
          const mName = member.name.text;
          const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
          const isPrivate = hasModifier(member, ts.SyntaxKind.PrivateKeyword);
          units.push({
            name: `${clsName}__${mName}`,
            displayName: `${clsName}.${mName}`,
            kind: isStatic ? "static-method" : "method",
            exported: clsExported && !isPrivate,
            startLine: lineOf(member.getStart(sf)),
            endLine: lineOf(member.getEnd()),
            normalizedTokens: scanNormalizedTokens(member.getText(sf)),
            bodyTokens: scanNormalizedTokens(member.body.getText(sf)),
            signatureKey: signatureKeyOf(member.parameters, member.type, sf),
            referencedIds: collectReferencedIds(member, undefined, undefined, clsName),
          });
        } else if (ts.isGetAccessorDeclaration(member) && member.body && ts.isIdentifier(member.name)) {
          const gName = member.name.text;
          const isPrivate = hasModifier(member, ts.SyntaxKind.PrivateKeyword);
          units.push({
            name: `${clsName}__${gName}`,
            displayName: `${clsName}.${gName}`,
            kind: "getter",
            exported: clsExported && !isPrivate,
            startLine: lineOf(member.getStart(sf)),
            endLine: lineOf(member.getEnd()),
            normalizedTokens: scanNormalizedTokens(member.getText(sf)),
            bodyTokens: scanNormalizedTokens(member.body.getText(sf)),
            signatureKey: signatureKeyOf([], member.type, sf),
            referencedIds: collectReferencedIds(member, undefined, undefined, clsName),
          });
        } else if (
          ts.isPropertyDeclaration(member) &&
          ts.isIdentifier(member.name) &&
          member.initializer &&
          ts.isArrowFunction(member.initializer)
        ) {
          const mName = member.name.text;
          const isPrivate = hasModifier(member, ts.SyntaxKind.PrivateKeyword);
          units.push({
            name: `${clsName}__${mName}`,
            displayName: `${clsName}.${mName}`,
            kind: "method",
            exported: clsExported && !isPrivate,
            startLine: lineOf(member.getStart(sf)),
            endLine: lineOf(member.getEnd()),
            normalizedTokens: scanNormalizedTokens(member.getText(sf)),
            bodyTokens: scanNormalizedTokens(member.initializer.body.getText(sf)),
            signatureKey: signatureKeyOf(member.initializer.parameters, member.initializer.type, sf),
            referencedIds: collectReferencedIds(member, undefined, undefined, clsName),
          });
        }
      }
    }
  }
  // Resolve top-level `const` function aliases (`export const f = g`) so refactoring a
  // function into an alias of a local helper is recognized as modifying `f` (not renaming it).
  const topFnUnits = new Map<string, CallableUnit>();
  for (const u of units) {
    if (u.kind === "function" || u.kind === "const-function") topFnUnits.set(u.name, u);
  }
  const aliasDecls = new Map<string, { decl: ts.VariableDeclaration; target: string; exported: boolean }>();
  for (const stmt of sf.statements) {
    if (hasModifier(stmt, ts.SyntaxKind.DeclareKeyword) || !ts.isVariableStatement(stmt)) continue;
    if ((stmt.declarationList.flags & ts.NodeFlags.Const) === 0) continue;
    const stmtExported = hasExportModifier(stmt);
    for (const decl of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(decl.name) || !decl.initializer) continue;
      let init: ts.Expression = decl.initializer;
      while (ts.isParenthesizedExpression(init) || ts.isSatisfiesExpression(init)) init = init.expression;
      if (ts.isIdentifier(init) && !topFnUnits.has(decl.name.text)) {
        aliasDecls.set(decl.name.text, {
          decl,
          target: init.text,
          exported: stmtExported || reExportedNames.has(decl.name.text),
        });
      }
    }
  }
  for (const [name, info] of aliasDecls) {
    let cur = info.target;
    const seen = new Set<string>([name]);
    while (!topFnUnits.has(cur) && aliasDecls.has(cur) && !seen.has(cur)) {
      seen.add(cur);
      cur = aliasDecls.get(cur)!.target;
    }
    const targetUnit = topFnUnits.get(cur);
    if (!targetUnit) continue;
    units.push({
      name,
      displayName: name,
      kind: "const-function",
      exported: info.exported,
      startLine: lineOf(info.decl.getStart(sf)),
      endLine: lineOf(info.decl.getEnd()),
      normalizedTokens: scanNormalizedTokens(info.decl.getText(sf)),
      bodyTokens: targetUnit.bodyTokens,
      signatureKey: targetUnit.signatureKey,
      referencedIds: collectReferencedIds(info.decl),
    });
  }
  return units;
}

interface NonFnDeclInfo {
  tokens: string[];
  referencedIds: Set<string>;
  classFieldOwner?: string;
}

interface ConstructorDeclInfo {
  tokens: string[];
  paramTokens: string[];
  statements: Array<{ stmt: ts.Statement; tokens: string[] }>;
  sf: ts.SourceFile;
  referencedIds: Set<string>;
  setterNames: Set<string>;
}

interface TopLevelNonFnCollection {
  decls: Map<string, NonFnDeclInfo>;
  constructors: Map<string, ConstructorDeclInfo>;
}

function propMemberName(name: ts.PropertyName): string | undefined {
  if (ts.isIdentifier(name)) return name.text;
  if (ts.isPrivateIdentifier(name)) return `__priv_${name.text.slice(1)}`;
  return undefined;
}

function collectDeclaredLocalNames(stmts: readonly ts.Statement[]): Set<string> {
  const names = new Set<string>();
  const addBinding = (b: ts.BindingName): void => {
    if (ts.isIdentifier(b)) names.add(b.text);
    else if (ts.isObjectBindingPattern(b)) {
      for (const el of b.elements) addBinding(el.name);
    } else if (ts.isArrayBindingPattern(b)) {
      for (const el of b.elements) if (ts.isBindingElement(el)) addBinding(el.name);
    }
  };
  for (const s of stmts) {
    if (ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations) addBinding(d.name);
    }
  }
  return names;
}

function isAssignmentOperator(kind: ts.SyntaxKind): boolean {
  return kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment;
}

function nodeContainsThis(node: ts.Node): boolean {
  let found = false;
  const walk = (n: ts.Node): void => {
    if (found) return;
    if (n.kind === ts.SyntaxKind.ThisKeyword || n.kind === ts.SyntaxKind.SuperKeyword) {
      found = true;
      return;
    }
    ts.forEachChild(n, walk);
  };
  walk(node);
  return found;
}

/** Analyze a changed constructor statement hunk to determine whether its effects
 *  on `this` are strictly confined to direct assignments to a finite set of known
 *  fields (plus identical in-order `this.<method>(...)` calls). Returns `null` on
 *  any control flow, `super`, `throw`, `delete`, `this` escape, method call on a
 *  `this.<field>` object, or passing `this.<field>` to a non-`this.<method>` call
 *  so callers conservatively taint the entire class. */
function analyzeConstructorHunk(
  stmts: readonly ts.Statement[],
  sf: ts.SourceFile,
): { writtenFields: Set<string>; thisCalls: string[] } | null {
  const writtenFields = new Set<string>();
  const thisCalls: string[] = [];

  const inspectExpr = (node: ts.Node, inDirectThisCall = false): boolean => {
    if (
      node.kind === ts.SyntaxKind.SuperKeyword ||
      ts.isDeleteExpression(node) ||
      ts.isAwaitExpression(node) ||
      ts.isYieldExpression(node)
    ) {
      return false;
    }
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node) || ts.isClassExpression(node)) {
      return !nodeContainsThis(node);
    }
    if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) {
      if (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken) {
        if (nodeContainsThis(node.operand)) return false;
      }
    }
    if (ts.isBinaryExpression(node) && isAssignmentOperator(node.operatorToken.kind)) {
      if (nodeContainsThis(node.left)) return false;
    }
    if (ts.isCallExpression(node)) {
      if (
        ts.isPropertyAccessExpression(node.expression) &&
        node.expression.expression.kind === ts.SyntaxKind.ThisKeyword
      ) {
        // Direct `this.<method>(args)`: must match identically in before & after.
        thisCalls.push(scanNormalizedTokens(node.getText(sf)).join(" "));
        for (const arg of node.arguments) {
          if (!inspectExpr(arg, true)) return false;
        }
        return true;
      }
      // Reject method calls on `this.<field>` chains (e.g. `this.arr.push(...)`).
      if (nodeContainsThis(node.expression)) return false;
      // Reject passing a `this.<field>` reference directly to an external call (could mutate it in-place),
      // unless it is inside an identical direct `this.<method>(...)` call.
      for (const arg of node.arguments) {
        if (
          !inDirectThisCall &&
          ts.isPropertyAccessExpression(arg) &&
          arg.expression.kind === ts.SyntaxKind.ThisKeyword
        ) {
          return false;
        }
        if (!inspectExpr(arg, inDirectThisCall)) return false;
      }
      return inspectExpr(node.expression, inDirectThisCall);
    }
    if (ts.isPropertyAccessExpression(node) && node.expression.kind === ts.SyntaxKind.ThisKeyword) {
      // Plain read `this.<field>`: safe.
      return true;
    }
    if (node.kind === ts.SyntaxKind.ThisKeyword) {
      // Bare `this` escape (e.g. `foo(this)`, `this[k]`, `return this`): reject conservatively.
      return false;
    }
    let ok = true;
    ts.forEachChild(node, (child) => {
      if (ok && !inspectExpr(child, inDirectThisCall)) ok = false;
    });
    return ok;
  };

  for (const s of stmts) {
    if (ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations) {
        if (d.initializer && !inspectExpr(d.initializer)) return null;
      }
      continue;
    }
    if (
      ts.isExpressionStatement(s) &&
      ts.isBinaryExpression(s.expression) &&
      isAssignmentOperator(s.expression.operatorToken.kind) &&
      ts.isPropertyAccessExpression(s.expression.left) &&
      s.expression.left.expression.kind === ts.SyntaxKind.ThisKeyword
    ) {
      const fName = propMemberName(s.expression.left.name);
      if (!fName) return null;
      if (!inspectExpr(s.expression.right)) return null;
      writtenFields.add(fName);
      continue;
    }
    return null;
  }

  return { writtenFields, thisCalls };
}

/** Soundly narrow a modified constructor to the exact field names it writes when
 *  its parameters, prefix/suffix statements, local bindings, setters, suffix
 *  dataflow, and `this.<method>` calls are unchanged. Returns `undefined`
 *  whenever class-wide taint is required. */
function narrowConstructorChangedFields(
  clsName: string,
  beforeCtor: ConstructorDeclInfo | undefined,
  afterCtor: ConstructorDeclInfo | undefined,
  clsMethods: readonly CallableUnit[],
): Set<string> | undefined {
  if (!beforeCtor || !afterCtor) return undefined;
  if (!arraysEqual(beforeCtor.paramTokens, afterCtor.paramTokens)) return undefined;

  const bStmts = beforeCtor.statements;
  const aStmts = afterCtor.statements;
  let pre = 0;
  while (pre < bStmts.length && pre < aStmts.length && arraysEqual(bStmts[pre]!.tokens, aStmts[pre]!.tokens)) {
    pre += 1;
  }
  let bEnd = bStmts.length;
  let aEnd = aStmts.length;
  while (bEnd > pre && aEnd > pre && arraysEqual(bStmts[bEnd - 1]!.tokens, aStmts[aEnd - 1]!.tokens)) {
    bEnd -= 1;
    aEnd -= 1;
  }

  const beforeHunk = bStmts.slice(pre, bEnd).map((s) => s.stmt);
  const afterHunk = aStmts.slice(pre, aEnd).map((s) => s.stmt);
  const suffixStmts = bStmts.slice(bEnd).map((s) => s.stmt);

  const bInfo = analyzeConstructorHunk(beforeHunk, beforeCtor.sf);
  const aInfo = analyzeConstructorHunk(afterHunk, afterCtor.sf);
  if (!bInfo || !aInfo) return undefined;
  if (!arraysEqual(bInfo.thisCalls, aInfo.thisCalls)) return undefined;

  const fields = new Set<string>([...bInfo.writtenFields, ...aInfo.writtenFields]);
  if (fields.size === 0) return undefined;

  // Reject if any written field has a setter on the before or after class.
  for (const f of fields) {
    if (beforeCtor.setterNames.has(f) || afterCtor.setterNames.has(f)) return undefined;
  }

  if (suffixStmts.length > 0) {
    const suffixRefs = new Set<string>();
    for (const s of suffixStmts) collectReferencedIds(s, suffixRefs, undefined, clsName);
    const declaredInHunk = new Set<string>([
      ...collectDeclaredLocalNames(beforeHunk),
      ...collectDeclaredLocalNames(afterHunk),
    ]);
    for (const v of declaredInHunk) {
      if (suffixRefs.has(v)) return undefined;
    }
    const wild = `${clsName}__*`;
    if (suffixRefs.has(wild)) return undefined;
    const writtenKeys = new Set([...fields].map((f) => `${clsName}__${f}`));
    for (const k of writtenKeys) {
      if (suffixRefs.has(k)) return undefined;
    }
    // Check if any own method called in suffixStmts transitively reads a modified field.
    const methodByName = new Map<string, CallableUnit[]>();
    for (const u of clsMethods) {
      const arr = methodByName.get(u.name) ?? [];
      arr.push(u);
      methodByName.set(u.name, arr);
    }
    const visited = new Set<string>();
    const queue = [...suffixRefs].filter((r) => methodByName.has(r));
    while (queue.length > 0) {
      const cur = queue.pop()!;
      if (visited.has(cur)) continue;
      visited.add(cur);
      for (const u of methodByName.get(cur) ?? []) {
        if (u.referencedIds.has(wild)) return undefined;
        for (const k of writtenKeys) {
          if (u.referencedIds.has(k)) return undefined;
        }
        for (const dep of u.referencedIds) {
          if (methodByName.has(dep) && !visited.has(dep)) queue.push(dep);
        }
      }
    }
  }

  return fields;
}

function hasModuleExports(sourceText: string, fileName: string): boolean {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  for (const stmt of sf.statements) {
    if (ts.isExportAssignment(stmt) || ts.isExportDeclaration(stmt) || hasExportModifier(stmt)) return true;
  }
  return false;
}

function collectTopLevelNonFnDecls(sourceText: string, fileName: string): TopLevelNonFnCollection {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const map = new Map<string, NonFnDeclInfo>();
  const constructors = new Map<string, ConstructorDeclInfo>();
  let topExprIdx = 0;
  for (const stmt of sf.statements) {
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && (!d.initializer || (!ts.isArrowFunction(d.initializer) && !ts.isFunctionExpression(d.initializer)))) {
          map.set(d.name.text, {
            tokens: scanNormalizedTokens(d.getText(sf)),
            referencedIds: collectReferencedIds(d),
          });
        }
      }
    } else if (ts.isTypeAliasDeclaration(stmt)) {
      map.set(stmt.name.text, { tokens: scanNormalizedTokens(stmt.getText(sf)), referencedIds: new Set() });
    } else if (ts.isInterfaceDeclaration(stmt)) {
      map.set(stmt.name.text, { tokens: scanNormalizedTokens(stmt.getText(sf)), referencedIds: new Set() });
    } else if (ts.isEnumDeclaration(stmt)) {
      map.set(stmt.name.text, { tokens: scanNormalizedTokens(stmt.getText(sf)), referencedIds: new Set() });
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      const clsName = stmt.name.text;
      // Track heritage clauses & static blocks under `clsName` (affects all methods of the class),
      // constructors in `constructors` (narrowed soundly to modified fields when safe),
      // and each non-arrow field individually under `${clsName}__${fieldName}`.
      const headerParts: string[] = [];
      const headerRefs = new Set<string>();
      if (stmt.heritageClauses) {
        for (const hc of stmt.heritageClauses) {
          headerParts.push(hc.getText(sf));
          collectReferencedIds(hc, headerRefs);
        }
      }
      const setterNames = new Set<string>();
      for (const m of stmt.members) {
        if (ts.isSetAccessorDeclaration(m)) {
          const sn = propMemberName(m.name);
          if (sn) setterNames.add(sn);
        }
      }
      for (const m of stmt.members) {
        if (ts.isConstructorDeclaration(m)) {
          if (m.body) {
            constructors.set(clsName, {
              tokens: scanNormalizedTokens(m.getText(sf)),
              paramTokens: scanNormalizedTokens(m.parameters.map((p) => p.getText(sf)).join(",")),
              statements: m.body.statements.map((s) => ({ stmt: s, tokens: scanNormalizedTokens(s.getText(sf)) })),
              sf,
              referencedIds: collectReferencedIds(m, undefined, undefined, clsName),
              setterNames,
            });
          } else {
            headerParts.push(m.getText(sf));
            collectReferencedIds(m, headerRefs, undefined, clsName);
          }
        } else if (ts.isClassStaticBlockDeclaration(m)) {
          headerParts.push(m.getText(sf));
          collectReferencedIds(m, headerRefs, undefined, clsName);
        } else if (ts.isPropertyDeclaration(m) && !(m.initializer && ts.isArrowFunction(m.initializer))) {
          const propName = propMemberName(m.name);
          if (propName) {
            map.set(`${clsName}__${propName}`, {
              tokens: scanNormalizedTokens(m.getText(sf)),
              referencedIds: collectReferencedIds(m, undefined, undefined, clsName),
              classFieldOwner: clsName,
            });
          } else {
            headerParts.push(m.getText(sf));
            collectReferencedIds(m, headerRefs, undefined, clsName);
          }
        }
      }
      map.set(clsName, { tokens: scanNormalizedTokens(headerParts.join("\n")), referencedIds: headerRefs });
    } else if (ts.isExportAssignment(stmt) || ts.isExpressionStatement(stmt)) {
      const key = ts.isExportAssignment(stmt) ? "<export-default>" : `<top-expr:${topExprIdx++}>`;
      map.set(key, {
        tokens: scanNormalizedTokens(stmt.getText(sf)),
        referencedIds: collectReferencedIds(stmt),
      });
    }
  }
  return { decls: map, constructors };
}

/** Multiset (bag-of-tokens) Jaccard similarity in [0, 1].
 *  Respects token multiplicities and body lengths so a tiny extracted helper
 *  cannot spuriously score >= 0.5 against a much larger function just by sharing
 *  common punctuation/keyword tokens. */
function tokenMultisetJaccard(a: readonly string[], b: readonly string[]): number {
  if (a.length === 0 && b.length === 0) return 1;
  if (a.length === 0 || b.length === 0) return 0;
  const countsA = new Map<string, number>();
  for (const t of a) countsA.set(t, (countsA.get(t) ?? 0) + 1);
  const countsB = new Map<string, number>();
  for (const t of b) countsB.set(t, (countsB.get(t) ?? 0) + 1);
  let inter = 0;
  let union = 0;
  for (const [t, ca] of countsA) {
    const cb = countsB.get(t) ?? 0;
    inter += Math.min(ca, cb);
    union += Math.max(ca, cb);
  }
  for (const [t, cb] of countsB) {
    if (!countsA.has(t)) union += cb;
  }
  return union === 0 ? 0 : inter / union;
}

function classPrefixOf(unit: CallableUnit): string | undefined {
  if (unit.kind === "function" || unit.kind === "const-function") return undefined;
  const idx = unit.name.indexOf("__");
  return idx > 0 ? unit.name.slice(0, idx) : undefined;
}

function expandNonExportedRefs(
  initialRefs: Iterable<string>,
  unitMap: ReadonlyMap<string, CallableUnit>,
  eligible: ReadonlySet<string>,
): Set<string> {
  const visited = new Set<string>();
  const queue: string[] = [];
  for (const r of initialRefs) {
    if (!visited.has(r)) {
      visited.add(r);
      queue.push(r);
    }
  }
  while (queue.length > 0) {
    const cur = queue.pop()!;
    if (!eligible.has(cur)) continue;
    const u = unitMap.get(cur);
    if (!u || u.exported) continue;
    for (const r of u.referencedIds) {
      if (!visited.has(r)) {
        visited.add(r);
        queue.push(r);
      }
    }
  }
  return visited;
}

export function extractChangedCallables(file: ChangedFile): ChangedCallablePair[] {
  const beforeText = file.beforeText;
  const afterText = file.afterText;
  if (beforeText !== null && afterText !== null && beforeText === afterText) return [];

  const beforeUnits = beforeText ? extractCallables(beforeText, file.beforePath) : [];
  const afterUnits = afterText ? extractCallables(afterText, file.afterPath) : [];
  const beforeMap = new Map(beforeUnits.map((u) => [u.name, u]));
  const afterMap = new Map(afterUnits.map((u) => [u.name, u]));

  const beforeHasExports =
    beforeUnits.some((u) => u.exported) || (beforeText !== null && hasModuleExports(beforeText, file.beforePath));
  const afterHasExports =
    afterUnits.some((u) => u.exported) || (afterText !== null && hasModuleExports(afterText, file.afterPath));

  // Detect changed non-function declarations (consts, types, class fields, constructors, export default).
  const emptyCol: TopLevelNonFnCollection = { decls: new Map(), constructors: new Map() };
  const beforeNonFnCol = beforeText ? collectTopLevelNonFnDecls(beforeText, file.beforePath) : emptyCol;
  const afterNonFnCol = afterText ? collectTopLevelNonFnDecls(afterText, file.afterPath) : emptyCol;
  const beforeNonFns = beforeNonFnCol.decls;
  const afterNonFns = afterNonFnCol.decls;
  const changedSymbols = new Set<string>();
  const changedNonFnBeforeRefs = new Set<string>();
  const changedNonFnAfterRefs = new Set<string>();
  for (const name of new Set([...beforeNonFns.keys(), ...afterNonFns.keys()])) {
    const bInfo = beforeNonFns.get(name);
    const aInfo = afterNonFns.get(name);
    if (!bInfo || !aInfo || !arraysEqual(bInfo.tokens, aInfo.tokens)) {
      changedSymbols.add(name);
      const owner = bInfo?.classFieldOwner ?? aInfo?.classFieldOwner;
      if (owner) changedSymbols.add(`${owner}__*`);
      if (bInfo) for (const r of bInfo.referencedIds) changedNonFnBeforeRefs.add(r);
      if (aInfo) for (const r of aInfo.referencedIds) changedNonFnAfterRefs.add(r);
    }
  }
  for (const clsName of new Set([...beforeNonFnCol.constructors.keys(), ...afterNonFnCol.constructors.keys()])) {
    const bCtor = beforeNonFnCol.constructors.get(clsName);
    const aCtor = afterNonFnCol.constructors.get(clsName);
    if (bCtor && aCtor && arraysEqual(bCtor.tokens, aCtor.tokens)) continue;
    if (bCtor) for (const r of bCtor.referencedIds) changedNonFnBeforeRefs.add(r);
    if (aCtor) for (const r of aCtor.referencedIds) changedNonFnAfterRefs.add(r);
    const clsMethods = [...beforeUnits, ...afterUnits].filter((u) => classPrefixOf(u) === clsName);
    const narrowedFields = narrowConstructorChangedFields(clsName, bCtor, aCtor, clsMethods);
    if (narrowedFields) {
      // Only narrow if every modified field is actually read/written by at least one method
      // of the class (so unread/public-only constructor field changes are never silently dropped).
      const allCoveredByMethods = [...narrowedFields].every((f) => {
        const key = `${clsName}__${f}`;
        const wild = `${clsName}__*`;
        return clsMethods.some((u) => u.referencedIds.has(key) || u.referencedIds.has(wild));
      });
      if (allCoveredByMethods) {
        for (const f of narrowedFields) changedSymbols.add(`${clsName}__${f}`);
        changedSymbols.add(`${clsName}__*`);
        continue;
      }
    }
    changedSymbols.add(clsName);
  }

  // Directly modified callables (same name, different tokens).
  const directlyModified = new Set<string>();
  for (const [name, bu] of beforeMap) {
    const au = afterMap.get(name);
    if (au && !arraysEqual(bu.normalizedTokens, au.normalizedTokens)) {
      directlyModified.add(name);
      changedSymbols.add(name);
    }
  }
  for (const name of beforeMap.keys()) if (!afterMap.has(name)) changedSymbols.add(name);
  for (const name of afterMap.keys()) if (!beforeMap.has(name)) changedSymbols.add(name);

  // Propagate transitive impact within the file (e.g., modified const table, field, or helper).
  const affectedNames = new Set<string>(directlyModified);
  let changed = true;
  while (changed) {
    changed = false;
    for (const [name, au] of afterMap) {
      if (affectedNames.has(name) || !beforeMap.has(name)) continue;
      const bu = beforeMap.get(name)!;
      const clsPrefix = classPrefixOf(au);
      const refsChanged =
        (clsPrefix && changedSymbols.has(clsPrefix)) ||
        [...au.referencedIds].some((r) => changedSymbols.has(r)) ||
        [...bu.referencedIds].some((r) => changedSymbols.has(r));
      if (refsChanged) {
        affectedNames.add(name);
        changedSymbols.add(name);
        changed = true;
      }
    }
  }

  const pairs: ChangedCallablePair[] = [];

  // 1. Modified functions/methods
  for (const name of affectedNames) {
    const bu = beforeMap.get(name)!;
    const au = afterMap.get(name)!;
    pairs.push({
      file: file.afterPath,
      beforeFile: file.beforePath,
      afterFile: file.afterPath,
      changeKind: "modified",
      beforeName: bu.name,
      afterName: au.name,
      displayName: au.displayName,
      exported: bu.exported || au.exported,
      beforeText,
      afterText,
      beforeLine: bu.startLine,
      afterLine: au.startLine,
    });
  }

  // 2. Pair unmatched removed + added callables as renames only when genuinely similar.
  // Require a strict body-similarity floor (`bodySim >= 0.5`) and signature compatibility
  // so unrelated removed/added helpers (even 1-to-1) are never falsely paired as renames.
  const onlyBefore = beforeUnits.filter((u) => !afterMap.has(u.name));
  const onlyAfter = afterUnits.filter((u) => !beforeMap.has(u.name));
  const matchedBefore = new Set<string>();
  const matchedAfter = new Set<string>();

  for (const bu of onlyBefore) {
    let best: CallableUnit | undefined;
    let bestScore = 0;
    const bCls = classPrefixOf(bu);
    for (const au of onlyAfter) {
      if (matchedAfter.has(au.name)) continue;
      const sameFamily =
        (bu.kind === "function" || bu.kind === "const-function") ===
        (au.kind === "function" || au.kind === "const-function");
      if (!sameFamily) continue;
      if (bCls !== classPrefixOf(au)) continue;
      const bodySim = arraysEqual(bu.bodyTokens, au.bodyTokens)
        ? 1.0
        : tokenMultisetJaccard(bu.bodyTokens, au.bodyTokens);
      if (bodySim < 0.5) continue;
      const sigEqual = bu.signatureKey === au.signatureKey;
      // Non-exported helpers with different signatures are distinct helpers (e.g. extracted
      // sub-helper vs removed wrapper), never renames. For exported callables with changed
      // signatures, require overwhelming body overlap (>= 0.75) to treat as a rename.
      if (!sigEqual) {
        if (!bu.exported && !au.exported) continue;
        if (bodySim < 0.75) continue;
      }
      const score = bodySim + (sigEqual ? 0.25 : 0);
      if (score > bestScore) {
        bestScore = score;
        best = au;
      }
    }
    if (best) {
      matchedBefore.add(bu.name);
      matchedAfter.add(best.name);
      pairs.push({
        file: file.afterPath,
        beforeFile: file.beforePath,
        afterFile: file.afterPath,
        changeKind: "renamed",
        beforeName: bu.name,
        afterName: best.name,
        displayName: `${bu.displayName} → ${best.displayName}`,
        exported: bu.exported || best.exported,
        beforeText,
        afterText,
        beforeLine: bu.startLine,
        afterLine: best.startLine,
      });
    }
  }

  // Track which private helpers are covered (directly or transitively, including via
  // `this.<member>` calls) by modified callers, changed constructors/top-level code, or
  // already-flagged removed exported callers in the same file.
  const onlyBeforeNames = new Set(onlyBefore.map((u) => u.name));
  const onlyAfterNames = new Set(onlyAfter.map((u) => u.name));
  const beforeSeedRefs = new Set<string>(changedNonFnBeforeRefs);
  const afterSeedRefs = new Set<string>(changedNonFnAfterRefs);
  for (const name of affectedNames) {
    const bu = beforeMap.get(name);
    const au = afterMap.get(name);
    if (bu) for (const r of bu.referencedIds) beforeSeedRefs.add(r);
    if (au) for (const r of au.referencedIds) afterSeedRefs.add(r);
  }
  for (const bu of onlyBefore) {
    if (bu.exported && !matchedBefore.has(bu.name)) {
      for (const r of bu.referencedIds) beforeSeedRefs.add(r);
    }
  }
  const referencedByModifiedBefore = expandNonExportedRefs(beforeSeedRefs, beforeMap, onlyBeforeNames);
  const referencedByModifiedAfter = expandNonExportedRefs(afterSeedRefs, afterMap, onlyAfterNames);

  // 3. Remaining removed functions/methods
  for (const bu of onlyBefore) {
    if (matchedBefore.has(bu.name)) continue;
    // Non-exported helper that was inlined/replaced in a modified or removed caller in the same file.
    if (!bu.exported && beforeHasExports && referencedByModifiedBefore.has(bu.name)) continue;
    pairs.push({
      file: file.beforePath,
      beforeFile: file.beforePath,
      afterFile: file.afterPath,
      changeKind: "removed",
      beforeName: bu.name,
      displayName: bu.displayName,
      exported: bu.exported || !beforeHasExports,
      beforeText,
      afterText,
      beforeLine: bu.startLine,
    });
  }

  // 4. Remaining added functions/methods
  for (const au of onlyAfter) {
    if (matchedAfter.has(au.name)) continue;
    // Non-exported helper extracted from a modified function in the same file.
    if (!au.exported && afterHasExports && referencedByModifiedAfter.has(au.name)) continue;
    pairs.push({
      file: file.afterPath,
      beforeFile: file.beforePath,
      afterFile: file.afterPath,
      changeKind: "added",
      afterName: au.name,
      displayName: au.displayName,
      exported: au.exported || !afterHasExports,
      beforeText,
      afterText,
      afterLine: au.startLine,
    });
  }

  // 5. If no callable changed, check whether runtime JS outside functions changed
  // (e.g., top-level side effects or module-level statements).
  if (pairs.length === 0 && beforeText !== null && afterText !== null) {
    if (!erasedJsTokensEqual(beforeText, afterText, file.beforePath, file.afterPath)) {
      pairs.push({
        file: file.afterPath,
        beforeFile: file.beforePath,
        afterFile: file.afterPath,
        changeKind: "top-level",
        beforeName: "<module-top-level>",
        afterName: "<module-top-level>",
        displayName: "<module-top-level>",
        exported: true,
        beforeText,
        afterText,
        beforeLine: 1,
        afterLine: 1,
      });
    }
  }

  return pairs;
}
