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
            referencedIds: collectReferencedIds(member),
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
            referencedIds: collectReferencedIds(member),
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
            referencedIds: collectReferencedIds(member),
          });
        }
      }
    }
  }
  return units;
}

function collectTopLevelNonFnTokens(sourceText: string, fileName: string): Map<string, string[]> {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const map = new Map<string, string[]>();
  for (const stmt of sf.statements) {
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && (!d.initializer || (!ts.isArrowFunction(d.initializer) && !ts.isFunctionExpression(d.initializer)))) {
          map.set(d.name.text, scanNormalizedTokens(d.getText(sf)));
        }
      }
    } else if (ts.isTypeAliasDeclaration(stmt)) {
      map.set(stmt.name.text, scanNormalizedTokens(stmt.getText(sf)));
    } else if (ts.isInterfaceDeclaration(stmt)) {
      map.set(stmt.name.text, scanNormalizedTokens(stmt.getText(sf)));
    } else if (ts.isEnumDeclaration(stmt)) {
      map.set(stmt.name.text, scanNormalizedTokens(stmt.getText(sf)));
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      // Track constructor / field changes on the class so class methods see them.
      const nonMethodText = stmt.members
        .filter((m) => ts.isConstructorDeclaration(m) || (ts.isPropertyDeclaration(m) && !(m.initializer && ts.isArrowFunction(m.initializer))))
        .map((m) => m.getText(sf))
        .join("\n");
      map.set(stmt.name.text, scanNormalizedTokens(nonMethodText));
    }
  }
  return map;
}

function tokenJaccard(a: readonly string[], b: readonly string[]): number {
  if (a.length === 0 && b.length === 0) return 1;
  const sa = new Set(a);
  const sb = new Set(b);
  let inter = 0;
  for (const x of sa) if (sb.has(x)) inter += 1;
  const union = sa.size + sb.size - inter;
  return union === 0 ? 0 : inter / union;
}

export function extractChangedCallables(file: ChangedFile): ChangedCallablePair[] {
  const beforeText = file.beforeText;
  const afterText = file.afterText;
  if (beforeText !== null && afterText !== null && beforeText === afterText) return [];

  const beforeUnits = beforeText ? extractCallables(beforeText, file.beforePath) : [];
  const afterUnits = afterText ? extractCallables(afterText, file.afterPath) : [];
  const beforeMap = new Map(beforeUnits.map((u) => [u.name, u]));
  const afterMap = new Map(afterUnits.map((u) => [u.name, u]));

  const beforeHasExports = beforeUnits.some((u) => u.exported);
  const afterHasExports = afterUnits.some((u) => u.exported);

  // Detect changed non-function declarations (consts, types, class fields).
  const beforeNonFns = beforeText ? collectTopLevelNonFnTokens(beforeText, file.beforePath) : new Map<string, string[]>();
  const afterNonFns = afterText ? collectTopLevelNonFnTokens(afterText, file.afterPath) : new Map<string, string[]>();
  const changedSymbols = new Set<string>();
  for (const name of new Set([...beforeNonFns.keys(), ...afterNonFns.keys()])) {
    const bt = beforeNonFns.get(name);
    const at = afterNonFns.get(name);
    if (!bt || !at || !arraysEqual(bt, at)) changedSymbols.add(name);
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

  // Propagate transitive impact within the file (e.g., modified const table or helper).
  const affectedNames = new Set<string>(directlyModified);
  let changed = true;
  while (changed) {
    changed = false;
    for (const [name, au] of afterMap) {
      if (affectedNames.has(name) || !beforeMap.has(name)) continue;
      const bu = beforeMap.get(name)!;
      const clsPrefix = name.includes("__") ? name.slice(0, name.indexOf("__")) : undefined;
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

  // 2. Pair unmatched removed + added callables as renames when strongly similar.
  const onlyBefore = beforeUnits.filter((u) => !afterMap.has(u.name));
  const onlyAfter = afterUnits.filter((u) => !beforeMap.has(u.name));
  const matchedBefore = new Set<string>();
  const matchedAfter = new Set<string>();

  for (const bu of onlyBefore) {
    let best: CallableUnit | undefined;
    let bestScore = 0;
    for (const au of onlyAfter) {
      if (matchedAfter.has(au.name)) continue;
      const sameFamily =
        (bu.kind === "function" || bu.kind === "const-function") ===
        (au.kind === "function" || au.kind === "const-function");
      if (!sameFamily) continue;
      const bodySim = arraysEqual(bu.bodyTokens, au.bodyTokens) ? 1.0 : tokenJaccard(bu.bodyTokens, au.bodyTokens);
      const sigBonus = bu.signatureKey === au.signatureKey ? 0.25 : 0;
      const score = bodySim + sigBonus;
      if (score > bestScore && (bodySim >= 0.5 || (onlyBefore.length === 1 && onlyAfter.length === 1 && bu.signatureKey === au.signatureKey))) {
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

  // Track which private helpers are covered by modified callers in the same file
  // (e.g. extract-function / inline-function refactors).
  const referencedByModifiedAfter = new Set<string>();
  const referencedByModifiedBefore = new Set<string>();
  for (const name of affectedNames) {
    const au = afterMap.get(name);
    const bu = beforeMap.get(name);
    if (au) for (const r of au.referencedIds) referencedByModifiedAfter.add(r);
    if (bu) for (const r of bu.referencedIds) referencedByModifiedBefore.add(r);
  }

  // 3. Remaining removed functions/methods
  for (const bu of onlyBefore) {
    if (matchedBefore.has(bu.name)) continue;
    // Non-exported helper that was inlined into a modified function in the same file.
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
