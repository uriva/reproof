// Git diff extraction and TypeScript function/method pairing for `reproof diff`.
//
// Extracts every changed TypeScript function, const-arrow function, and class
// method/getter across modified `.ts`/`.tsx` files in a git diff range (or
// working tree against a base ref), handling added, removed, renamed, and
// transitively affected functions cleanly.
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync, realpathSync } from "node:fs";
import { isBuiltin } from "node:module";
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import ts from "typescript";
import { collectReferencedIds } from "./desugar-classes.js";
import { resolvePackageImports } from "./libload.js";
import { erasedJsTokensEqual } from "./prove.js";
import { readDiskTsFile, resolveTsConfigPathTargets, resolveTsModuleFile, type VirtualFileReader } from "./resolve-types.js";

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
  /** When a removed unexported helper in `beforeFile` is replaced by a same-name
   *  named import from another module (`afterFile`), stores that target relative path. */
  importedFromFile?: string;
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
  return lower.endsWith(".ts") || lower.endsWith(".tsx") || lower.endsWith(".py");
}

/** Conservative test-file recognition: matches ONLY explicit `__tests__` / `__mocks__` /
 *  `__fixtures__` directory segments OR filenames with an explicit `.test.`, `.tests.`,
 *  `.spec.`, `.specs.`, `-test.`, `-tests.`, `_test.`, `_tests.`, `-spec.`, `-specs.`,
 *  `_spec.`, or `_specs.` suffix right before the TS/JS extension, or standard Python test
 *  filenames (`test_*.py`, `*_test.py`, `conftest.py`). */
export function isTestFilePath(filePath: string): boolean {
  const norm = filePath.replace(/\\/g, "/");
  const segs = norm.split("/").filter((s) => s.length > 0);
  if (segs.length === 0) return false;
  const base = segs[segs.length - 1]!;
  for (let i = 0; i < segs.length - 1; i++) {
    if (/^(?:__tests__|__mocks__|__fixtures__)$/i.test(segs[i]!)) return true;
  }
  if (/\.py$/i.test(base)) {
    if (/^(?:test_.+|.+_test|conftest)\.py$/i.test(base)) return true;
    return segs.slice(0, -1).some((s) => /^(?:tests?|__tests__)$/i.test(s));
  }
  return /^.+[._-](?:test|tests|spec|specs)\.[cm]?[jt]sx?$/i.test(base);
}

function resolveLocalFromBase(absBase: string, r: VirtualFileReader, normCwd: string): string | undefined {
  const direct = resolveTsModuleFile([dirname(absBase)], `./${basename(absBase)}`, r)?.filePath;
  if (direct) return direct;
  const relFromRoot = relative(normCwd, absBase).split(sep).join("/");
  const m = /^(?:dist|build|out|esm|cjs)\/(.+)$/.exec(relFromRoot);
  if (m) {
    for (const prefix of ["src", "lib", ""]) {
      const mapped = prefix ? join(normCwd, prefix, m[1]!) : join(normCwd, m[1]!);
      const hit = resolveTsModuleFile([dirname(mapped)], `./${basename(mapped)}`, r)?.filePath;
      if (hit) return hit;
    }
  }
  return undefined;
}

/** Filter out changed test-only files from `reproof diff` auditing when BOTH before and
 *  after paths satisfy `isTestFilePath` AND no non-test repository file imports/re-exports
 *  them (nor does any ancestor `package.json` expose them as a runtime entrypoint).
 *  Renames between production and test paths are NEVER skipped. */
export function filterAuditableChangedFiles(
  changedFiles: readonly ChangedFile[],
  cwd: string,
  opts?: {
    beforeReadFile?: VirtualFileReader;
    afterReadFile?: VirtualFileReader;
    repoTsFiles?: readonly string[];
    beforeRepoTsFiles?: readonly string[];
  },
): ChangedFile[] {
  const normCwd = resolve(cwd);
  const candidates = changedFiles.filter(
    (f) => isTestFilePath(f.beforePath) && isTestFilePath(f.afterPath),
  );
  if (candidates.length === 0) return [...changedFiles];

  const afterReader: VirtualFileReader = opts?.afterReadFile ?? readDiskTsFile;
  const beforeReader: VirtualFileReader = opts?.beforeReadFile ?? readDiskTsFile;
  const repoFiles = opts?.repoTsFiles ?? listRepoTsFiles(normCwd);
  const beforeRepoFiles = opts?.beforeRepoTsFiles ?? [];

  // Check whether any ancestor `package.json` exposes `absTarget` as a runtime entrypoint.
  const isPkgEntrypoint = (absTarget: string, reader: VirtualFileReader): boolean => {
    let dir = dirname(absTarget);
    for (;;) {
      const pkgText = reader(join(dir, "package.json"));
      if (pkgText !== null) {
        try {
          const pkg = JSON.parse(pkgText) as Record<string, unknown>;
          const targets: string[] = [];
          if (typeof pkg.main === "string") targets.push(pkg.main);
          if (typeof pkg.module === "string") targets.push(pkg.module);
          if (typeof pkg.bin === "string") targets.push(pkg.bin);
          else if (pkg.bin && typeof pkg.bin === "object") collectPackageRuntimeExportTargets(pkg.bin, targets);
          if (pkg.exports !== undefined) collectPackageRuntimeExportTargets(pkg.exports, targets);
          const relFromPkg = relative(dir, absTarget).split(sep).join("/");
          const relStem = relFromPkg.replace(/\.(?:[cm]?tsx?|[cm]?js)$/i, "");
          const relStemNoSrc = relStem.replace(/^(?:src|lib)\//, "");
          for (const t of targets) {
            if (targetPatternMatchesRelStem(t, relStem, relStemNoSrc)) return true;
          }
        } catch {
          // Fail closed on malformed package.json rather than skipping a potentially public entrypoint.
          return true;
        }
      }
      if (dir === normCwd) break;
      const parent = dirname(dir);
      if (parent === dir) break;
      dir = parent;
    }
    return false;
  };

  // Detect whether any enclosing package.json defines `"imports"` or tsconfig.json defines `paths`/`baseUrl`
  // so the fast text prefilter never skips files importing test-named modules via `#...` or path aliases.
  let repoHasHashImports = false;
  let repoHasTsPaths = false;
  const checkedPkgDirs = new Set<string>();
  const inspectAncestors = (absPath: string, reader: VirtualFileReader): void => {
    let dir = dirname(absPath);
    for (;;) {
      const key = `${reader === beforeReader ? "B" : "A"}:${dir}`;
      if (!checkedPkgDirs.has(key)) {
        checkedPkgDirs.add(key);
        const pkgText = reader(join(dir, "package.json"));
        if (pkgText !== null) {
          try {
            const pkg = JSON.parse(pkgText) as Record<string, unknown>;
            if (pkg.imports && typeof pkg.imports === "object") repoHasHashImports = true;
          } catch {
            repoHasHashImports = true;
          }
        }
        const tsText = reader(join(dir, "tsconfig.json"));
        if (tsText !== null && (tsText.includes('"paths"') || tsText.includes('"baseUrl"'))) {
          repoHasTsPaths = true;
        }
      }
      if (dir === normCwd) break;
      const parent = dirname(dir);
      if (parent === dir) break;
      dir = parent;
    }
  };

  const stemsForPath = (p: string): string[] => {
    const segs = p.replace(/\\/g, "/").split("/").filter((s) => s.length > 0);
    const base = segs[segs.length - 1] ?? "";
    const stem = base.replace(/\.[cm]?[jt]sx?$/i, "");
    const out: string[] = [];
    if (stem) out.push(stem);
    if (stem.toLowerCase() === "index" && segs.length >= 2) {
      out.push(segs[segs.length - 2]!);
    }
    return out;
  };

  // Map each abs path known to reach candidate test file(s) -> set of candidate abs paths it reaches.
  const reachesCands = new Map<string, Set<string>>();
  const addReaches = (absPath: string, cands: Iterable<string>): boolean => {
    let cur = reachesCands.get(absPath);
    let grew = false;
    if (!cur) {
      cur = new Set<string>();
      reachesCands.set(absPath, cur);
    }
    for (const c of cands) {
      if (!cur.has(c)) {
        cur.add(c);
        grew = true;
      }
    }
    return grew;
  };

  const initialFrontier = new Set<string>();
  for (const f of candidates) {
    const bAbs = resolve(normCwd, f.beforePath);
    const aAbs = resolve(normCwd, f.afterPath);
    addReaches(bAbs, [bAbs]);
    addReaches(aAbs, [aAbs]);
    initialFrontier.add(bAbs);
    initialFrontier.add(aAbs);
    inspectAncestors(aAbs, afterReader);
    inspectAncestors(bAbs, beforeReader);
  }

  // Build deduplicated scan entries across HEAD, BEFORE, and changedFiles (including BOTH
  // non-test files and test-named files so transitive chains prod -> a-test -> b-test are traced).
  interface ScanEntry {
    rel: string;
    abs: string;
    isTest: boolean;
    text: string;
    reader: VirtualFileReader;
    fallbackReader: VirtualFileReader;
    parsedSpecs?: string[];
  }
  const scanEntries: ScanEntry[] = [];
  const seenEntryKeys = new Set<string>();
  const pushScanEntry = (
    rel: string,
    abs: string,
    text: string | null,
    reader: VirtualFileReader,
    fallbackReader: VirtualFileReader,
    tag: "A" | "B",
  ): void => {
    if (text === null) return;
    const key = `${tag}:${abs}`;
    if (seenEntryKeys.has(key)) return;
    seenEntryKeys.add(key);
    scanEntries.push({ rel, abs, isTest: isTestFilePath(rel), text, reader, fallbackReader });
  };

  for (const rel of repoFiles) {
    const absF = resolve(normCwd, rel);
    pushScanEntry(rel, absF, afterReader(absF), afterReader, beforeReader, "A");
  }
  for (const rel of beforeRepoFiles) {
    const absF = resolve(normCwd, rel);
    pushScanEntry(rel, absF, beforeReader(absF), beforeReader, afterReader, "B");
  }
  for (const f of changedFiles) {
    if (f.afterText !== null) {
      pushScanEntry(f.afterPath, resolve(normCwd, f.afterPath), f.afterText, afterReader, beforeReader, "A");
    }
    if (f.beforeText !== null) {
      pushScanEntry(f.beforePath, resolve(normCwd, f.beforePath), f.beforeText, beforeReader, afterReader, "B");
    }
  }

  const extractModuleSpecifiers = (entry: ScanEntry): string[] => {
    if (entry.parsedSpecs !== undefined) return entry.parsedSpecs;
    const specs: string[] = [];
    const sf = ts.createSourceFile(entry.abs, entry.text, ts.ScriptTarget.Latest, true);
    const walk = (n: ts.Node): void => {
      if (ts.isImportDeclaration(n) && ts.isStringLiteral(n.moduleSpecifier)) {
        specs.push(n.moduleSpecifier.text);
        return;
      }
      if (ts.isExportDeclaration(n) && n.moduleSpecifier && ts.isStringLiteral(n.moduleSpecifier)) {
        specs.push(n.moduleSpecifier.text);
        return;
      }
      if (
        ts.isImportEqualsDeclaration(n) &&
        ts.isExternalModuleReference(n.moduleReference) &&
        ts.isStringLiteral(n.moduleReference.expression)
      ) {
        specs.push(n.moduleReference.expression.text);
        return;
      }
      if (
        ts.isCallExpression(n) &&
        ((ts.isIdentifier(n.expression) && n.expression.text === "require") ||
          n.expression.kind === ts.SyntaxKind.ImportKeyword) &&
        n.arguments.length >= 1 &&
        (ts.isStringLiteral(n.arguments[0]!) || ts.isNoSubstitutionTemplateLiteral(n.arguments[0]!))
      ) {
        specs.push(n.arguments[0]!.text);
        return;
      }
      ts.forEachChild(n, walk);
    };
    walk(sf);
    entry.parsedSpecs = specs;
    return specs;
  };

  const resolveSpecToAbs = (
    dirF: string,
    spec: string,
    reader: VirtualFileReader,
    fallbackReader: VirtualFileReader,
  ): string[] => {
    const hits: string[] = [];
    const tryReader = (r: VirtualFileReader): void => {
      if (spec.startsWith("#")) {
        try {
          const pkgHit = resolvePackageImports(spec, dirF, {
            readFile: r,
            resolveLocal: (absBase) => resolveLocalFromBase(absBase, r, normCwd),
          });
          if (pkgHit.kind === "file") {
            hits.push(resolve(pkgHit.entryFile));
            return;
          }
        } catch {
          // fall through to optional #/ root-relative fallback below
        }
      }
      const relHit = resolveTsModuleFile([dirF], spec, r);
      if (relHit) {
        hits.push(resolve(relHit.filePath));
        return;
      }
      if (spec.startsWith("@/") || spec.startsWith("~/") || spec.startsWith("#/")) {
        const stripped = `./${spec.slice(2)}`;
        const aliasHit = resolveTsModuleFile([normCwd, join(normCwd, "src")], stripped, r);
        if (aliasHit) {
          hits.push(resolve(aliasHit.filePath));
          return;
        }
      }
      if (!spec.startsWith(".") && !spec.startsWith("/") && !spec.startsWith("#") && !spec.startsWith("node:") && !isBuiltin(spec)) {
        const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(dirF, spec, r);
        for (const target of [...pathTargets, ...baseUrlTargets]) {
          const pHit = resolveLocalFromBase(target, r, normCwd);
          if (pHit) {
            hits.push(resolve(pHit));
            return;
          }
        }
      }
    };
    tryReader(reader);
    if (hits.length === 0 && fallbackReader !== reader) tryReader(fallbackReader);
    return hits;
  };

  const importedCandAbs = new Set<string>();
  const resolvedSpecCache = new Map<string, string[]>();

  // Fixed-point reverse propagation: trace imports upward from candidate test files
  // through any test-named intermediates so `prod -> a-test -> b-test` (or `#...` / `tsconfig` paths)
  // always marks `b-test` as production-reachable.
  let frontier = initialFrontier;
  for (let iter = 0; iter < 16 && frontier.size > 0; iter++) {
    const frontierStems = new Set<string>();
    for (const fAbs of frontier) {
      for (const st of stemsForPath(fAbs)) frontierStems.add(st);
    }
    const stemArr = [...frontierStems];
    const nextFrontier = new Set<string>();

    for (const entry of scanEntries) {
      const txt = entry.text;
      const mayMatch =
        stemArr.some((st) => txt.includes(st)) ||
        txt.includes("__tests__") ||
        txt.includes("__mocks__") ||
        txt.includes("__fixtures__") ||
        (repoHasHashImports && txt.includes("#")) ||
        (repoHasTsPaths && (txt.includes("from ") || txt.includes("require(") || txt.includes("import(")));
      if (!mayMatch) continue;

      const specs = extractModuleSpecifiers(entry);
      if (specs.length === 0) continue;
      const dirF = dirname(entry.abs);
      const rTag = entry.reader === beforeReader ? "B" : "A";
      for (const spec of specs) {
        const cacheKey = `${rTag}:${dirF}::${spec}`;
        let targets = resolvedSpecCache.get(cacheKey);
        if (!targets) {
          targets = resolveSpecToAbs(dirF, spec, entry.reader, entry.fallbackReader);
          resolvedSpecCache.set(cacheKey, targets);
        }
        for (const tAbs of targets) {
          const reached = reachesCands.get(tAbs);
          if (!reached) continue;
          if (!entry.isTest) {
            for (const c of reached) importedCandAbs.add(c);
          } else {
            if (isPkgEntrypoint(entry.abs, entry.reader) || isPkgEntrypoint(entry.abs, entry.fallbackReader)) {
              for (const c of reached) importedCandAbs.add(c);
            }
            if (addReaches(entry.abs, reached)) {
              nextFrontier.add(entry.abs);
              inspectAncestors(entry.abs, entry.reader);
            }
          }
        }
      }
    }
    frontier = nextFrontier;
  }

  return changedFiles.filter((f) => {
    if (!isTestFilePath(f.beforePath) || !isTestFilePath(f.afterPath)) return true;
    const bAbs = resolve(normCwd, f.beforePath);
    const aAbs = resolve(normCwd, f.afterPath);
    if (importedCandAbs.has(bAbs) || importedCandAbs.has(aAbs)) return true;
    if (isPkgEntrypoint(aAbs, afterReader) || isPkgEntrypoint(bAbs, beforeReader)) return true;
    return false;
  });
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

function unwrapConstObjectLiteral(expr: ts.Expression): ts.ObjectLiteralExpression | undefined {
  let cur: ts.Expression = expr;
  for (;;) {
    if (ts.isParenthesizedExpression(cur) || ts.isSatisfiesExpression(cur)) {
      cur = cur.expression;
      continue;
    }
    if (
      ts.isAsExpression(cur) &&
      ts.isTypeReferenceNode(cur.type) &&
      ts.isIdentifier(cur.type.typeName) &&
      cur.type.typeName.text === "const"
    ) {
      cur = cur.expression;
      continue;
    }
    break;
  }
  return ts.isObjectLiteralExpression(cur) ? cur : undefined;
}

interface ExtractedObjectLiteralInfo {
  objName: string;
  obj: ts.ObjectLiteralExpression;
  callables: Array<{
    propName: string;
    kind: "method" | "getter";
    form: "method" | "arrow" | "fn-expr" | "getter";
    node: ts.ObjectLiteralElementLike;
    body: ts.Block | ts.Expression;
    params: readonly ts.ParameterDeclaration[];
    retType: ts.TypeNode | undefined;
  }>;
  nonCallableProps: ts.ObjectLiteralElementLike[];
}

/** Extract callable members from a top-level `const obj = { ... }` object literal
 *  when it has >= 1 identifier-named method/getter/function-property, no spreads,
 *  and no duplicate property names. Returns `undefined` for plain data objects or
 *  ambiguous/spread literals so they remain ordinary non-fn declarations. */
function analyzeConstObjectLiteral(
  stmt: ts.VariableStatement,
  decl: ts.VariableDeclaration,
): ExtractedObjectLiteralInfo | undefined {
  if ((stmt.declarationList.flags & ts.NodeFlags.Const) === 0) return undefined;
  if (!ts.isIdentifier(decl.name) || !decl.initializer) return undefined;
  const obj = unwrapConstObjectLiteral(decl.initializer);
  if (!obj) return undefined;

  const callables: ExtractedObjectLiteralInfo["callables"] = [];
  const nonCallableProps: ts.ObjectLiteralElementLike[] = [];
  const seenNames = new Set<string>();
  const propKeyOf = (name: ts.PropertyName | undefined): string | undefined => {
    if (!name) return undefined;
    if (ts.isIdentifier(name)) return name.text;
    if (ts.isStringLiteral(name) || ts.isNoSubstitutionTemplateLiteral(name) || ts.isNumericLiteral(name)) return name.text;
    return undefined;
  };

  for (const prop of obj.properties) {
    if (ts.isSpreadAssignment(prop)) return undefined;
    if ("name" in prop && prop.name && ts.isComputedPropertyName(prop.name)) return undefined;
    if (ts.isMethodDeclaration(prop) && prop.body && ts.isIdentifier(prop.name) && !prop.asteriskToken) {
      if (seenNames.has(prop.name.text)) return undefined;
      seenNames.add(prop.name.text);
      callables.push({
        propName: prop.name.text,
        kind: "method",
        form: "method",
        node: prop,
        body: prop.body,
        params: prop.parameters,
        retType: prop.type,
      });
    } else if (
      ts.isPropertyAssignment(prop) &&
      ts.isIdentifier(prop.name) &&
      (ts.isArrowFunction(prop.initializer) || (ts.isFunctionExpression(prop.initializer) && !prop.initializer.asteriskToken))
    ) {
      if (seenNames.has(prop.name.text)) return undefined;
      seenNames.add(prop.name.text);
      const fn = prop.initializer;
      callables.push({
        propName: prop.name.text,
        kind: "method",
        form: ts.isArrowFunction(fn) ? "arrow" : "fn-expr",
        node: prop,
        body: fn.body,
        params: fn.parameters,
        retType: fn.type,
      });
    } else {
      const pName =
        (ts.isPropertyAssignment(prop) ||
          ts.isShorthandPropertyAssignment(prop) ||
          ts.isSetAccessorDeclaration(prop) ||
          ts.isMethodDeclaration(prop) ||
          ts.isGetAccessorDeclaration(prop))
          ? propKeyOf(prop.name)
          : undefined;
      if (pName) {
        if (seenNames.has(pName)) return undefined;
        seenNames.add(pName);
      }
      nonCallableProps.push(prop);
    }
  }

  if (callables.length === 0) return undefined;
  return { objName: decl.name.text, obj, callables, nonCallableProps };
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
        if (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) {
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
          continue;
        }
        const objInfo = analyzeConstObjectLiteral(stmt, decl);
        if (objInfo) {
          const objExported = stmtExported || reExportedNames.has(objInfo.objName);
          for (const c of objInfo.callables) {
            units.push({
              name: `${objInfo.objName}__${c.propName}`,
              displayName: `${objInfo.objName}.${c.propName}`,
              kind: c.kind,
              exported: objExported,
              startLine: lineOf(c.node.getStart(sf)),
              endLine: lineOf(c.node.getEnd()),
              normalizedTokens: scanNormalizedTokens(c.node.getText(sf)),
              bodyTokens: scanNormalizedTokens(c.body.getText(sf)),
              signatureKey: signatureKeyOf(c.params, c.retType, sf),
              referencedIds: collectReferencedIds(c.node),
            });
          }
        }
      }
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      const clsName = stmt.name.text;
      const clsExported = hasExportModifier(stmt) || reExportedNames.has(clsName);
      const instanceMemberNames = new Set<string>();
      const staticMemberNames = new Set<string>();
      for (const member of stmt.members) {
        const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
        const isCallableMember =
          (ts.isMethodDeclaration(member) && member.body && ts.isIdentifier(member.name)) ||
          (ts.isGetAccessorDeclaration(member) && member.body && ts.isIdentifier(member.name)) ||
          (ts.isPropertyDeclaration(member) && ts.isIdentifier(member.name) && member.initializer && ts.isArrowFunction(member.initializer));
        if (!isCallableMember) continue;
        if (isStatic) staticMemberNames.add(member.name.text);
        else instanceMemberNames.add(member.name.text);
      }
      const disambiguatedStaticNames = new Set<string>();
      for (const mName of staticMemberNames) {
        if (instanceMemberNames.has(mName)) disambiguatedStaticNames.add(mName);
      }
      const memberUnitName = (mName: string, isStatic: boolean): { name: string; displayName: string } =>
        isStatic && instanceMemberNames.has(mName)
          ? { name: `${clsName}__static__${mName}`, displayName: `${clsName}.static.${mName}` }
          : { name: `${clsName}__${mName}`, displayName: `${clsName}.${mName}` };
      for (const member of stmt.members) {
        if (ts.isMethodDeclaration(member) && member.body && ts.isIdentifier(member.name)) {
          const mName = member.name.text;
          const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
          const isPrivate = hasModifier(member, ts.SyntaxKind.PrivateKeyword);
          const names = memberUnitName(mName, isStatic);
          units.push({
            name: names.name,
            displayName: names.displayName,
            kind: isStatic ? "static-method" : "method",
            exported: clsExported && !isPrivate,
            startLine: lineOf(member.getStart(sf)),
            endLine: lineOf(member.getEnd()),
            normalizedTokens: scanNormalizedTokens(member.getText(sf)),
            bodyTokens: scanNormalizedTokens(member.body.getText(sf)),
            signatureKey: signatureKeyOf(member.parameters, member.type, sf),
            referencedIds: collectReferencedIds(member, undefined, undefined, clsName, disambiguatedStaticNames, isStatic),
          });
        } else if (ts.isGetAccessorDeclaration(member) && member.body && ts.isIdentifier(member.name)) {
          const gName = member.name.text;
          const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
          const isPrivate = hasModifier(member, ts.SyntaxKind.PrivateKeyword);
          const names = memberUnitName(gName, isStatic);
          units.push({
            name: names.name,
            displayName: names.displayName,
            kind: isStatic ? "static-method" : "getter",
            exported: clsExported && !isPrivate,
            startLine: lineOf(member.getStart(sf)),
            endLine: lineOf(member.getEnd()),
            normalizedTokens: scanNormalizedTokens(member.getText(sf)),
            bodyTokens: scanNormalizedTokens(member.body.getText(sf)),
            signatureKey: signatureKeyOf([], member.type, sf),
            referencedIds: collectReferencedIds(member, undefined, undefined, clsName, disambiguatedStaticNames, isStatic),
          });
        } else if (
          ts.isPropertyDeclaration(member) &&
          ts.isIdentifier(member.name) &&
          member.initializer &&
          ts.isArrowFunction(member.initializer)
        ) {
          const mName = member.name.text;
          const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
          const isPrivate = hasModifier(member, ts.SyntaxKind.PrivateKeyword);
          const names = memberUnitName(mName, isStatic);
          units.push({
            name: names.name,
            displayName: names.displayName,
            kind: isStatic ? "static-method" : "method",
            exported: clsExported && !isPrivate,
            startLine: lineOf(member.getStart(sf)),
            endLine: lineOf(member.getEnd()),
            normalizedTokens: scanNormalizedTokens(member.getText(sf)),
            bodyTokens: scanNormalizedTokens(member.initializer.body.getText(sf)),
            signatureKey: signatureKeyOf(member.initializer.parameters, member.initializer.type, sf),
            referencedIds: collectReferencedIds(member, undefined, undefined, clsName, disambiguatedStaticNames, isStatic),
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
  node?: ts.Node;
  classFieldOwner?: string;
  isStatic?: boolean;
  setterAccessorNames?: Set<string>;
  hasComputedHeaderMember?: boolean;
}

interface ConstructorDeclInfo {
  tokens: string[];
  paramTokens: string[];
  statements: Array<{ stmt: ts.Statement; tokens: string[] }>;
  sf: ts.SourceFile;
  node?: ts.Node;
  referencedIds: Set<string>;
  setterNames: Set<string>;
}

interface ObjectLiteralShapeInfo {
  tokens: string[];
  exported: boolean;
  referencedIds: Set<string>;
  line: number;
}

interface TopLevelNonFnCollection {
  decls: Map<string, NonFnDeclInfo>;
  typeOnlyDecls: Map<string, string[]>;
  constructors: Map<string, ConstructorDeclInfo>;
  objectLiteralShapes: Map<string, ObjectLiteralShapeInfo>;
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
  const typeOnlyDecls = new Map<string, string[]>();
  const constructors = new Map<string, ConstructorDeclInfo>();
  const objectLiteralShapes = new Map<string, ObjectLiteralShapeInfo>();
  const reExportedNames = new Set<string>();
  const exportSurfaceByLocal = new Map<string, string[]>();
  const addExportTag = (localName: string, tag: string): void => {
    reExportedNames.add(localName);
    const arr = exportSurfaceByLocal.get(localName);
    if (arr) arr.push(tag);
    else exportSurfaceByLocal.set(localName, [tag]);
  };
  for (const stmt of sf.statements) {
    if (ts.isExportDeclaration(stmt) && !stmt.isTypeOnly && !stmt.moduleSpecifier && stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
      for (const el of stmt.exportClause.elements) {
        if (el.isTypeOnly) continue;
        const localName = (el.propertyName ?? el.name).text;
        addExportTag(localName, `export:${el.name.text}`);
      }
    } else if (ts.isExportAssignment(stmt) && ts.isIdentifier(stmt.expression)) {
      addExportTag(stmt.expression.text, stmt.isExportEquals ? "export=" : "export-default");
    }
  }
  let topExprIdx = 0;
  for (const stmt of sf.statements) {
    if (ts.isVariableStatement(stmt)) {
      const stmtExported = hasExportModifier(stmt);
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name)) continue;
        if (d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))) continue;
        const objInfo = analyzeConstObjectLiteral(stmt, d);
        if (objInfo) {
          const shapeParts: string[] = [];
          const shapeRefs = new Set<string>();
          if (stmtExported) shapeParts.push("export-const");
          const expTags = exportSurfaceByLocal.get(objInfo.objName);
          if (expTags) shapeParts.push(...[...expTags].sort());
          if (d.type) {
            shapeParts.push(d.type.getText(sf));
            collectReferencedIds(d.type, shapeRefs);
          }
          if (d.initializer && ts.isSatisfiesExpression(d.initializer)) {
            shapeParts.push(`satisfies ${d.initializer.type.getText(sf)}`);
            collectReferencedIds(d.initializer.type, shapeRefs);
          }
          for (const p of objInfo.nonCallableProps) {
            shapeParts.push(p.getText(sf));
            collectReferencedIds(p, shapeRefs);
          }
          const tokens = scanNormalizedTokens(shapeParts.join("\n"));
          objectLiteralShapes.set(objInfo.objName, {
            tokens,
            exported: stmtExported || reExportedNames.has(objInfo.objName),
            referencedIds: shapeRefs,
            line: sf.getLineAndCharacterOfPosition(d.getStart(sf)).line + 1,
          });
          map.set(objInfo.objName, { tokens, referencedIds: shapeRefs, node: d });
          continue;
        }
        map.set(d.name.text, {
          tokens: scanNormalizedTokens(d.getText(sf)),
          referencedIds: collectReferencedIds(d),
          node: d,
        });
      }
    } else if (ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt)) {
      const toks = scanNormalizedTokens(stmt.getText(sf));
      const prev = typeOnlyDecls.get(stmt.name.text);
      if (prev) prev.push(...toks);
      else typeOnlyDecls.set(stmt.name.text, toks);
    } else if (ts.isEnumDeclaration(stmt)) {
      map.set(stmt.name.text, {
        tokens: scanNormalizedTokens(stmt.getText(sf)),
        referencedIds: collectReferencedIds(stmt),
        node: stmt,
      });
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
      const setterAccessorNames = new Set<string>();
      let hasComputedHeaderMember = false;
      for (const m of stmt.members) {
        if (ts.isSetAccessorDeclaration(m)) {
          const sn = propMemberName(m.name);
          if (sn) {
            setterNames.add(sn);
            setterAccessorNames.add(sn);
          } else {
            hasComputedHeaderMember = true;
          }
        } else if (ts.isPropertyDeclaration(m) && hasModifier(m, ts.SyntaxKind.AccessorKeyword)) {
          const pn = propMemberName(m.name);
          if (pn) setterAccessorNames.add(pn);
          else hasComputedHeaderMember = true;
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
              node: m,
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
          const isStatic = hasModifier(m, ts.SyntaxKind.StaticKeyword);
          if (propName && !hasModifier(m, ts.SyntaxKind.AccessorKeyword)) {
            const baseKey = `${clsName}__${propName}`;
            const fieldKey = isStatic && map.has(baseKey) ? `${clsName}__static__${propName}` : baseKey;
            map.set(fieldKey, {
              tokens: scanNormalizedTokens(m.getText(sf)),
              referencedIds: collectReferencedIds(m, undefined, undefined, clsName, undefined, isStatic),
              node: m,
              classFieldOwner: clsName,
              isStatic,
            });
          } else {
            if (!propName) hasComputedHeaderMember = true;
            headerParts.push(m.getText(sf));
            collectReferencedIds(m, headerRefs, undefined, clsName);
          }
        } else if (
          (ts.isMethodDeclaration(m) && m.body && ts.isIdentifier(m.name)) ||
          (ts.isGetAccessorDeclaration(m) && m.body && ts.isIdentifier(m.name)) ||
          (ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name) && m.initializer && ts.isArrowFunction(m.initializer))
        ) {
          // Extracted separately as CallableUnit(s) in `extractCallables`.
        } else {
          // Setters, computed-name methods/getters/arrows, auto-accessors, etc.
          if (m.name && !propMemberName(m.name)) hasComputedHeaderMember = true;
          headerParts.push(m.getText(sf));
          collectReferencedIds(m, headerRefs, undefined, clsName);
        }
      }
      map.set(clsName, {
        tokens: scanNormalizedTokens(headerParts.join("\n")),
        referencedIds: headerRefs,
        node: stmt,
        ...(setterAccessorNames.size > 0 ? { setterAccessorNames } : {}),
        ...(hasComputedHeaderMember ? { hasComputedHeaderMember: true } : {}),
      });
    } else if (ts.isExportAssignment(stmt) || ts.isExpressionStatement(stmt)) {
      const key = ts.isExportAssignment(stmt) ? "<export-default>" : `<top-expr:${topExprIdx++}>`;
      map.set(key, {
        tokens: scanNormalizedTokens(stmt.getText(sf)),
        referencedIds: collectReferencedIds(stmt),
        node: stmt,
      });
    }
  }
  return { decls: map, typeOnlyDecls, constructors, objectLiteralShapes };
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

function memberSuffixOf(unitName: string): string | undefined {
  const idx = unitName.indexOf("__");
  if (idx <= 0) return undefined;
  const rest = unitName.slice(idx + 2);
  if (rest.startsWith("static__")) return rest.slice("static__".length);
  return rest;
}

/** Collect same-file `class Sub extends Base` inheritance edges (`sub -> base`). */
function collectSameFileClassInheritance(
  sourceText: string | null,
  fileName: string,
): Map<string, string> {
  const out = new Map<string, string>();
  if (!sourceText) return out;
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  for (const stmt of sf.statements) {
    if (!ts.isClassDeclaration(stmt) || !stmt.name || !stmt.heritageClauses) continue;
    for (const hc of stmt.heritageClauses) {
      if (hc.token !== ts.SyntaxKind.ExtendsKeyword) continue;
      for (const t of hc.types) {
        if (ts.isIdentifier(t.expression)) {
          out.set(stmt.name.text, t.expression.text);
        }
      }
    }
  }
  return out;
}

function collectAncestorBases(clsName: string, baseBySub: ReadonlyMap<string, string>): string[] {
  const out: string[] = [];
  const seen = new Set<string>([clsName]);
  let cur = baseBySub.get(clsName);
  while (cur && !seen.has(cur)) {
    seen.add(cur);
    out.push(cur);
    cur = baseBySub.get(cur);
  }
  return out;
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
  const emptyCol: TopLevelNonFnCollection = {
    decls: new Map(),
    typeOnlyDecls: new Map(),
    constructors: new Map(),
    objectLiteralShapes: new Map(),
  };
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
  for (const name of new Set([...beforeNonFnCol.typeOnlyDecls.keys(), ...afterNonFnCol.typeOnlyDecls.keys()])) {
    const bToks = beforeNonFnCol.typeOnlyDecls.get(name);
    const aToks = afterNonFnCol.typeOnlyDecls.get(name);
    if (!bToks || !aToks || !arraysEqual(bToks, aToks)) {
      changedSymbols.add(name);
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

  // Track which `const` object literals had any member added, removed, or modified so
  // external callers referencing `obj.method(...)` (which reference `obj`, not `obj__method`)
  // are also propagated transitively without spuriously dragging in untouched sibling methods of `obj`.
  const objectLiteralOwners = new Set<string>([
    ...beforeNonFnCol.objectLiteralShapes.keys(),
    ...afterNonFnCol.objectLiteralShapes.keys(),
  ]);
  const changedObjectLiteralOwners = new Set<string>();
  const changedStaticOwners = new Set<string>();
  const markIfObjOrStaticOwner = (unitName: string): void => {
    const idx = unitName.indexOf("__");
    if (idx > 0) {
      const owner = unitName.slice(0, idx);
      if (objectLiteralOwners.has(owner)) changedObjectLiteralOwners.add(owner);
      const u = afterMap.get(unitName) ?? beforeMap.get(unitName);
      if (u && u.kind === "static-method") changedStaticOwners.add(owner);
    }
  };
  for (const name of directlyModified) markIfObjOrStaticOwner(name);
  for (const name of beforeMap.keys()) if (!afterMap.has(name)) markIfObjOrStaticOwner(name);
  for (const name of afterMap.keys()) if (!beforeMap.has(name)) markIfObjOrStaticOwner(name);

  // Track same-file `class Sub extends Base` edges so inherited `this.m()` / `super.m()`
  // calls and subclass overrides of `Base.m()` propagate accurately.
  const beforeBaseBySub = collectSameFileClassInheritance(beforeText, file.beforePath);
  const afterBaseBySub = collectSameFileClassInheritance(afterText, file.afterPath);
  const allBaseBySub = new Map<string, string>([...beforeBaseBySub, ...afterBaseBySub]);
  const expandInheritanceRef = (r: string, ownerCls?: string): string[] => {
    const out = [r];
    if (!ownerCls) return out;
    const superStaticPrefix = `${ownerCls}__superstatic__`;
    if (r.startsWith(superStaticPrefix)) {
      const m = r.slice(superStaticPrefix.length);
      for (const anc of collectAncestorBases(ownerCls, allBaseBySub)) {
        out.push(`${anc}__static__${m}`, `${anc}__${m}`);
      }
      return out;
    }
    const superPrefix = `${ownerCls}__super__`;
    if (r.startsWith(superPrefix)) {
      const m = r.slice(superPrefix.length);
      for (const anc of collectAncestorBases(ownerCls, allBaseBySub)) {
        out.push(`${anc}__${m}`);
      }
      return out;
    }
    const selfStaticPrefix = `${ownerCls}__static__`;
    if (r.startsWith(selfStaticPrefix) && !afterMap.has(r) && !beforeMap.has(r)) {
      const m = r.slice(selfStaticPrefix.length);
      for (const anc of collectAncestorBases(ownerCls, allBaseBySub)) {
        out.push(`${anc}__static__${m}`, `${anc}__${m}`);
      }
      return out;
    }
    const selfPrefix = `${ownerCls}__`;
    if (r.startsWith(selfPrefix) && !afterMap.has(r) && !beforeMap.has(r)) {
      const m = r.slice(selfPrefix.length);
      for (const anc of collectAncestorBases(ownerCls, allBaseBySub)) {
        out.push(`${anc}__${m}`, `${anc}__static__${m}`);
      }
    }
    return out;
  };
  // If a subclass overrides `m` and `Sub__m` changed/was added/was removed, `Base.run()`
  // calling `this.m()` is also affected at runtime on `Sub` instances.
  const propagateOverrideToBase = (unitName: string): void => {
    const u = afterMap.get(unitName) ?? beforeMap.get(unitName);
    const subCls = u ? classPrefixOf(u) : undefined;
    const m = memberSuffixOf(unitName);
    if (!subCls || !m) return;
    for (const anc of collectAncestorBases(subCls, allBaseBySub)) {
      changedSymbols.add(`${anc}__${m}`);
      if (u?.kind === "static-method") changedSymbols.add(`${anc}__static__${m}`);
    }
  };
  for (const name of directlyModified) propagateOverrideToBase(name);
  for (const name of beforeMap.keys()) if (!afterMap.has(name)) propagateOverrideToBase(name);
  for (const name of afterMap.keys()) if (!beforeMap.has(name)) propagateOverrideToBase(name);
  // Propagate changed/added/removed non-callable subclass members (fields, setters, auto-accessors,
  // computed members, constructors) up to ancestor bases so base methods reading `this.<m>` are extracted.
  for (const key of new Set([...beforeNonFns.keys(), ...afterNonFns.keys()])) {
    const bInfo = beforeNonFns.get(key);
    const aInfo = afterNonFns.get(key);
    if (bInfo && aInfo && arraysEqual(bInfo.tokens, aInfo.tokens)) continue;
    const owner = bInfo?.classFieldOwner ?? aInfo?.classFieldOwner;
    if (owner) {
      const m = memberSuffixOf(key);
      if (m) {
        for (const anc of collectAncestorBases(owner, allBaseBySub)) {
          changedSymbols.add(`${anc}__${m}`);
          if (bInfo?.isStatic || aInfo?.isStatic) changedSymbols.add(`${anc}__static__${m}`);
        }
      }
    } else if (allBaseBySub.has(key)) {
      const ancs = collectAncestorBases(key, allBaseBySub);
      for (const sn of new Set([...(bInfo?.setterAccessorNames ?? []), ...(aInfo?.setterAccessorNames ?? [])])) {
        for (const anc of ancs) changedSymbols.add(`${anc}__${sn}`);
      }
      if (bInfo?.hasComputedHeaderMember || aInfo?.hasComputedHeaderMember) {
        for (const anc of ancs) changedSymbols.add(`${anc}__*`);
      }
    }
  }
  for (const subCls of allBaseBySub.keys()) {
    const bCtor = beforeNonFnCol.constructors.get(subCls);
    const aCtor = afterNonFnCol.constructors.get(subCls);
    if ((!bCtor && !aCtor) || (bCtor && aCtor && arraysEqual(bCtor.tokens, aCtor.tokens))) continue;
    const ancs = collectAncestorBases(subCls, allBaseBySub);
    const prefix = `${subCls}__`;
    for (const r of new Set([...(bCtor?.referencedIds ?? []), ...(aCtor?.referencedIds ?? [])])) {
      if (r.startsWith(prefix)) {
        const suffix = r.slice(prefix.length);
        for (const anc of ancs) changedSymbols.add(`${anc}__${suffix}`);
      }
    }
  }

  // Propagate transitive impact within the file (e.g., modified const table, field, or helper).
  const affectedNames = new Set<string>(directlyModified);
  let changed = true;
  while (changed) {
    changed = false;
    for (const [name, au] of afterMap) {
      if (affectedNames.has(name) || !beforeMap.has(name)) continue;
      const bu = beforeMap.get(name)!;
      const clsPrefix = classPrefixOf(au);
      const refsChangedOwner =
        [...au.referencedIds].some((r) => (changedObjectLiteralOwners.has(r) || changedStaticOwners.has(r)) && r !== clsPrefix) ||
        [...bu.referencedIds].some((r) => (changedObjectLiteralOwners.has(r) || changedStaticOwners.has(r)) && r !== clsPrefix);
      const refsChanged =
        (clsPrefix && changedSymbols.has(clsPrefix)) ||
        refsChangedOwner ||
        [...au.referencedIds].some((r) => expandInheritanceRef(r, clsPrefix).some((x) => changedSymbols.has(x))) ||
        [...bu.referencedIds].some((r) => expandInheritanceRef(r, clsPrefix).some((x) => changedSymbols.has(x)));
      if (refsChanged) {
        affectedNames.add(name);
        changedSymbols.add(name);
        markIfObjOrStaticOwner(name);
        propagateOverrideToBase(name);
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

  // 4b. If any extracted `const` object literal changed its non-callable properties
  // (e.g. data fields, setters, computed props, or export surface), emit an explicit
  // top-level entry so non-method edits on an object literal can never be dropped.
  if (beforeText !== null && afterText !== null) {
    for (const objName of new Set([
      ...beforeNonFnCol.objectLiteralShapes.keys(),
      ...afterNonFnCol.objectLiteralShapes.keys(),
    ])) {
      const bShape = beforeNonFnCol.objectLiteralShapes.get(objName);
      const aShape = afterNonFnCol.objectLiteralShapes.get(objName);
      if (bShape && aShape && arraysEqual(bShape.tokens, aShape.tokens) && bShape.exported === aShape.exported) {
        continue;
      }
      pairs.push({
        file: file.afterPath,
        beforeFile: file.beforePath,
        afterFile: file.afterPath,
        changeKind: "top-level",
        beforeName: `${objName} (object properties)`,
        afterName: `${objName} (object properties)`,
        displayName: `${objName} (object properties)`,
        exported: Boolean(bShape?.exported || aShape?.exported || !afterHasExports),
        beforeText,
        afterText,
        beforeLine: bShape?.line ?? 1,
        afterLine: aShape?.line ?? 1,
      });
    }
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

/** List all target `.ts`/`.tsx` files in the git repo at `ref` (or working tree when `ref` is omitted). */
export function listRepoTsFiles(cwd: string, ref?: string): string[] {
  const absCwd = resolve(cwd);
  if (ref) {
    const res = runGit(absCwd, ["ls-tree", "-r", "--name-only", "-z", ref]);
    if (!res.ok) return [];
    return res.stdout.split("\0").filter((p) => p.length > 0 && isTargetTsFile(p));
  }
  const seen = new Set<string>();
  for (const args of [["ls-files", "-z"], ["ls-files", "--others", "--exclude-standard", "-z"]]) {
    const res = runGit(absCwd, args);
    if (!res.ok) continue;
    for (const p of res.stdout.split("\0")) {
      if (p.length > 0 && isTargetTsFile(p)) seen.add(p);
    }
  }
  return [...seen];
}

function unwrapPureExpr(expr: ts.Expression): ts.Expression {
  let e = expr;
  for (;;) {
    if (
      ts.isParenthesizedExpression(e) ||
      ts.isAsExpression(e) ||
      ts.isSatisfiesExpression(e) ||
      ts.isTypeAssertionExpression(e) ||
      ts.isNonNullExpression(e)
    ) {
      e = e.expression;
      continue;
    }
    break;
  }
  return e;
}

function isObjectCreateNullCall(expr: ts.Expression): boolean {
  const e = unwrapPureExpr(expr);
  return (
    ts.isCallExpression(e) &&
    ts.isPropertyAccessExpression(e.expression) &&
    ts.isIdentifier(e.expression.expression) &&
    e.expression.expression.text === "Object" &&
    e.expression.name.text === "create" &&
    e.arguments.length === 1 &&
    e.arguments[0]!.kind === ts.SyntaxKind.NullKeyword
  );
}

function isPurePropertyName(name: ts.PropertyName): boolean {
  if (
    ts.isIdentifier(name) ||
    ts.isStringLiteral(name) ||
    ts.isNumericLiteral(name) ||
    ts.isNoSubstitutionTemplateLiteral(name)
  ) {
    return true;
  }
  if (ts.isComputedPropertyName(name)) {
    const inner = unwrapPureExpr(name.expression);
    return (
      ts.isStringLiteral(inner) ||
      ts.isNumericLiteral(inner) ||
      ts.isNoSubstitutionTemplateLiteral(inner)
    );
  }
  return false;
}

function isPureTopLevelConstInit(expr: ts.Expression): boolean {
  const e = unwrapPureExpr(expr);
  if (
    ts.isArrowFunction(e) ||
    ts.isFunctionExpression(e) ||
    ts.isStringLiteral(e) ||
    ts.isNoSubstitutionTemplateLiteral(e) ||
    ts.isNumericLiteral(e) ||
    ts.isBigIntLiteral(e) ||
    ts.isRegularExpressionLiteral(e) ||
    ts.isIdentifier(e) ||
    e.kind === ts.SyntaxKind.TrueKeyword ||
    e.kind === ts.SyntaxKind.FalseKeyword ||
    e.kind === ts.SyntaxKind.NullKeyword
  ) {
    return true;
  }
  if (ts.isPrefixUnaryExpression(e)) {
    return (
      (e.operator === ts.SyntaxKind.MinusToken ||
        e.operator === ts.SyntaxKind.PlusToken ||
        e.operator === ts.SyntaxKind.ExclamationToken) &&
      isPureTopLevelConstInit(e.operand)
    );
  }
  if (ts.isTemplateExpression(e)) {
    return e.templateSpans.every((sp) => isPureTopLevelConstInit(sp.expression));
  }
  if (ts.isArrayLiteralExpression(e)) {
    return e.elements.every((el) =>
      ts.isSpreadElement(el)
        ? ts.isArrayLiteralExpression(unwrapPureExpr(el.expression)) && isPureTopLevelConstInit(el.expression)
        : isPureTopLevelConstInit(el),
    );
  }
  if (ts.isObjectLiteralExpression(e)) {
    return e.properties.every((prop) => {
      if (ts.isPropertyAssignment(prop)) {
        return isPurePropertyName(prop.name) && isPureTopLevelConstInit(prop.initializer);
      }
      if (ts.isShorthandPropertyAssignment(prop)) return true;
      if (ts.isSpreadAssignment(prop)) {
        return ts.isObjectLiteralExpression(unwrapPureExpr(prop.expression)) && isPureTopLevelConstInit(prop.expression);
      }
      return false;
    });
  }
  if (ts.isNewExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === "Set") {
    if (!e.arguments || e.arguments.length === 0) return true;
    if (e.arguments.length !== 1) return false;
    const arg = unwrapPureExpr(e.arguments[0]!);
    return ts.isArrayLiteralExpression(arg) && isPureTopLevelConstInit(arg);
  }
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ts.isIdentifier(e.expression.expression)) {
    const obj = e.expression.expression.text;
    const prop = e.expression.name.text;
    if (obj === "Object" && prop === "freeze" && e.arguments.length === 1) {
      const target = unwrapPureExpr(e.arguments[0]!);
      return (
        (ts.isObjectLiteralExpression(target) || ts.isArrayLiteralExpression(target)) &&
        isPureTopLevelConstInit(target)
      );
    }
    if (obj === "Object" && prop === "create" && e.arguments.length === 1 && e.arguments[0]!.kind === ts.SyntaxKind.NullKeyword) {
      return true;
    }
    if (obj === "Object" && prop === "assign" && e.arguments.length === 2) {
      const target = unwrapPureExpr(e.arguments[0]!);
      const src = unwrapPureExpr(e.arguments[1]!);
      const freshTarget =
        (ts.isObjectLiteralExpression(target) && isPureTopLevelConstInit(target)) ||
        isObjectCreateNullCall(target);
      const freshSrc = ts.isObjectLiteralExpression(src) && isPureTopLevelConstInit(src);
      return freshTarget && freshSrc;
    }
  }
  return false;
}

function isPureTopLevelStatement(stmt: ts.Statement): boolean {
  if (
    ts.isEmptyStatement(stmt) ||
    ts.isTypeAliasDeclaration(stmt) ||
    ts.isInterfaceDeclaration(stmt) ||
    ts.isFunctionDeclaration(stmt)
  ) {
    return true;
  }
  if (ts.isImportDeclaration(stmt)) {
    // Reject side-effect-only `import "./init"` and `import {} from "./init"` statements.
    const cl = stmt.importClause;
    if (!cl) return false;
    if (!cl.isTypeOnly && !cl.name && cl.namedBindings && ts.isNamedImports(cl.namedBindings) && cl.namedBindings.elements.length === 0) {
      return false;
    }
    return true;
  }
  if (ts.isExportDeclaration(stmt)) {
    return Boolean(stmt.isTypeOnly) || !stmt.moduleSpecifier;
  }
  if (ts.isVariableStatement(stmt)) {
    if ((stmt.declarationList.flags & ts.NodeFlags.Const) === 0) return false;
    return stmt.declarationList.declarations.every(
      (d) => ts.isIdentifier(d.name) && (!d.initializer || isPureTopLevelConstInit(d.initializer)),
    );
  }
  return false;
}

function hasNoAddedTopLevelEffects(afterText: string, fileName: string, beforeText: string | null): boolean {
  const afterSf = ts.createSourceFile(fileName, afterText, ts.ScriptTarget.Latest, true);
  const afterImpure = afterSf.statements
    .filter((s) => !isPureTopLevelStatement(s))
    .map((s) => scanNormalizedTokens(s.getText(afterSf)).join(" "));
  if (afterImpure.length === 0) return true;
  if (beforeText === null) return false;
  const beforeSf = ts.createSourceFile(fileName, beforeText, ts.ScriptTarget.Latest, true);
  const beforeImpure = beforeSf.statements
    .filter((s) => !isPureTopLevelStatement(s))
    .map((s) => scanNormalizedTokens(s.getText(beforeSf)).join(" "));
  return arraysEqual(beforeImpure, afterImpure);
}

function collectPackageRuntimeExportTargets(node: unknown, out: string[]): void {
  if (typeof node === "string") {
    out.push(node);
    return;
  }
  if (Array.isArray(node)) {
    for (const item of node) collectPackageRuntimeExportTargets(item, out);
    return;
  }
  if (!node || typeof node !== "object") return;
  for (const [k, v] of Object.entries(node as Record<string, unknown>)) {
    if (k === "types" || k === "./package.json") continue;
    collectPackageRuntimeExportTargets(v, out);
  }
}

function targetPatternMatchesRelStem(rawTarget: string, relStem: string, relStemNoSrc: string): boolean {
  const clean = rawTarget
    .replace(/\\/g, "/")
    .replace(/^\.\//, "")
    .replace(/\.(?:[cm]?js|[cm]?tsx?)$/i, "");
  if (!clean) return false;
  const variants = new Set<string>([clean]);
  const strippedDist = clean.replace(/^(?:dist|build)(?:\/(?:esm|cjs|es|lib))?\//, "");
  if (strippedDist !== clean) variants.add(strippedDist);

  for (const pat of variants) {
    if (!pat.includes("*")) {
      if (pat === relStem || pat === relStemNoSrc) return true;
      continue;
    }
    const reText =
      "^" +
      pat
        .split("*")
        .map((seg) => seg.replace(/[.+^${}()|[\]\\]/g, "\\$&"))
        .join(".+") +
      "$";
    const re = new RegExp(reText);
    if (re.test(relStem) || re.test(relStemNoSrc)) return true;
  }
  return false;
}

function isFilePubliclyExposed(
  absTarget: string,
  cwd: string,
  repoTsFiles: readonly string[],
  reader: VirtualFileReader,
  addedExportNames?: ReadonlySet<string>,
): boolean {
  const normTarget = resolve(absTarget);
  const normCwd = resolve(cwd);

  // 1. Check whether any file in the repo re-exports this module (either directly via
  //    `export ... from "..."` or in two steps via `import ... from "..."; export { ... } / export default ...`).
  for (const relPath of repoTsFiles) {
    const absF = resolve(normCwd, relPath);
    if (absF === normTarget) continue;
    const text = reader(absF);
    if (!text || !text.includes("export") || !text.includes("from")) continue;
    const sf = ts.createSourceFile(absF, text, ts.ScriptTarget.Latest, true);
    const dirF = dirname(absF);
    const importedFromTarget = new Set<string>();

    for (const stmt of sf.statements) {
      if (ts.isImportDeclaration(stmt) && !stmt.importClause?.isTypeOnly && stmt.importClause && ts.isStringLiteral(stmt.moduleSpecifier)) {
        const hit = resolveTsModuleFile([dirF], stmt.moduleSpecifier.text, reader);
        if (hit && resolve(hit.filePath) === normTarget) {
          if (stmt.importClause.name && (!addedExportNames || addedExportNames.has("default"))) {
            importedFromTarget.add(stmt.importClause.name.text);
          }
          const nb = stmt.importClause.namedBindings;
          if (nb && ts.isNamedImports(nb)) {
            for (const el of nb.elements) {
              if (el.isTypeOnly) continue;
              const origName = (el.propertyName ?? el.name).text;
              if (!addedExportNames || addedExportNames.has(origName)) {
                importedFromTarget.add(el.name.text);
              }
            }
          } else if (nb && ts.isNamespaceImport(nb)) {
            importedFromTarget.add(nb.name.text);
          }
        }
      } else if (ts.isExportDeclaration(stmt) && !stmt.isTypeOnly && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
        if (
          stmt.exportClause &&
          ts.isNamedExports(stmt.exportClause) &&
          stmt.exportClause.elements.length > 0 &&
          stmt.exportClause.elements.every((el) => el.isTypeOnly)
        ) {
          continue;
        }
        const hit = resolveTsModuleFile([dirF], stmt.moduleSpecifier.text, reader);
        if (hit && resolve(hit.filePath) === normTarget) {
          if (!stmt.exportClause || !ts.isNamedExports(stmt.exportClause) || !addedExportNames) {
            return true;
          }
          for (const el of stmt.exportClause.elements) {
            if (el.isTypeOnly) continue;
            const origName = (el.propertyName ?? el.name).text;
            if (addedExportNames.has(origName)) return true;
          }
        }
      }
    }

    if (importedFromTarget.size > 0) {
      for (const stmt of sf.statements) {
        if (ts.isExportDeclaration(stmt) && !stmt.isTypeOnly && !stmt.moduleSpecifier && stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
          for (const el of stmt.exportClause.elements) {
            if (el.isTypeOnly) continue;
            const localName = (el.propertyName ?? el.name).text;
            if (importedFromTarget.has(localName)) return true;
          }
        } else if (ts.isExportAssignment(stmt)) {
          const refs = collectReferencedIds(stmt.expression);
          for (const id of importedFromTarget) {
            if (refs.has(id)) return true;
          }
        } else if (ts.isVariableStatement(stmt) && hasExportModifier(stmt)) {
          for (const d of stmt.declarationList.declarations) {
            if (!d.initializer) continue;
            // Exported arrow/function expressions and extracted `const` object-literal methods are
            // audited directly as callables; check only non-callable initializers/properties for re-exports.
            if (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)) continue;
            const objInfo = analyzeConstObjectLiteral(stmt, d);
            if (objInfo) {
              for (const prop of objInfo.nonCallableProps) {
                const refs = collectReferencedIds(prop);
                for (const id of importedFromTarget) {
                  if (refs.has(id)) return true;
                }
              }
              continue;
            }
            const refs = collectReferencedIds(d.initializer);
            for (const id of importedFromTarget) {
              if (refs.has(id)) return true;
            }
          }
        }
      }
    }
  }

  // 2. Check whether any ancestor `package.json` up to `cwd` exposes this file as an entrypoint.
  let dir = dirname(normTarget);
  for (;;) {
    const pkgText = reader(join(dir, "package.json"));
    if (pkgText !== null) {
      try {
        const pkg = JSON.parse(pkgText) as Record<string, unknown>;
        const targets: string[] = [];
        if (typeof pkg.main === "string") targets.push(pkg.main);
        if (typeof pkg.module === "string") targets.push(pkg.module);
        if (typeof pkg.bin === "string") targets.push(pkg.bin);
        else if (pkg.bin && typeof pkg.bin === "object") collectPackageRuntimeExportTargets(pkg.bin, targets);
        if (pkg.exports !== undefined) collectPackageRuntimeExportTargets(pkg.exports, targets);
        const relFromPkg = relative(dir, normTarget).split(sep).join("/");
        const relStem = relFromPkg.replace(/\.(?:[cm]?tsx?)$/i, "");
        const relStemNoSrc = relStem.replace(/^(?:src|lib)\//, "");
        for (const t of targets) {
          if (targetPatternMatchesRelStem(t, relStem, relStemNoSrc)) return true;
        }
      } catch {
        // Fail closed on malformed package.json rather than assuming non-public.
        return true;
      }
    }
    if (dir === normCwd) break;
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }

  return false;
}

export interface AuditedEntryOutcome {
  file: string;
  name: string;
  displayName: string;
  changeKind: ChangedCallablePair["changeKind"];
  verdict: "proven" | "semantic-change" | "unverified";
  proofMethod?: "lean" | "type-erasure";
  customAxioms?: number;
  axioms?: string[];
  fuzzStatus?: "passed" | "discrepancy" | "skipped" | "error";
  importedFromFile?: string;
  congruent?: boolean;
}

export interface CongruentCallerResult {
  provenCallees: string[];
  proofMethod: "lean" | "type-erasure";
  axioms: string[];
}

interface ParsedFileImports {
  named: Map<string, { targetAbs: string; exportedName: string }>;
  namespaces: Map<string, { targetAbs: string }>;
}

function collectResolvedImports(
  sourceText: string,
  absFilePath: string,
  changedAbsSet: ReadonlySet<string>,
  reader: VirtualFileReader,
): ParsedFileImports {
  const sf = ts.createSourceFile(absFilePath, sourceText, ts.ScriptTarget.Latest, true);
  const named = new Map<string, { targetAbs: string; exportedName: string }>();
  const namespaces = new Map<string, { targetAbs: string }>();
  const dir = dirname(absFilePath);

  for (const stmt of sf.statements) {
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier) || !stmt.importClause) continue;
    if (stmt.importClause.isTypeOnly) continue;
    const hit = resolveTsModuleFile([dir], stmt.moduleSpecifier.text, reader);
    if (!hit) continue;
    const targetAbs = resolve(hit.filePath);
    if (!changedAbsSet.has(targetAbs)) continue;

    if (stmt.importClause.name) {
      named.set(stmt.importClause.name.text, { targetAbs, exportedName: "default" });
    }
    const nb = stmt.importClause.namedBindings;
    if (nb && ts.isNamedImports(nb)) {
      for (const el of nb.elements) {
        if (el.isTypeOnly) continue;
        const local = el.name.text;
        const exportedName = el.propertyName ? el.propertyName.text : local;
        named.set(local, { targetAbs, exportedName });
      }
    } else if (nb && ts.isNamespaceImport(nb)) {
      namespaces.set(nb.name.text, { targetAbs });
    }
  }

  return { named, namespaces };
}

function collectExportedCallableMap(sourceText: string, fileName: string, units: readonly CallableUnit[]): Map<string, string> {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const unitNames = new Set(
    units.filter((u) => u.kind === "function" || u.kind === "const-function").map((u) => u.name),
  );
  const map = new Map<string, string>();
  for (const stmt of sf.statements) {
    if (hasModifier(stmt, ts.SyntaxKind.DeclareKeyword)) continue;
    if (ts.isFunctionDeclaration(stmt) && stmt.name && hasExportModifier(stmt) && unitNames.has(stmt.name.text)) {
      if (hasModifier(stmt, ts.SyntaxKind.DefaultKeyword)) map.set("default", stmt.name.text);
      else map.set(stmt.name.text, stmt.name.text);
    } else if (ts.isVariableStatement(stmt) && hasExportModifier(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && unitNames.has(decl.name.text)) {
          map.set(decl.name.text, decl.name.text);
        }
      }
    } else if (ts.isExportAssignment(stmt) && !stmt.isExportEquals && ts.isIdentifier(stmt.expression)) {
      if (unitNames.has(stmt.expression.text)) map.set("default", stmt.expression.text);
    } else if (
      ts.isExportDeclaration(stmt) &&
      !stmt.isTypeOnly &&
      !stmt.moduleSpecifier &&
      stmt.exportClause &&
      ts.isNamedExports(stmt.exportClause)
    ) {
      for (const el of stmt.exportClause.elements) {
        if (el.isTypeOnly) continue;
        const exported = el.name.text;
        const local = el.propertyName ? el.propertyName.text : exported;
        if (unitNames.has(local)) map.set(exported, local);
      }
    }
  }
  return map;
}

function collectExportedClassMap(sourceText: string, fileName: string): Map<string, string> {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const classNames = new Set<string>();
  const map = new Map<string, string>();
  for (const stmt of sf.statements) {
    if (ts.isClassDeclaration(stmt) && stmt.name && !hasModifier(stmt, ts.SyntaxKind.DeclareKeyword)) {
      const name = stmt.name.text;
      classNames.add(name);
      if (hasExportModifier(stmt)) {
        if (hasModifier(stmt, ts.SyntaxKind.DefaultKeyword)) map.set("default", name);
        else map.set(name, name);
      }
    }
  }
  for (const stmt of sf.statements) {
    if (ts.isExportAssignment(stmt) && !stmt.isExportEquals && ts.isIdentifier(stmt.expression)) {
      if (classNames.has(stmt.expression.text)) map.set("default", stmt.expression.text);
    } else if (
      ts.isExportDeclaration(stmt) &&
      !stmt.isTypeOnly &&
      !stmt.moduleSpecifier &&
      stmt.exportClause &&
      ts.isNamedExports(stmt.exportClause)
    ) {
      for (const el of stmt.exportClause.elements) {
        if (el.isTypeOnly) continue;
        const exported = el.name.text;
        const local = el.propertyName ? el.propertyName.text : exported;
        if (classNames.has(local)) map.set(exported, local);
      }
    }
  }
  return map;
}

function collectExportedObjectLiteralMap(sourceText: string, fileName: string): Map<string, string> {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const objNames = new Set<string>();
  const map = new Map<string, string>();
  for (const stmt of sf.statements) {
    if (hasModifier(stmt, ts.SyntaxKind.DeclareKeyword) || !ts.isVariableStatement(stmt)) continue;
    const stmtExported = hasExportModifier(stmt);
    for (const decl of stmt.declarationList.declarations) {
      const objInfo = analyzeConstObjectLiteral(stmt, decl);
      if (!objInfo) continue;
      objNames.add(objInfo.objName);
      if (stmtExported) map.set(objInfo.objName, objInfo.objName);
    }
  }
  for (const stmt of sf.statements) {
    if (ts.isExportAssignment(stmt) && !stmt.isExportEquals && ts.isIdentifier(stmt.expression)) {
      if (objNames.has(stmt.expression.text)) map.set("default", stmt.expression.text);
    } else if (
      ts.isExportDeclaration(stmt) &&
      !stmt.isTypeOnly &&
      !stmt.moduleSpecifier &&
      stmt.exportClause &&
      ts.isNamedExports(stmt.exportClause)
    ) {
      for (const el of stmt.exportClause.elements) {
        if (el.isTypeOnly) continue;
        const exported = el.name.text;
        const local = el.propertyName ? el.propertyName.text : exported;
        if (objNames.has(local)) map.set(exported, local);
      }
    }
  }
  return map;
}

function collectCallableAstNodes(sourceText: string, fileName: string): Map<string, ts.Node> {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const nodes = new Map<string, ts.Node>();
  for (const stmt of sf.statements) {
    if (hasModifier(stmt, ts.SyntaxKind.DeclareKeyword)) continue;
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      nodes.set(stmt.name.text, stmt);
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer) {
          if (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) {
            nodes.set(decl.name.text, decl);
          } else {
            const objInfo = analyzeConstObjectLiteral(stmt, decl);
            if (objInfo) {
              for (const c of objInfo.callables) nodes.set(`${objInfo.objName}__${c.propName}`, c.node);
            } else {
              let init: ts.Expression = decl.initializer;
              while (ts.isParenthesizedExpression(init) || ts.isSatisfiesExpression(init)) init = init.expression;
              if (ts.isIdentifier(init) && !nodes.has(decl.name.text)) nodes.set(decl.name.text, decl);
            }
          }
        }
      }
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      const clsName = stmt.name.text;
      const instanceNames = new Set<string>();
      for (const member of stmt.members) {
        const isCallableMember =
          (ts.isMethodDeclaration(member) && member.body && ts.isIdentifier(member.name)) ||
          (ts.isGetAccessorDeclaration(member) && member.body && ts.isIdentifier(member.name)) ||
          (ts.isPropertyDeclaration(member) && ts.isIdentifier(member.name) && member.initializer && ts.isArrowFunction(member.initializer));
        if (isCallableMember && !hasModifier(member, ts.SyntaxKind.StaticKeyword)) {
          instanceNames.add(member.name.text);
        }
      }
      for (const member of stmt.members) {
        if (
          (ts.isMethodDeclaration(member) && member.body && ts.isIdentifier(member.name)) ||
          (ts.isGetAccessorDeclaration(member) && member.body && ts.isIdentifier(member.name)) ||
          (ts.isPropertyDeclaration(member) && ts.isIdentifier(member.name) && member.initializer && ts.isArrowFunction(member.initializer))
        ) {
          const isStatic = hasModifier(member, ts.SyntaxKind.StaticKeyword);
          const key =
            isStatic && instanceNames.has(member.name.text)
              ? `${clsName}__static__${member.name.text}`
              : `${clsName}__${member.name.text}`;
          nodes.set(key, member);
        }
      }
    }
  }
  return nodes;
}

function collectScopedNamespaceMemberAccesses(
  unitNodes: ReadonlyMap<string, ts.Node>,
  rootUnitName: string,
  callerUnits: ReadonlyMap<string, CallableUnit>,
  nsName: string,
): Set<string> {
  const props = new Set<string>();
  const visitedUnits = new Set<string>();
  const queue = [rootUnitName];

  const bindingBindsName = (b: ts.BindingName, target: string): boolean => {
    if (ts.isIdentifier(b)) return b.text === target;
    if (ts.isObjectBindingPattern(b)) return b.elements.some((el) => bindingBindsName(el.name, target));
    if (ts.isArrayBindingPattern(b)) {
      return b.elements.some((el) => ts.isBindingElement(el) && bindingBindsName(el.name, target));
    }
    return false;
  };

  const walkNode = (n: ts.Node, shadowed: boolean): void => {
    if (shadowed) return;
    if (
      ts.isFunctionDeclaration(n) ||
      ts.isMethodDeclaration(n) ||
      ts.isArrowFunction(n) ||
      ts.isFunctionExpression(n)
    ) {
      const paramShadows = n.parameters.some((p) => bindingBindsName(p.name, nsName));
      if (paramShadows) return;
      if (n.body) walkNode(n.body, false);
      return;
    }
    if (ts.isBlock(n)) {
      let localShadow = false;
      for (const s of n.statements) {
        if (ts.isVariableStatement(s)) {
          for (const d of s.declarationList.declarations) {
            if (d.initializer) walkNode(d.initializer, localShadow);
            if (bindingBindsName(d.name, nsName)) localShadow = true;
          }
        } else {
          walkNode(s, localShadow);
        }
      }
      return;
    }
    if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === nsName) {
      props.add(n.name.text);
    }
    ts.forEachChild(n, (child) => walkNode(child, false));
  };

  while (queue.length > 0) {
    const cur = queue.pop()!;
    if (visitedUnits.has(cur)) continue;
    visitedUnits.add(cur);
    const astNode = unitNodes.get(cur);
    if (astNode) walkNode(astNode, false);
    const u = callerUnits.get(cur);
    if (!u) continue;
    for (const ref of u.referencedIds) {
      const target = callerUnits.get(ref);
      if (target && !target.exported && !visitedUnits.has(ref)) queue.push(ref);
    }
  }
  return props;
}

/** Determine which `added` callables in internal helper modules are soundly covered
 *  because EVERY modified/renamed caller in the same diff that imports & invokes them
 *  was formally proven in Lean (`verdict === "proven"`, `proofMethod === "lean"`, 0 custom axioms),
 *  the helper module is NOT re-exported or listed in `package.json`, and no top-level
 *  runtime side effects were added. Returns a map of `"${afterPath}::${unitName}" -> callerLabels[]`. */
export function computeCrossFileCoveredAddedCallables(
  files: readonly ChangedFile[],
  addedPairs: readonly ChangedCallablePair[],
  auditedNonAdded: readonly AuditedEntryOutcome[],
  cwd: string,
  opts: { afterReadFile?: VirtualFileReader; repoTsFiles?: readonly string[] } = {},
): Map<string, string[]> {
  const covered = new Map<string, string[]>();
  if (addedPairs.length === 0 || auditedNonAdded.length === 0) return covered;

  const normCwd = resolve(cwd);
  const fileByAbs = new Map<string, ChangedFile>();
  const textOverlay = new Map<string, string>();
  for (const f of files) {
    if (f.afterText !== null) {
      const abs = resolve(normCwd, f.afterPath);
      fileByAbs.set(abs, f);
      textOverlay.set(abs, f.afterText);
    }
  }

  const baseReader = opts.afterReadFile ?? readDiskTsFile;
  const reader: VirtualFileReader = (absPath: string): string | null => {
    const abs = resolve(absPath);
    if (textOverlay.has(abs)) return textOverlay.get(abs)!;
    return baseReader(abs);
  };

  const repoTsSet = new Set<string>(opts.repoTsFiles ?? []);
  for (const f of files) {
    if (f.afterText !== null) repoTsSet.add(f.afterPath);
  }
  const repoTsFiles = [...repoTsSet];

  // Index callables, AST nodes, and exports per changed file.
  const unitsByAbs = new Map<string, Map<string, CallableUnit>>();
  const unitNodesByAbs = new Map<string, Map<string, ts.Node>>();
  const exportsByAbs = new Map<string, Map<string, string>>();
  const importsByAbs = new Map<string, ParsedFileImports>();
  const changedAbsSet = new Set(fileByAbs.keys());

  for (const [abs, f] of fileByAbs) {
    const units = extractCallables(f.afterText!, f.afterPath);
    unitsByAbs.set(abs, new Map(units.map((u) => [u.name, u])));
    unitNodesByAbs.set(abs, collectCallableAstNodes(f.afterText!, f.afterPath));
    exportsByAbs.set(abs, collectExportedCallableMap(f.afterText!, f.afterPath, units));
    importsByAbs.set(abs, collectResolvedImports(f.afterText!, abs, changedAbsSet, reader));
  }

  // Group added pairs by target file and check module-level eligibility (pure + non-public).
  const addedByAbs = new Map<string, Set<string>>();
  for (const p of addedPairs) {
    if (!p.afterName) continue;
    const abs = resolve(normCwd, p.afterFile);
    let set = addedByAbs.get(abs);
    if (!set) {
      set = new Set();
      addedByAbs.set(abs, set);
    }
    set.add(p.afterName);
  }

  const eligibleTargetAbs = new Set<string>();
  for (const [abs, addedUnits] of addedByAbs) {
    const f = fileByAbs.get(abs);
    if (!f || f.afterText === null) continue;
    if (!hasNoAddedTopLevelEffects(f.afterText, f.afterPath, f.beforeText)) continue;
    const addedExportNames = new Set<string>();
    const targetExports = exportsByAbs.get(abs);
    const targetClasses = collectExportedClassMap(f.afterText, f.afterPath);
    const targetObjLits = collectExportedObjectLiteralMap(f.afterText, f.afterPath);
    const targetUnits = unitsByAbs.get(abs);
    let hasUnmappedExport = false;
    for (const unitName of addedUnits) {
      let mapped = false;
      if (targetExports) {
        for (const [expName, uName] of targetExports) {
          if (uName === unitName) {
            addedExportNames.add(expName);
            mapped = true;
          }
        }
      }
      const sepIdx = unitName.indexOf("__");
      if (sepIdx > 0) {
        const owner = unitName.slice(0, sepIdx);
        for (const [expName, clsName] of targetClasses) {
          if (clsName === owner) {
            addedExportNames.add(expName);
            mapped = true;
          }
        }
        for (const [expName, objName] of targetObjLits) {
          if (objName === owner) {
            addedExportNames.add(expName);
            mapped = true;
          }
        }
      }
      if (!mapped && targetUnits?.get(unitName)?.exported) {
        hasUnmappedExport = true;
      }
    }
    if (
      isFilePubliclyExposed(
        abs,
        normCwd,
        repoTsFiles,
        reader,
        hasUnmappedExport ? undefined : addedExportNames,
      )
    ) {
      continue;
    }
    eligibleTargetAbs.add(abs);
  }
  if (eligibleTargetAbs.size === 0) return covered;

  const isLeanProven = (e: AuditedEntryOutcome): boolean =>
    e.verdict === "proven" &&
    (e.customAxioms ?? 0) === 0 &&
    (e.proofMethod === "lean" ||
      (e.proofMethod === "type-erasure" && (Boolean(e.importedFromFile) || Boolean(e.congruent))));

  // Map each added callable key (`abs::unitName`) to all non-added modified/renamed callers referencing it.
  const callersByTargetUnit = new Map<string, AuditedEntryOutcome[]>();
  const addCaller = (targetAbs: string, targetUnit: string, caller: AuditedEntryOutcome): void => {
    const key = `${targetAbs}::${targetUnit}`;
    const arr = callersByTargetUnit.get(key);
    if (arr) {
      if (!arr.includes(caller)) arr.push(caller);
    } else {
      callersByTargetUnit.set(key, [caller]);
    }
  };

  for (const entry of auditedNonAdded) {
    if (entry.changeKind !== "modified" && entry.changeKind !== "renamed") continue;
    const callerAbs = resolve(normCwd, entry.file);
    const callerFile = fileByAbs.get(callerAbs);
    const callerUnits = unitsByAbs.get(callerAbs);
    const callerImports = importsByAbs.get(callerAbs);
    if (!callerFile || !callerUnits || !callerImports) continue;

    // Cross-file import-replacement entry (`entry.file::entry.name` replaced by an
    // import from `entry.importedFromFile`): register it directly on the target unit.
    if (entry.importedFromFile) {
      const targetAbs = resolve(normCwd, entry.importedFromFile);
      if (eligibleTargetAbs.has(targetAbs) && targetAbs !== callerAbs) {
        const imp = callerImports.named.get(entry.name);
        const targetUnitName =
          imp && imp.targetAbs === targetAbs
            ? exportsByAbs.get(targetAbs)?.get(imp.exportedName)
            : undefined;
        if (targetUnitName && addedByAbs.get(targetAbs)?.has(targetUnitName)) {
          addCaller(targetAbs, targetUnitName, entry);
        }
      }
      continue;
    }

    // For renamed entries (`old->new`), look up the after-name.
    const unitName = entry.changeKind === "renamed" && entry.name.includes("->")
      ? entry.name.split("->")[1]!
      : entry.name;
    const unit = callerUnits.get(unitName);
    if (!unit) continue;

    const allCallerNames = new Set(callerUnits.keys());
    const refs = expandNonExportedRefs(unit.referencedIds, callerUnits, allCallerNames);

    for (const [localName, imp] of callerImports.named) {
      if (!eligibleTargetAbs.has(imp.targetAbs) || imp.targetAbs === callerAbs) continue;
      if (!refs.has(localName)) continue;
      const targetUnitName = exportsByAbs.get(imp.targetAbs)?.get(imp.exportedName);
      if (targetUnitName && addedByAbs.get(imp.targetAbs)?.has(targetUnitName)) {
        addCaller(imp.targetAbs, targetUnitName, entry);
      }
    }
    for (const [nsName, imp] of callerImports.namespaces) {
      if (!eligibleTargetAbs.has(imp.targetAbs) || imp.targetAbs === callerAbs) continue;
      if (!refs.has(nsName)) continue;
      const callerUnitNodes = unitNodesByAbs.get(callerAbs);
      if (!callerUnitNodes) continue;
      const accessed = collectScopedNamespaceMemberAccesses(callerUnitNodes, unitName, callerUnits, nsName);
      const targetExports = exportsByAbs.get(imp.targetAbs);
      if (!targetExports) continue;
      for (const prop of accessed) {
        const targetUnitName = targetExports.get(prop);
        if (targetUnitName && addedByAbs.get(imp.targetAbs)?.has(targetUnitName)) {
          addCaller(imp.targetAbs, targetUnitName, entry);
        }
      }
    }
  }

  // Propagate caller sets transitively across added helpers (both within the same helper file
  // and across multi-hop newly-added helper files).
  let changed = true;
  while (changed) {
    changed = false;
    for (const [key, callers] of [...callersByTargetUnit.entries()]) {
      const sepIdx = key.lastIndexOf("::");
      const curAbs = key.slice(0, sepIdx);
      const curUnitName = key.slice(sepIdx + 2);
      const curUnits = unitsByAbs.get(curAbs);
      const curUnit = curUnits?.get(curUnitName);
      if (!curUnits || !curUnit) continue;

      // In-file helpers referenced by this added unit.
      for (const ref of curUnit.referencedIds) {
        if (addedByAbs.get(curAbs)?.has(ref)) {
          const nextKey = `${curAbs}::${ref}`;
          const prevLen = callersByTargetUnit.get(nextKey)?.length ?? 0;
          for (const c of callers) addCaller(curAbs, ref, c);
          if ((callersByTargetUnit.get(nextKey)?.length ?? 0) > prevLen) changed = true;
        }
      }
      // Cross-file helpers imported & referenced by this added unit.
      const curImports = importsByAbs.get(curAbs);
      if (curImports) {
        for (const [localName, imp] of curImports.named) {
          if (!eligibleTargetAbs.has(imp.targetAbs) || imp.targetAbs === curAbs) continue;
          if (!curUnit.referencedIds.has(localName)) continue;
          const nextUnit = exportsByAbs.get(imp.targetAbs)?.get(imp.exportedName);
          if (nextUnit && addedByAbs.get(imp.targetAbs)?.has(nextUnit)) {
            const nextKey = `${imp.targetAbs}::${nextUnit}`;
            const prevLen = callersByTargetUnit.get(nextKey)?.length ?? 0;
            for (const c of callers) addCaller(imp.targetAbs, nextUnit, c);
            if ((callersByTargetUnit.get(nextKey)?.length ?? 0) > prevLen) changed = true;
          }
        }
      }
    }
  }

  // An added callable is soundly covered iff it has >= 1 modified/renamed caller AND EVERY
  // modified/renamed caller referencing it was formally proven in Lean (0 custom axioms).
  for (const [key, callers] of callersByTargetUnit) {
    if (callers.length === 0) continue;
    if (!callers.every(isLeanProven)) continue;
    const sepIdx = key.lastIndexOf("::");
    const targetAbs = key.slice(0, sepIdx);
    const targetUnit = key.slice(sepIdx + 2);
    const targetFile = fileByAbs.get(targetAbs);
    if (!targetFile) continue;
    covered.set(
      `${targetFile.afterPath}::${targetUnit}`,
      callers.map((c) => `${c.file}::${c.displayName}`),
    );
  }

  return covered;
}

interface ModuleImportSnapshot {
  sideEffectSpecs: string[];
  reExportSpecs: string[];
  bindings: Map<string, { key: string; spec: string; exportedName: string; isTypeOnly: boolean; isNamespace: boolean }>;
}

function collectModuleImportSnapshot(sourceText: string, fileName: string): ModuleImportSnapshot {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const sideEffectSpecs: string[] = [];
  const reExportSpecs: string[] = [];
  const bindings = new Map<string, { key: string; spec: string; exportedName: string; isTypeOnly: boolean; isNamespace: boolean }>();

  for (const stmt of sf.statements) {
    if (ts.isExportDeclaration(stmt) && !stmt.isTypeOnly && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const allTypeOnly =
        stmt.exportClause &&
        ts.isNamedExports(stmt.exportClause) &&
        stmt.exportClause.elements.length > 0 &&
        stmt.exportClause.elements.every((el) => el.isTypeOnly);
      if (!allTypeOnly) reExportSpecs.push(stmt.moduleSpecifier.text);
      continue;
    }
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) continue;
    const spec = stmt.moduleSpecifier.text;
    const cl = stmt.importClause;
    if (!cl) {
      sideEffectSpecs.push(spec);
      continue;
    }
    const clauseTypeOnly = Boolean(cl.isTypeOnly);
    const nb = cl.namedBindings;
    if (!clauseTypeOnly && !cl.name && nb && ts.isNamedImports(nb) && nb.elements.length === 0) {
      sideEffectSpecs.push(spec);
      continue;
    }
    if (cl.name) {
      const key = `${clauseTypeOnly ? "type" : "val"}:${spec}:default`;
      bindings.set(cl.name.text, { key, spec, exportedName: "default", isTypeOnly: clauseTypeOnly, isNamespace: false });
    }
    if (nb && ts.isNamedImports(nb)) {
      for (const el of nb.elements) {
        const isTypeOnly = clauseTypeOnly || Boolean(el.isTypeOnly);
        const exportedName = el.propertyName ? el.propertyName.text : el.name.text;
        const key = `${isTypeOnly ? "type" : "val"}:${spec}:${exportedName}`;
        bindings.set(el.name.text, { key, spec, exportedName, isTypeOnly, isNamespace: false });
      }
    } else if (nb && ts.isNamespaceImport(nb)) {
      const key = `${clauseTypeOnly ? "type" : "val"}:${spec}:*`;
      bindings.set(nb.name.text, { key, spec, exportedName: "*", isTypeOnly: clauseTypeOnly, isNamespace: true });
    }
  }

  return { sideEffectSpecs, reExportSpecs, bindings };
}

interface FileTopLevelSafetySnapshot {
  untrackedTopTokens: string[];
  varMetaByName: Map<string, { kind: "const" | "let" | "var"; pureInit: boolean; exported: boolean }>;
  constFnFormByName: Map<string, "arrow" | "fn-expr" | "alias" | "method" | "getter">;
  enumMetaByName: Map<string, { allPure: boolean; exported: boolean }>;
  classExtraShape: Map<string, { tokens: string[]; hasTopLevelEffect: boolean }>;
  impureTopRefs: Set<string>;
}

function collectFileTopLevelSafetySnapshot(sourceText: string, fileName: string): FileTopLevelSafetySnapshot {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const untrackedParts: string[] = [];
  const varMetaByName = new Map<string, { kind: "const" | "let" | "var"; pureInit: boolean; exported: boolean }>();
  const constFnFormByName = new Map<string, "arrow" | "fn-expr" | "alias" | "method" | "getter">();
  const enumMetaByName = new Map<string, { allPure: boolean; exported: boolean }>();
  const classExtraShape = new Map<string, { tokens: string[]; hasTopLevelEffect: boolean }>();
  const impureTopRefs = new Set<string>();

  for (const stmt of sf.statements) {
    if (
      ts.isEmptyStatement(stmt) ||
      ts.isImportDeclaration(stmt) ||
      ts.isTypeAliasDeclaration(stmt) ||
      ts.isInterfaceDeclaration(stmt) ||
      hasModifier(stmt, ts.SyntaxKind.DeclareKeyword)
    ) {
      continue;
    }
    if (ts.isExportDeclaration(stmt)) {
      const allTypeOnly =
        Boolean(stmt.isTypeOnly) ||
        (stmt.exportClause !== undefined &&
          ts.isNamedExports(stmt.exportClause) &&
          stmt.exportClause.elements.length > 0 &&
          stmt.exportClause.elements.every((el) => el.isTypeOnly));
      if (!allTypeOnly) {
        // Track BOTH re-exports (`export ... from "..."`) and local `export { foo }` surface changes.
        untrackedParts.push(stmt.getText(sf));
      }
      continue;
    }
    if (ts.isFunctionDeclaration(stmt)) {
      if (!stmt.name) {
        untrackedParts.push(stmt.getText(sf));
        collectReferencedIds(stmt, impureTopRefs);
      }
      continue;
    }
    if (ts.isVariableStatement(stmt)) {
      const flags = stmt.declarationList.flags;
      const kind: "const" | "let" | "var" =
        (flags & ts.NodeFlags.Const) !== 0 ? "const" : (flags & ts.NodeFlags.Let) !== 0 ? "let" : "var";
      const exported = hasExportModifier(stmt);
      let hasDestructured = false;
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name)) {
          hasDestructured = true;
          collectReferencedIds(d, impureTopRefs);
          continue;
        }
        const objInfo = analyzeConstObjectLiteral(stmt, d);
        if (objInfo) {
          let nonCallablePure = true;
          for (const p of objInfo.nonCallableProps) {
            if (ts.isPropertyAssignment(p)) {
              if (!isPurePropertyName(p.name)) {
                nonCallablePure = false;
                if (ts.isComputedPropertyName(p.name)) collectReferencedIds(p.name.expression, impureTopRefs);
              }
              if (!isPureTopLevelConstInit(p.initializer)) {
                nonCallablePure = false;
                collectReferencedIds(p.initializer, impureTopRefs);
              }
            } else if (!ts.isShorthandPropertyAssignment(p)) {
              nonCallablePure = false;
              collectReferencedIds(p, impureTopRefs);
            }
          }
          varMetaByName.set(d.name.text, { kind, pureInit: nonCallablePure, exported });
          for (const c of objInfo.callables) {
            constFnFormByName.set(`${objInfo.objName}__${c.propName}`, c.form);
          }
          continue;
        }
        const pureInit = !d.initializer || isPureTopLevelConstInit(d.initializer);
        varMetaByName.set(d.name.text, { kind, pureInit, exported });
        if (!pureInit && d.initializer) collectReferencedIds(d.initializer, impureTopRefs);
        if (d.initializer) {
          if (ts.isArrowFunction(d.initializer)) constFnFormByName.set(d.name.text, "arrow");
          else if (ts.isFunctionExpression(d.initializer)) constFnFormByName.set(d.name.text, "fn-expr");
          else {
            let init: ts.Expression = d.initializer;
            while (ts.isParenthesizedExpression(init) || ts.isSatisfiesExpression(init)) init = init.expression;
            if (ts.isIdentifier(init)) constFnFormByName.set(d.name.text, "alias");
          }
        }
      }
      if (hasDestructured) untrackedParts.push(stmt.getText(sf));
      continue;
    }
    if (ts.isEnumDeclaration(stmt)) {
      const allPure = stmt.members.every((m) => !m.initializer || isPureTopLevelConstInit(m.initializer));
      enumMetaByName.set(stmt.name.text, { allPure, exported: hasExportModifier(stmt) });
      if (!allPure) collectReferencedIds(stmt, impureTopRefs);
      continue;
    }
    if (ts.isClassDeclaration(stmt) && stmt.name) {
      const clsName = stmt.name.text;
      const parts: string[] = [];
      let hasTopLevelEffect = false;
      const clsDecorators = ts.canHaveDecorators(stmt) ? ts.getDecorators(stmt) : undefined;
      if (clsDecorators && clsDecorators.length > 0) {
        hasTopLevelEffect = true;
        for (const dec of clsDecorators) {
          parts.push(dec.getText(sf));
          collectReferencedIds(dec, impureTopRefs);
        }
      }
      if (hasExportModifier(stmt)) parts.push("export");
      if (hasModifier(stmt, ts.SyntaxKind.AbstractKeyword)) parts.push("abstract");
      if (stmt.heritageClauses) {
        for (const hc of stmt.heritageClauses) {
          parts.push(hc.getText(sf));
          if (
            hc.token === ts.SyntaxKind.ExtendsKeyword &&
            hc.types.some((t) => !ts.isIdentifier(t.expression) && !ts.isPropertyAccessExpression(t.expression))
          ) {
            hasTopLevelEffect = true;
            collectReferencedIds(hc, impureTopRefs);
          }
        }
      }
      for (const m of stmt.members) {
        const mDecorators = ts.canHaveDecorators(m) ? ts.getDecorators(m) : undefined;
        if (mDecorators && mDecorators.length > 0) {
          hasTopLevelEffect = true;
          for (const dec of mDecorators) {
            parts.push(dec.getText(sf));
            collectReferencedIds(dec, impureTopRefs);
          }
        }
        // Computed property names on class members execute at class definition time (module load).
        if (m.name && ts.isComputedPropertyName(m.name) && !isPurePropertyName(m.name)) {
          hasTopLevelEffect = true;
          collectReferencedIds(m.name.expression, impureTopRefs);
        }
        // Static field / auto-accessor initializers execute at module load time.
        if (
          (ts.isPropertyDeclaration(m) || ts.isAutoAccessorPropertyDeclaration(m)) &&
          hasModifier(m, ts.SyntaxKind.StaticKeyword) &&
          m.initializer &&
          !isPureTopLevelConstInit(m.initializer)
        ) {
          hasTopLevelEffect = true;
          collectReferencedIds(m.initializer, impureTopRefs, undefined, clsName);
        }
        if (ts.isClassStaticBlockDeclaration(m)) {
          hasTopLevelEffect = true;
          parts.push(m.getText(sf));
          collectReferencedIds(m, impureTopRefs, undefined, clsName);
        } else if (ts.isConstructorDeclaration(m)) {
          parts.push(m.getText(sf));
        } else if (
          (ts.isMethodDeclaration(m) && m.body && ts.isIdentifier(m.name)) ||
          (ts.isGetAccessorDeclaration(m) && m.body && ts.isIdentifier(m.name)) ||
          (ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name) && m.initializer && ts.isArrowFunction(m.initializer))
        ) {
          // Tracked as a CallableUnit.
          continue;
        } else {
          // Setters, computed/non-identifier methods/getters, fields, index signatures, etc.
          parts.push(m.getText(sf));
        }
      }
      classExtraShape.set(clsName, {
        tokens: scanNormalizedTokens(parts.join("\n")),
        hasTopLevelEffect,
      });
      continue;
    }
    // Any other top-level statement (ExpressionStatement, ExportAssignment, If/For/While/Try/Switch,
    // ModuleDeclaration/namespace, ImportEqualsDeclaration, anonymous class, etc.).
    untrackedParts.push(stmt.getText(sf));
    collectReferencedIds(stmt, impureTopRefs);
  }

  return {
    untrackedTopTokens: scanNormalizedTokens(untrackedParts.join("\n")),
    varMetaByName,
    constFnFormByName,
    enumMetaByName,
    classExtraShape,
    impureTopRefs,
  };
}

function hasSafeTopLevelDelta(
  beforeText: string,
  beforePath: string,
  afterText: string,
  afterPath: string,
): {
  safe: boolean;
  beforeImp: ModuleImportSnapshot;
  afterImp: ModuleImportSnapshot;
  beforeSafety: FileTopLevelSafetySnapshot;
  afterSafety: FileTopLevelSafetySnapshot;
  beforeNonFnCol: TopLevelNonFnCollection;
  afterNonFnCol: TopLevelNonFnCollection;
  taintedSymbols: Set<string>;
  changedTypeOnlyNames: Set<string>;
} {
  const beforeImp = collectModuleImportSnapshot(beforeText, beforePath);
  const afterImp = collectModuleImportSnapshot(afterText, afterPath);
  const beforeNonFnCol = collectTopLevelNonFnDecls(beforeText, beforePath);
  const afterNonFnCol = collectTopLevelNonFnDecls(afterText, afterPath);
  const beforeSafety = collectFileTopLevelSafetySnapshot(beforeText, beforePath);
  const afterSafety = collectFileTopLevelSafetySnapshot(afterText, afterPath);
  const taintedSymbols = new Set<string>();
  const changedTypeOnlyNames = new Set<string>();

  const fail = () => ({
    safe: false,
    beforeImp,
    afterImp,
    beforeSafety,
    afterSafety,
    beforeNonFnCol,
    afterNonFnCol,
    taintedSymbols,
    changedTypeOnlyNames,
  });

  if (
    !arraysEqual(beforeImp.sideEffectSpecs, afterImp.sideEffectSpecs) ||
    !arraysEqual(beforeImp.reExportSpecs, afterImp.reExportSpecs)
  ) {
    return fail();
  }

  if (!arraysEqual(beforeSafety.untrackedTopTokens, afterSafety.untrackedTopTokens)) {
    return fail();
  }

  const beforeNonFns = beforeNonFnCol.decls;
  const afterNonFns = afterNonFnCol.decls;
  for (const name of new Set([...beforeNonFns.keys(), ...afterNonFns.keys()])) {
    const bInfo = beforeNonFns.get(name);
    const aInfo = afterNonFns.get(name);
    const bVar = beforeSafety.varMetaByName.get(name);
    const aVar = afterSafety.varMetaByName.get(name);
    const bEnum = beforeSafety.enumMetaByName.get(name);
    const aEnum = afterSafety.enumMetaByName.get(name);
    const varMetaChanged =
      (bVar?.kind ?? "") !== (aVar?.kind ?? "") ||
      Boolean(bVar?.exported) !== Boolean(aVar?.exported);
    const enumExportChanged = Boolean(bEnum?.exported) !== Boolean(aEnum?.exported);
    if (!bInfo || !aInfo || !arraysEqual(bInfo.tokens, aInfo.tokens) || varMetaChanged || enumExportChanged) {
      if (name.startsWith("<top-expr:") || name === "<export-default>") {
        return fail();
      }
      // Reject export-surface changes on top-level variables/enums.
      if ((bVar && aVar && bVar.exported !== aVar.exported) || (bEnum && aEnum && bEnum.exported !== aEnum.exported)) {
        return fail();
      }
      // Changed/added/removed top-level variable with non-const kind or impure initializer may have module-load effects.
      if (bVar || aVar) {
        const bPureConst = !bVar || (bVar.kind === "const" && bVar.pureInit);
        const aPureConst = !aVar || (aVar.kind === "const" && aVar.pureInit);
        if (!bPureConst || !aPureConst) {
          return fail();
        }
      }
      if (bEnum || aEnum) {
        if (bEnum?.allPure === false || aEnum?.allPure === false) {
          return fail();
        }
      }
      taintedSymbols.add(name);
      const owner = bInfo?.classFieldOwner ?? aInfo?.classFieldOwner;
      if (owner) {
        taintedSymbols.add(owner);
        taintedSymbols.add(`${owner}__*`);
      }
    }
  }

  for (const name of new Set([...beforeNonFnCol.typeOnlyDecls.keys(), ...afterNonFnCol.typeOnlyDecls.keys()])) {
    const bToks = beforeNonFnCol.typeOnlyDecls.get(name);
    const aToks = afterNonFnCol.typeOnlyDecls.get(name);
    if (!bToks || !aToks || !arraysEqual(bToks, aToks)) {
      changedTypeOnlyNames.add(name);
    }
  }

  for (const name of new Set([...beforeSafety.varMetaByName.keys(), ...afterSafety.varMetaByName.keys()])) {
    const bVar = beforeSafety.varMetaByName.get(name);
    const aVar = afterSafety.varMetaByName.get(name);
    if (bVar && aVar && (bVar.kind !== aVar.kind || bVar.exported !== aVar.exported)) {
      return fail();
    }
  }

  for (const clsName of new Set([...beforeSafety.classExtraShape.keys(), ...afterSafety.classExtraShape.keys()])) {
    const bCls = beforeSafety.classExtraShape.get(clsName);
    const aCls = afterSafety.classExtraShape.get(clsName);
    if (!bCls || !aCls || !arraysEqual(bCls.tokens, aCls.tokens)) {
      if (bCls?.hasTopLevelEffect || aCls?.hasTopLevelEffect) {
        return fail();
      }
      taintedSymbols.add(clsName);
      taintedSymbols.add(`${clsName}__*`);
    }
  }

  for (const clsName of new Set([...beforeNonFnCol.constructors.keys(), ...afterNonFnCol.constructors.keys()])) {
    const bCtor = beforeNonFnCol.constructors.get(clsName);
    const aCtor = afterNonFnCol.constructors.get(clsName);
    if (!bCtor || !aCtor || !arraysEqual(bCtor.tokens, aCtor.tokens)) {
      taintedSymbols.add(clsName);
      taintedSymbols.add(`${clsName}__*`);
    }
  }

  return {
    safe: true,
    beforeImp,
    afterImp,
    beforeSafety,
    afterSafety,
    beforeNonFnCol,
    afterNonFnCol,
    taintedSymbols,
    changedTypeOnlyNames,
  };
}

function isSafeExternalNpmSpecifier(
  fromDir: string,
  spec: string,
  changedRealPaths: readonly string[],
): boolean {
  if (!spec || spec.startsWith(".") || spec.startsWith("/") || isAbsolute(spec)) return false;
  if (spec.startsWith("node:") || isBuiltin(spec)) return true;
  const parts = spec.split("/");
  const pkgName = spec.startsWith("@") ? (parts.length >= 2 ? `${parts[0]}/${parts[1]}` : "") : parts[0] ?? "";
  if (!pkgName) return false;
  let dir = resolve(fromDir);
  for (;;) {
    const pkgDir = join(dir, "node_modules", pkgName);
    if (existsSync(join(pkgDir, "package.json"))) {
      let realPkgDir: string;
      try {
        realPkgDir = realpathSync(pkgDir);
      } catch {
        return false;
      }
      const normPkg = realPkgDir.endsWith(sep) ? realPkgDir : `${realPkgDir}${sep}`;
      // Fail closed if the resolved package (e.g. workspace symlink) contains any changed file.
      for (const cp of changedRealPaths) {
        if (cp === realPkgDir || cp.startsWith(normPkg)) return false;
      }
      return true;
    }
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return false;
}

type DirectRuntimeImportEntry =
  | { kind: "local"; key: string; abs: string }
  | { kind: "external"; key: string; spec: string };

function collectDirectRuntimeImports(
  sourceText: string,
  absFile: string,
  reader: VirtualFileReader,
): { local: Set<string>; externalSpecs: Set<string>; ordered: DirectRuntimeImportEntry[] } {
  const sf = ts.createSourceFile(absFile, sourceText, ts.ScriptTarget.Latest, true);
  const local = new Set<string>();
  const externalSpecs = new Set<string>();
  const ordered: DirectRuntimeImportEntry[] = [];
  const seenKeys = new Set<string>();
  const dir = dirname(absFile);

  const recordSpec = (spec: string): void => {
    const hit = resolveTsModuleFile([dir], spec, reader);
    if (hit) {
      const targetAbs = resolve(hit.filePath);
      local.add(targetAbs);
      const key = `local:${targetAbs}`;
      if (!seenKeys.has(key)) {
        seenKeys.add(key);
        ordered.push({ kind: "local", key, abs: targetAbs });
      }
    } else {
      externalSpecs.add(spec);
      const key = `ext:${spec}`;
      if (!seenKeys.has(key)) {
        seenKeys.add(key);
        ordered.push({ kind: "external", key, spec });
      }
    }
  };

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const cl = stmt.importClause;
      if (cl) {
        if (cl.isTypeOnly) continue;
        const nb = cl.namedBindings;
        if (
          !cl.name &&
          nb &&
          ts.isNamedImports(nb) &&
          nb.elements.length > 0 &&
          nb.elements.every((el) => el.isTypeOnly)
        ) {
          continue;
        }
      }
      recordSpec(stmt.moduleSpecifier.text);
    } else if (
      ts.isImportEqualsDeclaration(stmt) &&
      !stmt.isTypeOnly &&
      ts.isExternalModuleReference(stmt.moduleReference) &&
      ts.isStringLiteral(stmt.moduleReference.expression)
    ) {
      recordSpec(stmt.moduleReference.expression.text);
    } else if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
      if (stmt.isTypeOnly) continue;
      if (
        stmt.exportClause &&
        ts.isNamedExports(stmt.exportClause) &&
        stmt.exportClause.elements.length > 0 &&
        stmt.exportClause.elements.every((el) => el.isTypeOnly)
      ) {
        continue;
      }
      recordSpec(stmt.moduleSpecifier.text);
    }
  }
  return { local, externalSpecs, ordered };
}

function collectTransitiveRuntimeImports(
  startAbs: string,
  startText: string,
  reader: VirtualFileReader,
): { local: Set<string>; externalSpecs: Set<string>; hasUnreadable: boolean } {
  const local = new Set<string>();
  const externalSpecs = new Set<string>();
  let hasUnreadable = false;
  const visited = new Set<string>([startAbs]);
  const queue: Array<{ abs: string; text: string }> = [{ abs: startAbs, text: startText }];

  while (queue.length > 0) {
    const cur = queue.pop()!;
    const direct = collectDirectRuntimeImports(cur.text, cur.abs, reader);
    for (const ext of direct.externalSpecs) externalSpecs.add(ext);
    for (const nextAbs of direct.local) {
      local.add(nextAbs);
      if (visited.has(nextAbs)) continue;
      visited.add(nextAbs);
      const nextText = reader(nextAbs);
      if (nextText !== null) queue.push({ abs: nextAbs, text: nextText });
      else hasUnreadable = true;
    }
  }
  return { local, externalSpecs, hasUnreadable };
}

/** Verify that importing a replaced private helper from `targetAbs` inside `consumerAbs`
 *  cannot introduce circular ESM initialization/TDZ, reorder pre-existing module-load
 *  side effects, or introduce new module-load side effects. */
function isImportReplacementTargetSafe(
  consumerAbs: string,
  consumerBeforeText: string,
  consumerAfterText: string,
  targetAbs: string,
  targetAfterText: string,
  targetBeforeText: string | null,
  beforeReader: VirtualFileReader,
  afterReader: VirtualFileReader,
): boolean {
  if (consumerAbs === targetAbs) return false;

  // 1. Fail closed on unreadable transitive deps or any cycle from `targetAbs` back to `consumerAbs`.
  const targetClosure = collectTransitiveRuntimeImports(targetAbs, targetAfterText, afterReader);
  if (targetClosure.hasUnreadable || targetClosure.local.has(consumerAbs)) return false;

  // 2. Compare direct runtime import order in `consumer` before vs after.
  //    Allow pre-existing top-level side effects on `targetAbs` ONLY if:
  //    (a) `consumer` already directly imported `targetAbs` in `before` with no relative
  //        evaluation-order inversion against pre-existing direct imports, OR
  //    (b) `targetAbs` was already evaluated inside a pre-existing direct import that
  //        strictly precedes `targetAbs` in `after` (and in `before`).
  const beforeDirect = collectDirectRuntimeImports(consumerBeforeText, consumerAbs, beforeReader);
  const afterDirect = collectDirectRuntimeImports(consumerAfterText, consumerAbs, afterReader);
  const targetKey = `local:${targetAbs}`;
  const beforePos = new Map<string, number>();
  beforeDirect.ordered.forEach((e, idx) => beforePos.set(e.key, idx));
  const afterPos = new Map<string, number>();
  afterDirect.ordered.forEach((e, idx) => afterPos.set(e.key, idx));
  const bIdx = beforePos.get(targetKey) ?? -1;
  const aIdx = afterPos.get(targetKey) ?? -1;
  if (aIdx < 0) return false;

  let sameDirectOrder = false;
  if (bIdx >= 0) {
    sameDirectOrder = true;
    for (let i = 0; i < bIdx; i++) {
      const prevKey = beforeDirect.ordered[i]!.key;
      const newPos = afterPos.get(prevKey);
      if (newPos === undefined || newPos > aIdx) {
        sameDirectOrder = false;
        break;
      }
    }
    if (sameDirectOrder) {
      for (let i = 0; i < aIdx; i++) {
        const curKey = afterDirect.ordered[i]!.key;
        const oldPos = beforePos.get(curKey);
        if (oldPos !== undefined && oldPos > bIdx) {
          sameDirectOrder = false;
          break;
        }
      }
    }
  }

  // Compute modules guaranteed to have already evaluated strictly BEFORE `targetAbs` in
  // BOTH `before` and `after`: transitive deps present in BOTH the before- and after-closures
  // of direct imports that already existed before `targetAbs` (or during consumer load when
  // `targetAbs` was not directly imported in `before`) and still precede `aIdx` in `after`.
  const strictlyPrecedingLocal = new Set<string>();
  const strictlyPrecedingExternal = new Set<string>();
  for (let i = 0; i < aIdx; i++) {
    const entry = afterDirect.ordered[i]!;
    const oldPos = beforePos.get(entry.key);
    if (oldPos === undefined) continue;
    if (bIdx >= 0 && oldPos >= bIdx) continue;
    if (entry.kind === "external") {
      strictlyPrecedingExternal.add(entry.spec);
      continue;
    }
    const bTxt = beforeReader(entry.abs);
    const aTxt = afterReader(entry.abs);
    if (bTxt === null || aTxt === null) continue;
    const bCl = collectTransitiveRuntimeImports(entry.abs, bTxt, beforeReader);
    const aCl = collectTransitiveRuntimeImports(entry.abs, aTxt, afterReader);
    strictlyPrecedingLocal.add(entry.abs);
    for (const m of aCl.local) {
      if (bCl.local.has(m)) strictlyPrecedingLocal.add(m);
    }
    for (const ext of aCl.externalSpecs) {
      if (bCl.externalSpecs.has(ext)) strictlyPrecedingExternal.add(ext);
    }
  }

  let newPredecessorReachesTarget = false;
  if (sameDirectOrder || strictlyPrecedingLocal.has(targetAbs)) {
    // A NEW direct import inserted ahead of `targetAbs` whose after-closure reaches
    // `targetAbs` would evaluate the target's pre-existing effects earlier than before:
    // disqualify both fast paths and fall through to the strict zero-effects check
    // (which then checks `targetAbs` itself unconditionally).
    for (let i = 0; i < aIdx && !newPredecessorReachesTarget; i++) {
      const entry = afterDirect.ordered[i]!;
      if (entry.kind !== "local" || beforePos.has(entry.key)) continue;
      const txt = afterReader(entry.abs);
      if (txt === null) {
        newPredecessorReachesTarget = true;
        break;
      }
      const cl = collectTransitiveRuntimeImports(entry.abs, txt, afterReader);
      if (cl.hasUnreadable || cl.local.has(targetAbs)) newPredecessorReachesTarget = true;
    }
  }
  if ((sameDirectOrder || strictlyPrecedingLocal.has(targetAbs)) && !newPredecessorReachesTarget) {
    // `targetAbs` already evaluated at this point (or earlier inside an unchanged preceding
    // direct import) in both `before` and `after`; ensure it added no new top-level side
    // effects and any newly added runtime imports are strictly pure.
    if (!hasNoAddedTopLevelEffects(targetAfterText, targetAbs, targetBeforeText)) return false;
    const targetDirectAfter = collectDirectRuntimeImports(targetAfterText, targetAbs, afterReader);
    const targetDirectBefore =
      targetBeforeText !== null
        ? collectDirectRuntimeImports(targetBeforeText, targetAbs, beforeReader)
        : { local: new Set<string>(), externalSpecs: new Set<string>(), ordered: [] };
    for (const ext of targetDirectAfter.externalSpecs) {
      if (!targetDirectBefore.externalSpecs.has(ext) && !strictlyPrecedingExternal.has(ext)) {
        return false;
      }
    }
    const checkQueue: string[] = [];
    const checked = new Set<string>([targetAbs]);
    for (const depAbs of targetDirectAfter.local) {
      if (!strictlyPrecedingLocal.has(depAbs) && !targetDirectBefore.local.has(depAbs)) {
        checkQueue.push(depAbs);
      }
    }
    while (checkQueue.length > 0) {
      const depAbs = checkQueue.pop()!;
      if (checked.has(depAbs) || strictlyPrecedingLocal.has(depAbs)) continue;
      checked.add(depAbs);
      const depText = afterReader(depAbs);
      if (depText === null || !hasNoAddedTopLevelEffects(depText, depAbs, null)) return false;
      const depDirect = collectDirectRuntimeImports(depText, depAbs, afterReader);
      for (const ext of depDirect.externalSpecs) {
        if (!strictlyPrecedingExternal.has(ext)) return false;
      }
      for (const nxt of depDirect.local) checkQueue.push(nxt);
    }
    return true;
  }

  // 3. `targetAbs` is newly directly imported (or moved ahead of an earlier direct import):
  //    every module in `targetAbs`'s runtime closure that was NOT already strictly preceding
  //    must have zero top-level side effects and introduce no new external runtime imports.
  const checked = new Set<string>();
  const queue: Array<{ abs: string; text: string }> = [{ abs: targetAbs, text: targetAfterText }];
  while (queue.length > 0) {
    const cur = queue.pop()!;
    if (checked.has(cur.abs) || (cur.abs !== targetAbs && strictlyPrecedingLocal.has(cur.abs))) continue;
    checked.add(cur.abs);
    if (!hasNoAddedTopLevelEffects(cur.text, cur.abs, null)) return false;
    const direct = collectDirectRuntimeImports(cur.text, cur.abs, afterReader);
    for (const ext of direct.externalSpecs) {
      if (!strictlyPrecedingExternal.has(ext)) return false;
    }
    for (const nextAbs of direct.local) {
      if (checked.has(nextAbs) || strictlyPrecedingLocal.has(nextAbs)) continue;
      const nextText = afterReader(nextAbs);
      if (nextText === null) return false;
      queue.push({ abs: nextAbs, text: nextText });
    }
  }
  return true;
}

/** Detect unexported top-level helpers removed from a changed file and replaced by a
 *  same-name named import from another module (`import { foo } from "./target"`).
 *  Replaces matching `removed` entries (or appends a cross-file `modified` pair when
 *  an unchanged caller in the file references the helper and signatures match) so
 *  Lean 4 + fuzz can formally prove `old_file::foo ≡ new_target::foo` and feed into
 *  unchanged-caller congruence and cross-file added-helper coverage. */
export function resolveCrossFileImportReplacements(
  files: readonly ChangedFile[],
  pairs: readonly ChangedCallablePair[],
  cwd: string,
  opts: { beforeReadFile?: VirtualFileReader; afterReadFile?: VirtualFileReader } = {},
): ChangedCallablePair[] {
  const normCwd = resolve(cwd);
  const beforeOverlay = new Map<string, string | null>();
  const afterOverlay = new Map<string, string | null>();
  const changedFileByAbs = new Map<string, ChangedFile>();

  for (const f of files) {
    if (f.beforeText !== null) beforeOverlay.set(resolve(normCwd, f.beforePath), f.beforeText);
    else beforeOverlay.set(resolve(normCwd, f.beforePath), null);
    if (f.afterText !== null) {
      const abs = resolve(normCwd, f.afterPath);
      afterOverlay.set(abs, f.afterText);
      changedFileByAbs.set(abs, f);
    } else {
      afterOverlay.set(resolve(normCwd, f.afterPath), null);
    }
  }

  const baseBefore = opts.beforeReadFile ?? readDiskTsFile;
  const baseAfter = opts.afterReadFile ?? readDiskTsFile;
  const beforeReader: VirtualFileReader = (absPath) => {
    const abs = resolve(absPath);
    if (beforeOverlay.has(abs)) return beforeOverlay.get(abs)!;
    return baseBefore(abs);
  };
  const afterReader: VirtualFileReader = (absPath) => {
    const abs = resolve(absPath);
    if (afterOverlay.has(abs)) return afterOverlay.get(abs)!;
    return baseAfter(abs);
  };

  const targetCache = new Map<
    string,
    {
      text: string;
      beforeText: string | null;
      relPath: string;
      unitMap: Map<string, CallableUnit>;
      exports: Map<string, string>;
      safety: FileTopLevelSafetySnapshot;
    } | null
  >();
  const loadTarget = (targetAbs: string) => {
    if (targetCache.has(targetAbs)) return targetCache.get(targetAbs)!;
    const text = afterReader(targetAbs);
    if (text === null) {
      targetCache.set(targetAbs, null);
      return null;
    }
    const changedF = changedFileByAbs.get(targetAbs);
    const beforeText = changedF ? changedF.beforeText : beforeReader(targetAbs);
    const relPath = changedF ? changedF.afterPath : relative(normCwd, targetAbs).split(sep).join("/");
    const units = extractCallables(text, relPath);
    const info = {
      text,
      beforeText,
      relPath,
      unitMap: new Map(units.map((u) => [u.name, u])),
      exports: collectExportedCallableMap(text, relPath, units),
      safety: collectFileTopLevelSafetySnapshot(text, relPath),
    };
    targetCache.set(targetAbs, info);
    return info;
  };

  const renamedBeforeByFile = new Map<string, Set<string>>();
  const removedIndexByFileAndName = new Map<string, number>();
  for (let i = 0; i < pairs.length; i++) {
    const p = pairs[i]!;
    if (p.changeKind === "renamed" && p.beforeName) {
      let s = renamedBeforeByFile.get(p.beforeFile);
      if (!s) {
        s = new Set();
        renamedBeforeByFile.set(p.beforeFile, s);
      }
      s.add(p.beforeName);
    } else if (p.changeKind === "removed" && p.beforeName) {
      removedIndexByFileAndName.set(`${p.beforeFile}::${p.beforeName}`, i);
    }
  }

  const out = [...pairs];

  for (const f of files) {
    if (f.beforeText === null || f.afterText === null) continue;
    const absF = resolve(normCwd, f.afterPath);
    const dirF = dirname(absF);
    const delta = hasSafeTopLevelDelta(f.beforeText, f.beforePath, f.afterText, f.afterPath);
    if (!delta.safe) continue;

    const beforeUnits = extractCallables(f.beforeText, f.beforePath);
    const afterUnits = extractCallables(f.afterText, f.afterPath);
    const beforeMap = new Map(beforeUnits.map((u) => [u.name, u]));
    const afterMap = new Map(afterUnits.map((u) => [u.name, u]));
    const renamedSet = renamedBeforeByFile.get(f.beforePath);

    // Collect references reachable from token-unchanged callables in `f` (including via
    // unchanged constructors/non-fn declarations) so we only append cross-file pairs when
    // either a `removed` pair exists OR an unchanged caller actually depends on the helper.
    const unchangedCallableRefs = new Set<string>();
    const afterNonFns = delta.afterNonFnCol.decls;
    const addTransitiveRefs = (seed: ReadonlySet<string>): void => {
      const visited = new Set<string>();
      const stack = [...seed];
      while (stack.length > 0) {
        const r = stack.pop()!;
        if (visited.has(r)) continue;
        visited.add(r);
        unchangedCallableRefs.add(r);
        const nf = afterNonFns.get(r);
        if (nf) {
          for (const nr of nf.referencedIds) stack.push(nr);
        }
        const ctor = delta.afterNonFnCol.constructors.get(r);
        if (ctor) {
          for (const cr of ctor.referencedIds) stack.push(cr);
        }
      }
    };
    for (const [name, bu] of beforeMap) {
      const au = afterMap.get(name);
      if (au && arraysEqual(bu.normalizedTokens, au.normalizedTokens)) {
        addTransitiveRefs(au.referencedIds);
      }
    }

    for (const bu of beforeUnits) {
      if (afterMap.has(bu.name)) continue;
      if (bu.exported) continue;
      if (bu.kind !== "function" && bu.kind !== "const-function") continue;
      if (renamedSet?.has(bu.name)) continue;
      if (delta.beforeNonFnCol.decls.has(bu.name) || delta.afterNonFnCol.decls.has(bu.name)) continue;

      const imp = delta.afterImp.bindings.get(bu.name);
      if (!imp || imp.isTypeOnly || imp.isNamespace) continue;

      const hit = resolveTsModuleFile([dirF], imp.spec, afterReader);
      if (!hit) continue;
      const targetAbs = resolve(hit.filePath);
      if (targetAbs === absF) continue;

      const targetInfo = loadTarget(targetAbs);
      if (!targetInfo) continue;

      const targetUnitName = targetInfo.exports.get(imp.exportedName);
      if (!targetUnitName) continue;
      const au = targetInfo.unitMap.get(targetUnitName);
      if (!au || au.name !== bu.name || au.kind !== bu.kind) continue;

      const beforeForm = delta.beforeSafety.constFnFormByName.get(bu.name);
      const afterForm = targetInfo.safety.constFnFormByName.get(au.name);
      if (beforeForm !== afterForm) continue;

      const removedKey = `${f.beforePath}::${bu.name}`;
      const removedIdx = removedIndexByFileAndName.get(removedKey);
      const neededForUnchanged = unchangedCallableRefs.has(bu.name) && bu.signatureKey === au.signatureKey;
      if (removedIdx === undefined && !neededForUnchanged) continue;

      if (
        !isImportReplacementTargetSafe(
          absF,
          f.beforeText,
          f.afterText,
          targetAbs,
          targetInfo.text,
          targetInfo.beforeText,
          beforeReader,
          afterReader,
        )
      ) {
        continue;
      }

      const replacementPair: ChangedCallablePair = {
        file: f.afterPath,
        beforeFile: f.beforePath,
        afterFile: targetInfo.relPath,
        changeKind: "modified",
        beforeName: bu.name,
        afterName: au.name,
        displayName: bu.displayName,
        exported: false,
        beforeText: f.beforeText,
        afterText: targetInfo.text,
        beforeLine: bu.startLine,
        afterLine: au.startLine,
        importedFromFile: targetInfo.relPath,
      };
      if (removedIdx !== undefined) {
        out[removedIdx] = replacementPair;
      } else {
        out.push(replacementPair);
      }
    }
  }

  return out;
}

function areImpureTopRefsClean(
  impureTopRefs: ReadonlySet<string>,
  taintedSymbols: ReadonlySet<string>,
  taintedClassRefs: ReadonlySet<string>,
  semanticChangeNames: ReadonlySet<string>,
  directlyModified: ReadonlySet<string>,
  directProven: ReadonlyMap<string, AuditedEntryOutcome>,
  afterMap: ReadonlyMap<string, CallableUnit>,
  afterNonFnCol: TopLevelNonFnCollection,
  typeErasureProven?: ReadonlyMap<string, AuditedEntryOutcome>,
): boolean {
  if (impureTopRefs.size === 0) return true;
  const afterNonFns = afterNonFnCol.decls;
  const classFieldsByOwner = new Map<string, string[]>();
  for (const [key, info] of afterNonFns) {
    if (!info.classFieldOwner) continue;
    const arr = classFieldsByOwner.get(info.classFieldOwner);
    if (arr) arr.push(key);
    else classFieldsByOwner.set(info.classFieldOwner, [key]);
  }
  const classCallablesByOwner = new Map<string, string[]>();
  for (const [name, u] of afterMap) {
    const cls = classPrefixOf(u);
    if (!cls) continue;
    const arr = classCallablesByOwner.get(cls);
    if (arr) arr.push(name);
    else classCallablesByOwner.set(cls, [name]);
  }
  const visitedCallables = new Set<string>();
  const visitedNonFns = new Set<string>();
  const visitedClassMembers = new Set<string>();
  const stack: Array<{ kind: "callable" | "nonfn"; name: string; ownClassOnly?: boolean }> = [];

  const checkRef = (r: string): boolean => {
    if (taintedSymbols.has(r) || taintedClassRefs.has(r) || semanticChangeNames.has(r)) return false;
    if (directProven.has(r)) return true;
    if (afterMap.has(r)) {
      if (directlyModified.has(r) && !typeErasureProven?.has(r)) return false;
      if (!visitedCallables.has(r)) stack.push({ kind: "callable", name: r });
    } else if (afterNonFns.has(r)) {
      if (!visitedNonFns.has(r) || (classCallablesByOwner.has(r) && !visitedClassMembers.has(r))) {
        stack.push({ kind: "nonfn", name: r });
      }
    }
    return true;
  };

  for (const r of impureTopRefs) {
    if (!checkRef(r)) return false;
  }
  while (stack.length > 0) {
    const item = stack.pop()!;
    if (item.kind === "callable") {
      if (visitedCallables.has(item.name)) continue;
      visitedCallables.add(item.name);
      const u = afterMap.get(item.name);
      if (!u) return false;
      const cls = classPrefixOf(u);
      if (cls && taintedSymbols.has(cls)) return false;
      if (cls && afterNonFns.has(cls) && !visitedNonFns.has(cls)) {
        stack.push({ kind: "nonfn", name: cls, ownClassOnly: true });
      }
      for (const r of u.referencedIds) {
        if (r !== item.name && !checkRef(r)) return false;
      }
    } else {
      if (!visitedNonFns.has(item.name)) {
        visitedNonFns.add(item.name);
        const nf = afterNonFns.get(item.name);
        if (nf) {
          for (const r of nf.referencedIds) {
            if (r !== item.name && !checkRef(r)) return false;
          }
        }
        const ctor = afterNonFnCol.constructors.get(item.name);
        if (ctor) {
          for (const r of ctor.referencedIds) {
            if (r !== item.name && !checkRef(r)) return false;
          }
        }
        for (const fieldKey of classFieldsByOwner.get(item.name) ?? []) {
          if (!visitedNonFns.has(fieldKey)) stack.push({ kind: "nonfn", name: fieldKey });
        }
      }
      if (!item.ownClassOnly && !visitedClassMembers.has(item.name)) {
        visitedClassMembers.add(item.name);
        for (const mName of classCallablesByOwner.get(item.name) ?? []) {
          if (!checkRef(mName)) return false;
        }
      }
    }
  }
  return true;
}

type CongruenceImportTarget =
  | { kind: "local"; abs: string }
  | { kind: "safe-external"; key: string }
  | { kind: "unresolved" };

function resolveCongruenceImportTarget(
  fromDir: string,
  spec: string,
  reader: VirtualFileReader,
  normCwd: string,
  changedRealPaths: readonly string[],
): CongruenceImportTarget {
  if (spec.startsWith("#")) {
    try {
      const pkgHit = resolvePackageImports(spec, fromDir, {
        readFile: reader,
        resolveLocal: (absBase) => resolveLocalFromBase(absBase, reader, normCwd),
      });
      if (pkgHit.kind === "builtin") {
        return { kind: "safe-external", key: `builtin:${pkgHit.spec}` };
      }
      if (!pkgHit.isExternalPkg) {
        return { kind: "local", abs: resolve(pkgHit.entryFile) };
      }
      let realPkgDir: string;
      try {
        realPkgDir = realpathSync(pkgHit.pkgDir);
      } catch {
        return { kind: "unresolved" };
      }
      const normPkg = realPkgDir.endsWith(sep) ? realPkgDir : `${realPkgDir}${sep}`;
      for (const cp of changedRealPaths) {
        if (cp === realPkgDir || cp.startsWith(normPkg)) return { kind: "unresolved" };
      }
      return { kind: "safe-external", key: `ext:${resolve(pkgHit.entryFile)}` };
    } catch {
      // Fall through to tsconfig/relative lookup below.
    }
  }
  const hit = resolveTsModuleFile([fromDir], spec, reader);
  if (hit) return { kind: "local", abs: resolve(hit.filePath) };
  if (isSafeExternalNpmSpecifier(fromDir, spec, changedRealPaths)) {
    return { kind: "safe-external", key: `npm:${spec}` };
  }
  return { kind: "unresolved" };
}

function sameCongruenceImportTarget(a: CongruenceImportTarget, b: CongruenceImportTarget): boolean {
  if (a.kind !== b.kind) return false;
  if (a.kind === "local") return a.abs === (b as { kind: "local"; abs: string }).abs;
  if (a.kind === "safe-external") return a.key === (b as { kind: "safe-external"; key: string }).key;
  return true;
}

interface ModuleExportSurface {
  runtimeDeclaredNames: Set<string>;
  localRuntimeExports: Set<string>;
  hasUnsupportedExport: boolean;
  typeOnlyExports: Set<string>;
  constExports: Map<string, string>;
  enumExports: Map<string, string>;
  reExports: {
    named: Array<{ exportedName: string; origName: string; spec: string }>;
    stars: Array<{ spec: string }>;
    namespaces: Array<{ exportedName: string; spec: string }>;
  };
  classHasExternalExtends: Set<string>;
}

function collectBindingNamesInto(b: ts.BindingName, out: Set<string>): void {
  if (ts.isIdentifier(b)) {
    out.add(b.text);
  } else if (ts.isObjectBindingPattern(b)) {
    for (const el of b.elements) collectBindingNamesInto(el.name, out);
  } else if (ts.isArrayBindingPattern(b)) {
    for (const el of b.elements) if (ts.isBindingElement(el)) collectBindingNamesInto(el.name, out);
  }
}

function analyzeModuleExportSurface(sourceText: string, fileName: string): ModuleExportSurface {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const runtimeDeclaredNames = new Set<string>();
  const localRuntimeExports = new Set<string>();
  const typeDeclaredNames = new Set<string>();
  const typeOnlyExports = new Set<string>();
  const constNames = new Set<string>();
  const enumNames = new Set<string>();
  const classNames = new Set<string>();
  const constExports = new Map<string, string>();
  const enumExports = new Map<string, string>();
  const classHasExternalExtends = new Set<string>();
  const reExports: ModuleExportSurface["reExports"] = { named: [], stars: [], namespaces: [] };
  let hasUnsupportedExport = false;

  // Pass 1: collect all top-level runtime & type declarations.
  for (const stmt of sf.statements) {
    if (hasModifier(stmt, ts.SyntaxKind.DeclareKeyword)) continue;
    if (ts.isImportDeclaration(stmt) && stmt.importClause && !stmt.importClause.isTypeOnly) {
      if (stmt.importClause.name) runtimeDeclaredNames.add(stmt.importClause.name.text);
      const nb = stmt.importClause.namedBindings;
      if (nb && ts.isNamedImports(nb)) {
        for (const el of nb.elements) {
          if (!el.isTypeOnly) runtimeDeclaredNames.add(el.name.text);
        }
      } else if (nb && ts.isNamespaceImport(nb)) {
        runtimeDeclaredNames.add(nb.name.text);
      }
    } else if (ts.isFunctionDeclaration(stmt) && stmt.body) {
      if (stmt.name) {
        runtimeDeclaredNames.add(stmt.name.text);
        if (hasExportModifier(stmt)) {
          localRuntimeExports.add(hasModifier(stmt, ts.SyntaxKind.DefaultKeyword) ? "default" : stmt.name.text);
        }
      } else if (hasExportModifier(stmt)) {
        localRuntimeExports.add("default");
      }
    } else if (ts.isClassDeclaration(stmt)) {
      if (stmt.name) {
        runtimeDeclaredNames.add(stmt.name.text);
        classNames.add(stmt.name.text);
        if (hasExportModifier(stmt)) {
          localRuntimeExports.add(hasModifier(stmt, ts.SyntaxKind.DefaultKeyword) ? "default" : stmt.name.text);
        }
      } else if (hasExportModifier(stmt)) {
        localRuntimeExports.add("default");
      }
    } else if (ts.isEnumDeclaration(stmt)) {
      runtimeDeclaredNames.add(stmt.name.text);
      enumNames.add(stmt.name.text);
      if (hasExportModifier(stmt)) {
        localRuntimeExports.add(stmt.name.text);
        enumExports.set(stmt.name.text, stmt.name.text);
      }
    } else if (ts.isVariableStatement(stmt)) {
      const isConst = (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0;
      const exported = hasExportModifier(stmt);
      for (const decl of stmt.declarationList.declarations) {
        const names = new Set<string>();
        collectBindingNamesInto(decl.name, names);
        for (const n of names) {
          runtimeDeclaredNames.add(n);
          if (exported) localRuntimeExports.add(n);
        }
        if (isConst && ts.isIdentifier(decl.name)) {
          constNames.add(decl.name.text);
          if (exported) constExports.set(decl.name.text, decl.name.text);
        }
      }
    } else if (ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt)) {
      typeDeclaredNames.add(stmt.name.text);
      if (hasExportModifier(stmt)) typeOnlyExports.add(stmt.name.text);
    } else if (ts.isModuleDeclaration(stmt)) {
      if (ts.isIdentifier(stmt.name)) runtimeDeclaredNames.add(stmt.name.text);
      if (hasExportModifier(stmt)) hasUnsupportedExport = true;
    }
  }

  // Pass 2: collect class heritage (external extends) and explicit export/re-export statements.
  for (const stmt of sf.statements) {
    if (hasModifier(stmt, ts.SyntaxKind.DeclareKeyword)) continue;
    if (ts.isClassDeclaration(stmt) && stmt.name && stmt.heritageClauses) {
      for (const hc of stmt.heritageClauses) {
        if (hc.token !== ts.SyntaxKind.ExtendsKeyword) continue;
        for (const t of hc.types) {
          if (!ts.isIdentifier(t.expression) || !classNames.has(t.expression.text)) {
            classHasExternalExtends.add(stmt.name.text);
          }
        }
      }
    } else if (ts.isExportAssignment(stmt)) {
      if (stmt.isExportEquals) {
        hasUnsupportedExport = true;
      } else {
        localRuntimeExports.add("default");
        if (ts.isIdentifier(stmt.expression)) {
          const local = stmt.expression.text;
          if (constNames.has(local)) constExports.set("default", local);
          if (enumNames.has(local)) enumExports.set("default", local);
        }
      }
    } else if (ts.isExportDeclaration(stmt)) {
      if (stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
        if (stmt.isTypeOnly) continue;
        const spec = stmt.moduleSpecifier.text;
        if (!stmt.exportClause) {
          reExports.stars.push({ spec });
        } else if (ts.isNamespaceExport(stmt.exportClause)) {
          reExports.namespaces.push({ exportedName: stmt.exportClause.name.text, spec });
        } else if (ts.isNamedExports(stmt.exportClause)) {
          for (const el of stmt.exportClause.elements) {
            if (el.isTypeOnly) continue;
            const exportedName = el.name.text;
            const origName = el.propertyName ? el.propertyName.text : exportedName;
            reExports.named.push({ exportedName, origName, spec });
          }
        }
      } else if (stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
        for (const el of stmt.exportClause.elements) {
          const exported = el.name.text;
          const local = el.propertyName ? el.propertyName.text : exported;
          if (stmt.isTypeOnly || el.isTypeOnly) {
            if (!localRuntimeExports.has(exported)) typeOnlyExports.add(exported);
            continue;
          }
          if (runtimeDeclaredNames.has(local)) {
            localRuntimeExports.add(exported);
            if (constNames.has(local)) constExports.set(exported, local);
            if (enumNames.has(local)) enumExports.set(exported, local);
          } else if (typeDeclaredNames.has(local)) {
            typeOnlyExports.add(exported);
          } else {
            // Unknown local binding (e.g. type-only import re-exported without `type`):
            // check conservatively — if not declared as runtime, treat as type-only only if type-declared.
            localRuntimeExports.add(exported);
          }
        }
      }
    }
  }

  // Never mark a name as pure type-only if it is ALSO exported as a runtime value.
  for (const rName of localRuntimeExports) typeOnlyExports.delete(rName);

  return {
    runtimeDeclaredNames,
    localRuntimeExports,
    hasUnsupportedExport,
    typeOnlyExports,
    constExports,
    enumExports,
    reExports,
    classHasExternalExtends,
  };
}

function isRuntimeNonReferenceIdent(n: ts.Identifier): boolean {
  const p = n.parent;
  if (!p) return false;
  if (ts.isPropertyAccessExpression(p) && p.name === n) return true;
  if (ts.isPropertyAssignment(p) && p.name === n) return true;
  if (ts.isMethodDeclaration(p) && p.name === n) return true;
  if (ts.isGetAccessorDeclaration(p) && p.name === n) return true;
  if (ts.isSetAccessorDeclaration(p) && p.name === n) return true;
  if (ts.isPropertyDeclaration(p) && p.name === n) return true;
  if (ts.isVariableDeclaration(p) && p.name === n) return true;
  if (ts.isParameter(p) && p.name === n) return true;
  if ((ts.isFunctionDeclaration(p) || ts.isFunctionExpression(p)) && p.name === n) return true;
  if ((ts.isClassDeclaration(p) || ts.isClassExpression(p)) && p.name === n) return true;
  if ((ts.isEnumDeclaration(p) || ts.isEnumMember(p)) && p.name === n) return true;
  if (ts.isBindingElement(p) && (p.propertyName === n || p.name === n)) return true;
  if (ts.isLabeledStatement(p) && p.label === n) return true;
  if ((ts.isBreakStatement(p) || ts.isContinueStatement(p)) && p.label === n) return true;
  return false;
}

function inspectNamespaceUsage(node: ts.Node, nsName: string): { escapesWhole: boolean; accessedProps: Set<string> } {
  const accessedProps = new Set<string>();
  let escapesWhole = false;

  const isScopeNode = (n: ts.Node): n is ts.FunctionLikeDeclarationBase =>
    ts.isFunctionDeclaration(n) ||
    ts.isFunctionExpression(n) ||
    ts.isArrowFunction(n) ||
    ts.isMethodDeclaration(n) ||
    ts.isConstructorDeclaration(n) ||
    ts.isGetAccessorDeclaration(n) ||
    ts.isSetAccessorDeclaration(n);

  const walk = (n: ts.Node, shadowed: boolean): void => {
    if (shadowed || escapesWhole) return;
    if (
      ts.isTypeNode(n) ||
      ts.isTypeParameterDeclaration(n) ||
      ts.isInterfaceDeclaration(n) ||
      ts.isTypeAliasDeclaration(n) ||
      ts.isImportDeclaration(n) ||
      ts.isExportDeclaration(n)
    ) {
      return;
    }
    if (ts.isHeritageClause(n) && n.token === ts.SyntaxKind.ImplementsKeyword) return;
    if (isScopeNode(n)) {
      const bound = new Set<string>();
      for (const p of n.parameters) collectBindingNamesInto(p.name, bound);
      if (n.name && ts.isIdentifier(n.name) && (ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n))) {
        bound.add(n.name.text);
      }
      if (bound.has(nsName)) return;
      if (n.body) {
        const localBound = new Set<string>();
        const scanLocals = (inner: ts.Node): void => {
          if (inner !== n && isScopeNode(inner)) return;
          if (ts.isVariableDeclaration(inner)) collectBindingNamesInto(inner.name, localBound);
          else if ((ts.isFunctionDeclaration(inner) || ts.isClassDeclaration(inner)) && inner.name) {
            localBound.add(inner.name.text);
          }
          ts.forEachChild(inner, scanLocals);
        };
        scanLocals(n.body);
        if (localBound.has(nsName)) return;
      }
      for (const p of n.parameters) if (p.initializer) walk(p.initializer, false);
      if (n.body) walk(n.body, false);
      return;
    }
    if (ts.isCatchClause(n)) {
      if (n.variableDeclaration) {
        const bound = new Set<string>();
        collectBindingNamesInto(n.variableDeclaration.name, bound);
        if (bound.has(nsName)) return;
      }
      walk(n.block, false);
      return;
    }
    if (ts.isIdentifier(n) && n.text === nsName && !isRuntimeNonReferenceIdent(n)) {
      const p = n.parent;
      if (p && ts.isPropertyAccessExpression(p) && p.expression === n) {
        const gp = p.parent;
        const isMutated =
          gp !== undefined &&
          (ts.isDeleteExpression(gp) ||
            (ts.isBinaryExpression(gp) && isAssignmentOperator(gp.operatorToken.kind) && gp.left === p) ||
            ((ts.isPrefixUnaryExpression(gp) || ts.isPostfixUnaryExpression(gp)) &&
              (gp.operator === ts.SyntaxKind.PlusPlusToken || gp.operator === ts.SyntaxKind.MinusMinusToken)));
        if (isMutated) escapesWhole = true;
        else accessedProps.add(p.name.text);
      } else {
        escapesWhole = true;
      }
      return;
    }
    ts.forEachChild(n, (c) => walk(c, false));
  };

  walk(node, false);
  return { escapesWhole, accessedProps };
}

const REFLECTION_PROP_NAMES = new Set([
  "getOwnPropertyNames",
  "getOwnPropertyDescriptors",
  "getOwnPropertyDescriptor",
  "ownKeys",
  "prototype",
]);

function hasUnsafeClassUsageForAddedPrivateMethods(
  node: ts.Node,
  clsLocalName: string,
  addedPrivNames: ReadonlySet<string>,
): boolean {
  let unsafe = false;
  const walk = (n: ts.Node): void => {
    if (unsafe) return;
    if (
      ts.isTypeNode(n) ||
      ts.isTypeParameterDeclaration(n) ||
      ts.isInterfaceDeclaration(n) ||
      ts.isTypeAliasDeclaration(n) ||
      ts.isImportDeclaration(n) ||
      ts.isExportDeclaration(n)
    ) {
      return;
    }
    if (ts.isHeritageClause(n)) {
      if (n.token === ts.SyntaxKind.ImplementsKeyword) return;
      if (n.token === ts.SyntaxKind.ExtendsKeyword) {
        const refs = collectReferencedIds(n);
        if (refs.has(clsLocalName)) {
          unsafe = true;
          return;
        }
      }
    }
    if (ts.isForInStatement(n)) {
      unsafe = true;
      return;
    }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.InKeyword) {
      unsafe = true;
      return;
    }
    if (ts.isElementAccessExpression(n) && !ts.isNumericLiteral(n.argumentExpression)) {
      unsafe = true;
      return;
    }
    if (ts.isPropertyAccessExpression(n)) {
      const prop = n.name.text;
      if (addedPrivNames.has(prop) || REFLECTION_PROP_NAMES.has(prop)) {
        unsafe = true;
        return;
      }
    }
    ts.forEachChild(n, walk);
  };
  walk(node);
  return unsafe;
}

function setsEqual(a: ReadonlySet<string>, b: ReadonlySet<string>): boolean {
  if (a.size !== b.size) return false;
  for (const x of a) if (!b.has(x)) return false;
  return true;
}

interface ProvenBasisItem {
  label: string;
  proofMethod: "lean" | "type-erasure";
  axioms: string[];
}

interface SafeExportMeta {
  unitName: string;
  provenBasis: ProvenBasisItem[];
  isTypeOnly?: boolean;
  usesTopLevelThis?: boolean;
  addedPrivateMethods?: ReadonlySet<string>;
}

interface TargetExportSafety {
  safe: boolean;
  safeExportedUnits: Map<string, SafeExportMeta>;
  allExportsSafe: boolean;
  beforeRuntimeExports?: Set<string>;
  afterRuntimeExports?: Set<string>;
}

/** Sound unchanged-caller congruence across modified files:
 *  When a callable `g` in file `F` was NOT directly modified (identical normalized tokens,
 *  kind, and export visibility), no side-effect imports, top-level control flow, or impure
 *  initializers changed in `F`, and every symbol transitively reachable from `g` (through
 *  unchanged callables and unchanged const tables) is either untouched or a same-name
 *  directly-modified callable already proven equivalent (0 custom axioms, same callable
 *  kind/export surface, no fuzz discrepancy), then `g` is equivalent before/after by
 *  function-composition congruence. */
export function computeCongruentUnchangedCallers(
  files: readonly ChangedFile[],
  auditedEntries: readonly AuditedEntryOutcome[],
  cwd: string,
  opts: { beforeReadFile?: VirtualFileReader; afterReadFile?: VirtualFileReader } = {},
): Map<string, CongruentCallerResult> {
  const result = new Map<string, CongruentCallerResult>();
  if (auditedEntries.length === 0) return result;

  const normCwd = resolve(cwd);
  const changedFileByAbs = new Map<string, ChangedFile>();
  const changedAbsSet = new Set<string>();
  const afterOverlay = new Map<string, string | null>();
  const beforeOverlay = new Map<string, string | null>();
  for (const f of files) {
    const absA = resolve(normCwd, f.afterPath);
    const absB = resolve(normCwd, f.beforePath);
    const fileChanged = f.beforeText !== f.afterText || f.beforePath !== f.afterPath;
    if (f.afterText !== null) {
      afterOverlay.set(absA, f.afterText);
      if (fileChanged) {
        changedFileByAbs.set(absA, f);
        changedAbsSet.add(absA);
      }
    } else {
      afterOverlay.set(absB, null);
    }
    if (f.beforeText !== null) {
      beforeOverlay.set(absB, f.beforeText);
      if (fileChanged) {
        changedAbsSet.add(absB);
      }
    } else {
      beforeOverlay.set(absA, null);
    }
    if (f.beforePath !== f.afterPath) {
      if (!afterOverlay.has(absB)) afterOverlay.set(absB, null);
      if (!beforeOverlay.has(absA)) beforeOverlay.set(absA, null);
    }
  }
  const changedRealPaths: string[] = [];
  for (const p of changedAbsSet) {
    changedRealPaths.push(p);
    try {
      const rp = realpathSync(p);
      if (rp !== p) changedRealPaths.push(rp);
    } catch {
      // File may not exist on disk (git-ref or virtual unit test).
    }
  }
  const baseAfterReader = opts.afterReadFile ?? readDiskTsFile;
  const afterReader: VirtualFileReader = (absPath: string): string | null => {
    const abs = resolve(absPath);
    if (afterOverlay.has(abs)) return afterOverlay.get(abs)!;
    return baseAfterReader(abs);
  };
  const beforeReader: VirtualFileReader = (absPath: string): string | null => {
    const abs = resolve(absPath);
    if (beforeOverlay.has(abs)) return beforeOverlay.get(abs)!;
    return opts.beforeReadFile ? opts.beforeReadFile(abs) : baseAfterReader(abs);
  };

  // Index proven same-name modified entries across files (`abs::unitName`) for cross-file import checks.
  const effectiveEntries: AuditedEntryOutcome[] = auditedEntries.map((e) => ({ ...e }));
  const entriesByFile = new Map<string, AuditedEntryOutcome[]>();
  const provenCrossFileUnits = new Set<string>();
  for (const e of effectiveEntries) {
    const arr = entriesByFile.get(e.file);
    if (arr) arr.push(e);
    else entriesByFile.set(e.file, [e]);
    if (
      e.changeKind === "modified" &&
      e.verdict === "proven" &&
      (e.customAxioms ?? 0) === 0 &&
      e.fuzzStatus !== "discrepancy"
    ) {
      provenCrossFileUnits.add(`${resolve(normCwd, e.file)}::${e.name}`);
    }
  }

  // Transitive module dependency reachability check: returns true if `startAbs` (an unchanged module)
  // transitively imports/re-exports any module in `changedAbsSet`, or has any target switch /
  // unresolved non-builtin/non-external import in a multi-file diff.
  const reachesChangedCache = new Map<string, boolean>();
  const moduleReachesChanged = (startAbs: string): boolean => {
    const cached = reachesChangedCache.get(startAbs);
    if (cached !== undefined) return cached;
    const visited = new Set<string>();
    const stack = [resolve(startAbs)];
    let touchesChanged = false;
    while (stack.length > 0 && !touchesChanged) {
      const cur = stack.pop()!;
      if (visited.has(cur)) continue;
      visited.add(cur);
      if (changedAbsSet.has(cur)) {
        touchesChanged = true;
        break;
      }
      const text = afterReader(cur);
      if (text === null) {
        touchesChanged = true;
        break;
      }
      const curDir = dirname(cur);
      const sf = ts.createSourceFile(cur, text, ts.ScriptTarget.Latest, true);
      const specs: string[] = [];
      for (const stmt of sf.statements) {
        if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) {
          if (stmt.importClause?.isTypeOnly) continue;
          const nb = stmt.importClause?.namedBindings;
          if (
            stmt.importClause &&
            !stmt.importClause.name &&
            nb &&
            ts.isNamedImports(nb) &&
            nb.elements.length > 0 &&
            nb.elements.every((el) => el.isTypeOnly)
          ) {
            continue;
          }
          specs.push(stmt.moduleSpecifier.text);
        } else if (
          ts.isExportDeclaration(stmt) &&
          !stmt.isTypeOnly &&
          stmt.moduleSpecifier &&
          ts.isStringLiteral(stmt.moduleSpecifier)
        ) {
          if (
            stmt.exportClause &&
            ts.isNamedExports(stmt.exportClause) &&
            stmt.exportClause.elements.length > 0 &&
            stmt.exportClause.elements.every((el) => el.isTypeOnly)
          ) {
            continue;
          }
          specs.push(stmt.moduleSpecifier.text);
        }
      }
      for (const spec of specs) {
        const tgtA = resolveCongruenceImportTarget(curDir, spec, afterReader, normCwd, changedRealPaths);
        const tgtB = resolveCongruenceImportTarget(curDir, spec, beforeReader, normCwd, changedRealPaths);
        if (!sameCongruenceImportTarget(tgtA, tgtB)) {
          touchesChanged = true;
          break;
        }
        if (tgtA.kind === "local") {
          if (changedAbsSet.has(tgtA.abs)) {
            touchesChanged = true;
            break;
          }
          if (!visited.has(tgtA.abs)) stack.push(tgtA.abs);
        } else if (tgtA.kind === "unresolved") {
          touchesChanged = true;
          break;
        }
      }
    }
    reachesChangedCache.set(startAbs, touchesChanged);
    return touchesChanged;
  };

  const dedupeProvenBasis = (items: readonly ProvenBasisItem[]): ProvenBasisItem[] => {
    const byLabel = new Map<string, ProvenBasisItem>();
    for (const item of items) {
      const prev = byLabel.get(item.label);
      if (!prev) {
        byLabel.set(item.label, { label: item.label, proofMethod: item.proofMethod, axioms: [...item.axioms] });
      } else {
        if (item.proofMethod === "lean") prev.proofMethod = "lean";
        const ax = new Set([...prev.axioms, ...item.axioms]);
        prev.axioms = [...ax].sort();
      }
    }
    return [...byLabel.values()];
  };

  // Cache cross-file export maps and full safety for modified AND unchanged pass-through targets.
  // Cycle-guarded via `visitingTargets` so cross-file congruence is strictly well-founded.
  const targetExportSafetyCache = new Map<string, TargetExportSafety>();
  const visitingTargets = new Set<string>();
  const getTargetExportSafety = (targetAbs: string): TargetExportSafety => {
    const cached = targetExportSafetyCache.get(targetAbs);
    if (cached) return cached;
    const empty: TargetExportSafety = { safe: false, safeExportedUnits: new Map(), allExportsSafe: false };
    if (visitingTargets.has(targetAbs)) return empty;
    visitingTargets.add(targetAbs);
    try {
      const tf = changedFileByAbs.get(targetAbs);
      let beforeText: string;
      let afterText: string;
      let beforePath: string;
      let afterPath: string;
      if (tf) {
        if (tf.beforeText === null || tf.afterText === null || tf.beforePath !== tf.afterPath) {
          targetExportSafetyCache.set(targetAbs, empty);
          return empty;
        }
        beforeText = tf.beforeText;
        afterText = tf.afterText;
        beforePath = tf.beforePath;
        afterPath = tf.afterPath;
      } else {
        const txt = afterReader(targetAbs);
        const bTxt = beforeReader(targetAbs);
        if (txt === null || bTxt === null || txt !== bTxt) {
          targetExportSafetyCache.set(targetAbs, empty);
          return empty;
        }
        beforeText = bTxt;
        afterText = txt;
        beforePath = relative(normCwd, targetAbs).split(sep).join("/");
        afterPath = beforePath;
      }

      const isCompletelyUntouched = !changedAbsSet.has(targetAbs) && !moduleReachesChanged(targetAbs);
      const delta = hasSafeTopLevelDelta(beforeText, beforePath, afterText, afterPath);
      if (!delta.safe) {
        targetExportSafetyCache.set(targetAbs, empty);
        return empty;
      }
      const bUnits = extractCallables(beforeText, beforePath);
      const aUnits = extractCallables(afterText, afterPath);
      const bMap = new Map(bUnits.map((u) => [u.name, u]));
      const aMap = new Map(aUnits.map((u) => [u.name, u]));
      const aUnitNodes = collectCallableAstNodes(afterText, afterPath);
      const targetEntries = entriesByFile.get(afterPath) ?? [];
      const beforeSurface = analyzeModuleExportSurface(beforeText, beforePath);
      const afterSurface = analyzeModuleExportSurface(afterText, afterPath);

      const tTainted = new Set<string>(delta.taintedSymbols);
      const tTaintedClasses = new Set<string>();
      const tCrossFileProvenImports = new Map<string, ProvenBasisItem[]>();
      const tPartialSafeNamespaces = new Map<string, TargetExportSafety>();
      const tRestrictedClassImports = new Map<string, ReadonlySet<string>>();
      const tDir = dirname(targetAbs);
      const tHasOtherChanged = [...changedAbsSet].some((p) => p !== targetAbs);
      for (const ln of new Set([...delta.beforeImp.bindings.keys(), ...delta.afterImp.bindings.keys()])) {
        const bi = delta.beforeImp.bindings.get(ln);
        const ai = delta.afterImp.bindings.get(ln);
        if ((!bi || bi.isTypeOnly) && (!ai || ai.isTypeOnly)) continue;
        if (!bi || !ai || bi.key !== ai.key) {
          tTainted.add(ln);
          continue;
        }
        if (!ai.isTypeOnly && tHasOtherChanged) {
          const tgtA = resolveCongruenceImportTarget(tDir, ai.spec, afterReader, normCwd, changedRealPaths);
          const tgtB = resolveCongruenceImportTarget(tDir, ai.spec, beforeReader, normCwd, changedRealPaths);
          if (!sameCongruenceImportTarget(tgtA, tgtB)) {
            tTainted.add(ln);
          } else if (tgtA.kind === "local" && tgtA.abs !== targetAbs) {
            if (changedAbsSet.has(tgtA.abs) || moduleReachesChanged(tgtA.abs)) {
              const depInfo = getTargetExportSafety(tgtA.abs);
              if (!depInfo.safe) {
                tTainted.add(ln);
              } else if (ai.isNamespace) {
                if (depInfo.allExportsSafe) {
                  const basis: ProvenBasisItem[] = [];
                  for (const meta of depInfo.safeExportedUnits.values()) {
                    if (!meta.isTypeOnly) basis.push(...meta.provenBasis);
                  }
                  if (basis.length > 0) tCrossFileProvenImports.set(ln, dedupeProvenBasis(basis));
                } else {
                  tPartialSafeNamespaces.set(ln, depInfo);
                }
              } else {
                const meta = depInfo.safeExportedUnits.get(ai.exportedName);
                if (!meta) {
                  tTainted.add(ln);
                } else {
                  if (meta.provenBasis.length > 0) tCrossFileProvenImports.set(ln, meta.provenBasis);
                  if (meta.addedPrivateMethods) tRestrictedClassImports.set(ln, meta.addedPrivateMethods);
                }
              }
            }
          } else if (tgtA.kind === "unresolved") {
            tTainted.add(ln);
          }
        }
      }
      const tObjLitOwners = new Set<string>([
        ...delta.beforeNonFnCol.objectLiteralShapes.keys(),
        ...delta.afterNonFnCol.objectLiteralShapes.keys(),
      ]);
      const tAddedPrivateMethodsByClass = new Map<string, Set<string>>();
      const tAddedPrivateUnitNames = new Set<string>();
      for (const [name, bu] of bMap) {
        if (!aMap.has(name)) {
          tTainted.add(name);
          const cls = classPrefixOf(bu);
          if (cls) {
            tTainted.add(`${cls}__*`);
            tTaintedClasses.add(cls);
          }
        }
      }
      for (const [name, au] of aMap) {
        if (!bMap.has(name)) {
          tTainted.add(name);
          const cls = classPrefixOf(au);
          if (cls) {
            tTainted.add(`${cls}__*`);
            const mSuffix = memberSuffixOf(name);
            const isAddedClassPrivate = !au.exported && !tObjLitOwners.has(cls) && Boolean(mSuffix);
            if (isAddedClassPrivate) {
              tAddedPrivateUnitNames.add(name);
              let s = tAddedPrivateMethodsByClass.get(cls);
              if (!s) {
                s = new Set();
                tAddedPrivateMethodsByClass.set(cls, s);
              }
              s.add(mSuffix!);
            } else {
              tTaintedClasses.add(cls);
            }
          }
        }
      }
      const tDirectlyMod = new Set<string>();
      for (const [name, bu] of bMap) {
        const au = aMap.get(name);
        if (au && (!arraysEqual(bu.normalizedTokens, au.normalizedTokens) || bu.kind !== au.kind || bu.exported !== au.exported)) {
          tDirectlyMod.add(name);
        }
      }
      const tDirectProven = new Map<string, AuditedEntryOutcome>();
      const tTypeErasureProven = new Map<string, AuditedEntryOutcome>();
      const tSemChange = new Set<string>();
      for (const e of targetEntries) {
        if (e.verdict === "semantic-change") {
          tSemChange.add(e.name);
          continue;
        }
        if (
          e.changeKind === "modified" &&
          e.verdict === "proven" &&
          (e.customAxioms ?? 0) === 0 &&
          e.fuzzStatus !== "discrepancy" &&
          e.importedFromFile &&
          (e.proofMethod === "lean" || e.proofMethod === "type-erasure")
        ) {
          const bu = bMap.get(e.name);
          if (
            bu &&
            !aMap.has(e.name) &&
            !bu.exported &&
            (bu.kind === "function" || bu.kind === "const-function") &&
            !delta.beforeNonFnCol.decls.has(e.name) &&
            !delta.afterNonFnCol.decls.has(e.name)
          ) {
            const imp = delta.afterImp.bindings.get(e.name);
            const expectedTargetAbs = resolve(normCwd, e.importedFromFile);
            const tgt =
              imp && !imp.isTypeOnly && !imp.isNamespace
                ? resolveCongruenceImportTarget(tDir, imp.spec, afterReader, normCwd, changedRealPaths)
                : undefined;
            const resolvedTargetAbs = tgt?.kind === "local" ? tgt.abs : undefined;
            if (imp && resolvedTargetAbs && resolvedTargetAbs === expectedTargetAbs && resolvedTargetAbs !== targetAbs) {
              const tText = afterReader(resolvedTargetAbs);
              const tF = changedFileByAbs.get(resolvedTargetAbs);
              const tBeforeText = tF ? tF.beforeText : beforeReader(resolvedTargetAbs);
              if (tText !== null) {
                const subUnits = extractCallables(tText, e.importedFromFile);
                const subExports = collectExportedCallableMap(tText, e.importedFromFile, subUnits);
                const subUnitName = subExports.get(imp.exportedName);
                const au = subUnitName ? subUnits.find((u) => u.name === subUnitName) : undefined;
                const subSafety = collectFileTopLevelSafetySnapshot(tText, e.importedFromFile);
                const sameForm = delta.beforeSafety.constFnFormByName.get(e.name) === subSafety.constFnFormByName.get(e.name);
                if (
                  au &&
                  au.name === bu.name &&
                  au.kind === bu.kind &&
                  sameForm &&
                  isImportReplacementTargetSafe(targetAbs, beforeText, afterText, resolvedTargetAbs, tText, tBeforeText, beforeReader, afterReader)
                ) {
                  tTainted.delete(e.name);
                  tDirectProven.set(e.name, e);
                }
              }
            }
          }
          continue;
        }
        if (
          e.changeKind === "modified" &&
          e.verdict === "proven" &&
          (e.customAxioms ?? 0) === 0 &&
          e.fuzzStatus !== "discrepancy"
        ) {
          const bu = bMap.get(e.name);
          const au = aMap.get(e.name);
          const sameForm = delta.beforeSafety.constFnFormByName.get(e.name) === delta.afterSafety.constFnFormByName.get(e.name);
          const exportCompatible = bu && au && (bu.exported === au.exported || (!bu.exported && au.exported));
          if (bu && au && bu.kind === au.kind && exportCompatible && sameForm) {
            if (e.proofMethod === "type-erasure" && !e.congruent) {
              tTypeErasureProven.set(e.name, e);
            } else if (tDirectlyMod.has(e.name) || e.proofMethod === "lean" || e.congruent) {
              tDirectProven.set(e.name, e);
            }
          }
        }
      }
      for (const name of tDirectlyMod) {
        if (!tDirectProven.has(name) && !tTypeErasureProven.has(name)) {
          const u = aMap.get(name) ?? bMap.get(name);
          const cls = u ? classPrefixOf(u) : undefined;
          if (cls) {
            tTainted.add(`${cls}__*`);
            tTaintedClasses.add(cls);
          }
        }
      }
      const tAllBaseBySub = new Map<string, string>([
        ...collectSameFileClassInheritance(beforeText, beforePath),
        ...collectSameFileClassInheritance(afterText, afterPath),
      ]);
      const taintTargetBaseOverridesFor = (unitName: string): void => {
        const u = aMap.get(unitName) ?? bMap.get(unitName);
        const subCls = u ? classPrefixOf(u) : undefined;
        const m = memberSuffixOf(unitName);
        if (!subCls || !m) return;
        for (const anc of collectAncestorBases(subCls, tAllBaseBySub)) {
          tTainted.add(`${anc}__${m}`);
          if (u?.kind === "static-method") tTainted.add(`${anc}__static__${m}`);
        }
      };
      for (const name of bMap.keys()) if (!aMap.has(name)) taintTargetBaseOverridesFor(name);
      for (const name of aMap.keys()) if (!bMap.has(name)) taintTargetBaseOverridesFor(name);
      for (const name of tDirectlyMod) {
        if (!tDirectProven.has(name) && !tTypeErasureProven.has(name)) taintTargetBaseOverridesFor(name);
      }
      for (const name of tSemChange) {
        const u = aMap.get(name) ?? bMap.get(name);
        const cls = u ? classPrefixOf(u) : undefined;
        if (cls) {
          tTainted.add(`${cls}__*`);
          tTaintedClasses.add(cls);
        }
        taintTargetBaseOverridesFor(name);
      }
      // Also taint base members when a subclass modifies/adds/removes a non-callable override
      // (fields, setters, auto-accessors, computed members, or constructor field writes).
      const tBeforeNonFns = delta.beforeNonFnCol.decls;
      const tAfterNonFnsPre = delta.afterNonFnCol.decls;
      for (const key of new Set([...tBeforeNonFns.keys(), ...tAfterNonFnsPre.keys()])) {
        const bInfo = tBeforeNonFns.get(key);
        const aInfo = tAfterNonFnsPre.get(key);
        if (bInfo && aInfo && arraysEqual(bInfo.tokens, aInfo.tokens)) continue;
        const owner = bInfo?.classFieldOwner ?? aInfo?.classFieldOwner;
        if (owner) {
          const m = memberSuffixOf(key);
          if (m) {
            for (const anc of collectAncestorBases(owner, tAllBaseBySub)) {
              tTainted.add(`${anc}__${m}`);
              if (bInfo?.isStatic || aInfo?.isStatic) tTainted.add(`${anc}__static__${m}`);
            }
          }
        } else if (tAllBaseBySub.has(key)) {
          const ancs = collectAncestorBases(key, tAllBaseBySub);
          for (const sn of new Set([...(bInfo?.setterAccessorNames ?? []), ...(aInfo?.setterAccessorNames ?? [])])) {
            for (const anc of ancs) tTainted.add(`${anc}__${sn}`);
          }
          if (bInfo?.hasComputedHeaderMember || aInfo?.hasComputedHeaderMember) {
            for (const anc of ancs) tTainted.add(`${anc}__*`);
          }
        }
      }
      for (const subCls of tAllBaseBySub.keys()) {
        const bCtor = delta.beforeNonFnCol.constructors.get(subCls);
        const aCtor = delta.afterNonFnCol.constructors.get(subCls);
        if ((!bCtor && !aCtor) || (bCtor && aCtor && arraysEqual(bCtor.tokens, aCtor.tokens))) continue;
        const ancs = collectAncestorBases(subCls, tAllBaseBySub);
        const prefix = `${subCls}__`;
        for (const r of new Set([...(bCtor?.referencedIds ?? []), ...(aCtor?.referencedIds ?? [])])) {
          if (r.startsWith(prefix)) {
            const suffix = r.slice(prefix.length);
            for (const anc of ancs) tTainted.add(`${anc}__${suffix}`);
          }
        }
      }
      const tImpureTainted = new Set<string>([
        ...tTainted,
        ...tPartialSafeNamespaces.keys(),
        ...tRestrictedClassImports.keys(),
      ]);
      if (
        !areImpureTopRefsClean(
          delta.afterSafety.impureTopRefs,
          tImpureTainted,
          tTaintedClasses,
          tSemChange,
          tDirectlyMod,
          tDirectProven,
          aMap,
          delta.afterNonFnCol,
          tTypeErasureProven,
        )
      ) {
        targetExportSafetyCache.set(targetAbs, empty);
        return empty;
      }

      const tAfterNonFns = delta.afterNonFnCol.decls;
      const tClassFieldsByOwner = new Map<string, string[]>();
      for (const [key, info] of tAfterNonFns) {
        if (!info.classFieldOwner) continue;
        const arr = tClassFieldsByOwner.get(info.classFieldOwner);
        if (arr) arr.push(key);
        else tClassFieldsByOwner.set(info.classFieldOwner, [key]);
      }
      const tClassCallablesByOwner = new Map<string, string[]>();
      for (const [name, u] of aMap) {
        const cls = classPrefixOf(u);
        if (!cls) continue;
        const arr = tClassCallablesByOwner.get(cls);
        if (arr) arr.push(name);
        else tClassCallablesByOwner.set(cls, [name]);
      }

      // Check whether an unchanged callable or non-fn/class root inside `targetAbs`
      // has a 100% clean reachable closure (no tainted/unproven/semantic-change refs,
      // including all methods/getters of any referenced class), and collect any proven basis.
      const isTargetSymbolClean = (
        rootKind: "callable" | "nonfn",
        rootName: string,
        skipAddedPrivateUnits?: ReadonlySet<string>,
      ): { clean: boolean; provenBasis: ProvenBasisItem[] } => {
        const vCall = new Set<string>();
        const vNon = new Set<string>();
        const vClsMembers = new Set<string>();
        const provenBasis: ProvenBasisItem[] = [];
        const st: Array<{ kind: "callable" | "nonfn"; name: string; ownClassOnly?: boolean }> = [
          { kind: rootKind, name: rootName },
        ];
        const resolveTargetAncestorMember = (ownerCls: string, m: string, wantStatic: boolean): string | undefined => {
          for (const anc of collectAncestorBases(ownerCls, tAllBaseBySub)) {
            const staticCand = `${anc}__static__${m}`;
            const cand = `${anc}__${m}`;
            if (wantStatic) {
              if (aMap.has(staticCand) || tAfterNonFns.has(staticCand)) return staticCand;
              const u = aMap.get(cand);
              if (u && u.kind === "static-method") return cand;
              const nf = tAfterNonFns.get(cand);
              if (nf && nf.isStatic) return cand;
            } else {
              const u = aMap.get(cand);
              if (u && u.kind !== "static-method") return cand;
              const nf = tAfterNonFns.get(cand);
              if (nf && !nf.isStatic) return cand;
            }
          }
          return undefined;
        };
        const checkNodeSpecialImports = (node: ts.Node | undefined, refs: ReadonlySet<string>): boolean => {
          for (const r of refs) {
            const nsDep = tPartialSafeNamespaces.get(r);
            if (nsDep) {
              if (!node) return false;
              const usage = inspectNamespaceUsage(node, r);
              if (usage.escapesWhole) return false;
              for (const prop of usage.accessedProps) {
                const meta = nsDep.safeExportedUnits.get(prop);
                if (!meta || meta.usesTopLevelThis) return false;
                if (meta.addedPrivateMethods && hasUnsafeClassUsageForAddedPrivateMethods(node, prop, meta.addedPrivateMethods)) {
                  return false;
                }
                if (meta.provenBasis.length > 0) provenBasis.push(...meta.provenBasis);
              }
            }
            const privSet = tRestrictedClassImports.get(r);
            if (privSet) {
              if (!node || hasUnsafeClassUsageForAddedPrivateMethods(node, r, privSet)) return false;
            }
          }
          return true;
        };
        const checkR = (r: string, owner: string, ownerCls?: string, ownerIsStatic = false): boolean => {
          if (r === owner) return true;
          if (ownerCls && r.startsWith(`${ownerCls}__superstatic__`)) {
            const m = r.slice(`${ownerCls}__superstatic__`.length);
            const resolved = resolveTargetAncestorMember(ownerCls, m, true);
            if (!resolved) return false;
            return checkR(resolved, owner, ownerCls, true);
          }
          if (ownerCls && r.startsWith(`${ownerCls}__super__`)) {
            const m = r.slice(`${ownerCls}__super__`.length);
            const resolved = resolveTargetAncestorMember(ownerCls, m, false);
            if (!resolved) return false;
            return checkR(resolved, owner, ownerCls, false);
          }
          if (ownerCls && r.startsWith(`${ownerCls}__`) && !r.endsWith("__*") && !aMap.has(r) && !tAfterNonFns.has(r)) {
            const isStaticRef = r.startsWith(`${ownerCls}__static__`);
            const m = isStaticRef ? r.slice(`${ownerCls}__static__`.length) : r.slice(`${ownerCls}__`.length);
            const wantStatic = isStaticRef || ownerIsStatic;
            const resolved = resolveTargetAncestorMember(ownerCls, m, wantStatic);
            if (resolved) {
              if (!checkR(resolved, owner, ownerCls, wantStatic)) return false;
            }
          }
          if (skipAddedPrivateUnits?.has(r)) return true;
          if (tTainted.has(r) || tTaintedClasses.has(r) || tSemChange.has(r)) return false;
          if (tCrossFileProvenImports.has(r)) {
            provenBasis.push(...tCrossFileProvenImports.get(r)!);
          }
          if (tDirectProven.has(r)) {
            const dp = tDirectProven.get(r)!;
            provenBasis.push({ label: `${afterPath}::${r}`, proofMethod: dp.proofMethod ?? "lean", axioms: dp.axioms ?? [] });
            return true;
          }
          if (aMap.has(r)) {
            if (tDirectlyMod.has(r) && !tTypeErasureProven.has(r)) return false;
            if (tTypeErasureProven.has(r)) {
              provenBasis.push({ label: `${afterPath}::${r}`, proofMethod: "type-erasure", axioms: [] });
            }
            if (!vCall.has(r)) st.push({ kind: "callable", name: r });
          } else if (tAfterNonFns.has(r)) {
            if (!vNon.has(r) || (tClassCallablesByOwner.has(r) && !vClsMembers.has(r))) {
              st.push({ kind: "nonfn", name: r });
            }
          }
          return true;
        };
        while (st.length > 0) {
          const item = st.pop()!;
          if (item.kind === "callable") {
            if (vCall.has(item.name)) continue;
            vCall.add(item.name);
            if (tSemChange.has(item.name) || tTainted.has(item.name)) return { clean: false, provenBasis: [] };
            const u = aMap.get(item.name);
            if (!u) return { clean: false, provenBasis: [] };
            const cls = classPrefixOf(u);
            if (cls && tTainted.has(cls)) return { clean: false, provenBasis: [] };
            if (!checkNodeSpecialImports(aUnitNodes.get(item.name), u.referencedIds)) {
              return { clean: false, provenBasis: [] };
            }
            if (cls && tAfterNonFns.has(cls) && !vNon.has(cls)) {
              st.push({ kind: "nonfn", name: cls, ownClassOnly: true });
            }
            const isStaticU = u.kind === "static-method";
            for (const r of u.referencedIds) {
              if (!checkR(r, item.name, cls, isStaticU)) return { clean: false, provenBasis: [] };
            }
          } else {
            if (!vNon.has(item.name)) {
              vNon.add(item.name);
              const nf = tAfterNonFns.get(item.name);
              if (nf) {
                if (!checkNodeSpecialImports(nf.node, nf.referencedIds)) return { clean: false, provenBasis: [] };
                for (const r of nf.referencedIds) {
                  if (!checkR(r, item.name)) return { clean: false, provenBasis: [] };
                }
              }
              const ctor = delta.afterNonFnCol.constructors.get(item.name);
              if (ctor) {
                if (!checkNodeSpecialImports(ctor.node, ctor.referencedIds)) return { clean: false, provenBasis: [] };
                for (const r of ctor.referencedIds) {
                  if (!checkR(r, item.name)) return { clean: false, provenBasis: [] };
                }
              }
              for (const fk of tClassFieldsByOwner.get(item.name) ?? []) {
                if (!vNon.has(fk)) st.push({ kind: "nonfn", name: fk });
              }
            }
            if (!item.ownClassOnly && !vClsMembers.has(item.name)) {
              vClsMembers.add(item.name);
              for (const mName of tClassCallablesByOwner.get(item.name) ?? []) {
                if (!checkR(mName, item.name)) return { clean: false, provenBasis: [] };
              }
            }
          }
        }
        return { clean: true, provenBasis: dedupeProvenBasis(provenBasis) };
      };

      const safeExportedUnits = new Map<string, SafeExportMeta>();

      // 1. Exported top-level callables (`export function`, `export const f = () => ...`, `export { f }`).
      const beforeExports = collectExportedCallableMap(beforeText, beforePath, bUnits);
      const afterExports = collectExportedCallableMap(afterText, afterPath, aUnits);
      for (const [expName, unitName] of afterExports) {
        if (beforeExports.get(expName) !== unitName) continue;
        const unitAst = aUnitNodes.get(unitName);
        const usesTopLevelThis = unitAst ? nodeContainsThis(unitAst) : false;
        if (tDirectProven.has(unitName) && provenCrossFileUnits.has(`${targetAbs}::${unitName}`)) {
          const dp = tDirectProven.get(unitName)!;
          safeExportedUnits.set(expName, {
            unitName,
            provenBasis: [{ label: `${afterPath}::${unitName}`, proofMethod: dp.proofMethod ?? "lean", axioms: dp.axioms ?? [] }],
            usesTopLevelThis,
          });
          continue;
        }
        const bu = bMap.get(unitName);
        const au = aMap.get(unitName);
        const sameForm =
          delta.beforeSafety.constFnFormByName.get(unitName) === delta.afterSafety.constFnFormByName.get(unitName);
        if (
          bu &&
          au &&
          (!tDirectlyMod.has(unitName) || tTypeErasureProven.has(unitName)) &&
          !tSemChange.has(unitName) &&
          bu.kind === au.kind &&
          sameForm
        ) {
          const res = isTargetSymbolClean("callable", unitName);
          if (res.clean) {
            const basis = [...res.provenBasis];
            if (tTypeErasureProven.has(unitName)) {
              basis.push({ label: `${afterPath}::${unitName}`, proofMethod: "type-erasure", axioms: [] });
            }
            safeExportedUnits.set(expName, {
              unitName,
              provenBasis: dedupeProvenBasis(basis),
              usesTopLevelThis,
            });
          }
        }
      }

      // 2. Exported classes (`export class Foo`), including classes with newly extracted private methods
      //    covered by proven entry points (restricted on caller side against dynamic/reflection/subclass access).
      const beforeClasses = collectExportedClassMap(beforeText, beforePath);
      const afterClasses = collectExportedClassMap(afterText, afterPath);
      for (const [expName, clsName] of afterClasses) {
        if (beforeClasses.get(expName) !== clsName) continue;
        if (tTainted.has(clsName) || tTaintedClasses.has(clsName)) continue;
        const addedPrivs = tAddedPrivateMethodsByClass.get(clsName);
        if (!addedPrivs || addedPrivs.size === 0) {
          if (tTainted.has(`${clsName}__*`)) continue;
          const clsClean = isTargetSymbolClean("nonfn", clsName);
          if (!clsClean.clean) continue;
          const basis = [...clsClean.provenBasis];
          let allMembersSafe = true;
          for (const [mName, au] of aMap) {
            if (classPrefixOf(au) !== clsName) continue;
            if (tDirectProven.has(mName)) {
              const dp = tDirectProven.get(mName)!;
              basis.push({ label: `${afterPath}::${mName}`, proofMethod: dp.proofMethod ?? "lean", axioms: dp.axioms ?? [] });
              continue;
            }
            if ((tDirectlyMod.has(mName) && !tTypeErasureProven.has(mName)) || tSemChange.has(mName) || !bMap.has(mName)) {
              allMembersSafe = false;
              break;
            }
            const mClean = isTargetSymbolClean("callable", mName);
            if (!mClean.clean) {
              allMembersSafe = false;
              break;
            }
            basis.push(...mClean.provenBasis);
            if (tTypeErasureProven.has(mName)) {
              basis.push({ label: `${afterPath}::${mName}`, proofMethod: "type-erasure", axioms: [] });
            }
          }
          if (allMembersSafe) {
            safeExportedUnits.set(expName, { unitName: clsName, provenBasis: dedupeProvenBasis(basis) });
          }
        } else {
          // Newly extracted private methods: allow ONLY if no unknown superclass, no ancestor member collision,
          // no dynamic `this` (`cls__*`) in any member/ctor/header, every added private method is transitively
          // reached from a proven entry point of the class, and all pre-existing members are proven/clean.
          if (afterSurface.classHasExternalExtends.has(clsName)) continue;
          const ancs = collectAncestorBases(clsName, tAllBaseBySub);
          let overridesAncestor = false;
          for (const pName of addedPrivs) {
            for (const anc of ancs) {
              if (aMap.has(`${anc}__${pName}`) || aMap.has(`${anc}__static__${pName}`) || tAfterNonFns.has(`${anc}__${pName}`)) {
                overridesAncestor = true;
                break;
              }
            }
            if (overridesAncestor) break;
          }
          if (overridesAncestor) continue;

          const clsAddedPrivUnits = new Set<string>();
          const clsUnits: CallableUnit[] = [];
          let hasWildcardThis = false;
          for (const [mName, au] of aMap) {
            if (classPrefixOf(au) !== clsName) continue;
            clsUnits.push(au);
            if (au.referencedIds.has(`${clsName}__*`)) hasWildcardThis = true;
            if (!bMap.has(mName)) clsAddedPrivUnits.add(mName);
          }
          if (delta.afterNonFnCol.decls.get(clsName)?.referencedIds.has(`${clsName}__*`)) hasWildcardThis = true;
          if (delta.afterNonFnCol.constructors.get(clsName)?.referencedIds.has(`${clsName}__*`)) hasWildcardThis = true;
          if (hasWildcardThis) continue;

          // Verify every added private unit is reachable from a proven pre-existing member of `clsName`.
          const coveredPrivs = new Set<string>();
          const privQueue: string[] = [];
          for (const u of clsUnits) {
            if (bMap.has(u.name) && tDirectProven.has(u.name)) {
              for (const r of u.referencedIds) {
                if (clsAddedPrivUnits.has(r) && !coveredPrivs.has(r)) {
                  coveredPrivs.add(r);
                  privQueue.push(r);
                }
              }
            }
          }
          while (privQueue.length > 0) {
            const cur = privQueue.pop()!;
            const u = aMap.get(cur);
            if (!u) continue;
            for (const r of u.referencedIds) {
              if (clsAddedPrivUnits.has(r) && !coveredPrivs.has(r)) {
                coveredPrivs.add(r);
                privQueue.push(r);
              }
            }
          }
          if (coveredPrivs.size !== clsAddedPrivUnits.size) continue;

          const clsClean = isTargetSymbolClean("nonfn", clsName, clsAddedPrivUnits);
          if (!clsClean.clean) continue;
          const basis = [...clsClean.provenBasis];
          let allMembersSafe = true;
          for (const au of clsUnits) {
            if (clsAddedPrivUnits.has(au.name)) continue;
            if (tDirectProven.has(au.name)) {
              const dp = tDirectProven.get(au.name)!;
              basis.push({ label: `${afterPath}::${au.name}`, proofMethod: dp.proofMethod ?? "lean", axioms: dp.axioms ?? [] });
              continue;
            }
            if ((tDirectlyMod.has(au.name) && !tTypeErasureProven.has(au.name)) || tSemChange.has(au.name)) {
              allMembersSafe = false;
              break;
            }
            const mClean = isTargetSymbolClean("callable", au.name, clsAddedPrivUnits);
            if (!mClean.clean) {
              allMembersSafe = false;
              break;
            }
            basis.push(...mClean.provenBasis);
            if (tTypeErasureProven.has(au.name)) {
              basis.push({ label: `${afterPath}::${au.name}`, proofMethod: "type-erasure", axioms: [] });
            }
          }
          if (allMembersSafe) {
            safeExportedUnits.set(expName, {
              unitName: clsName,
              provenBasis: dedupeProvenBasis(basis),
              addedPrivateMethods: addedPrivs,
            });
          }
        }
      }

      // 3. Exported `const` object literals (`export const Ops = { fn() {}, K: 1 }`).
      const beforeObjLits = collectExportedObjectLiteralMap(beforeText, beforePath);
      const afterObjLits = collectExportedObjectLiteralMap(afterText, afterPath);
      for (const [expName, objName] of afterObjLits) {
        if (beforeObjLits.get(expName) !== objName) continue;
        const bVar = delta.beforeSafety.varMetaByName.get(objName);
        const aVar = delta.afterSafety.varMetaByName.get(objName);
        const pureConst = bVar?.kind === "const" && aVar?.kind === "const" && bVar.pureInit && aVar.pureInit;
        if (!pureConst && !isCompletelyUntouched) continue;
        if (tTainted.has(objName) || tTainted.has(`${objName}__*`) || tTaintedClasses.has(objName)) continue;
        const objClean = isTargetSymbolClean("nonfn", objName);
        if (!objClean.clean) continue;
        const basis = [...objClean.provenBasis];
        let allMethodsSafe = true;
        for (const [mName, au] of aMap) {
          if (classPrefixOf(au) !== objName) continue;
          const bu = bMap.get(mName);
          const sameForm =
            delta.beforeSafety.constFnFormByName.get(mName) === delta.afterSafety.constFnFormByName.get(mName);
          if (!bu || bu.kind !== au.kind || !sameForm) {
            allMethodsSafe = false;
            break;
          }
          if (tDirectProven.has(mName)) {
            const dp = tDirectProven.get(mName)!;
            basis.push({ label: `${afterPath}::${mName}`, proofMethod: dp.proofMethod ?? "lean", axioms: dp.axioms ?? [] });
            continue;
          }
          if ((tDirectlyMod.has(mName) && !tTypeErasureProven.has(mName)) || tSemChange.has(mName)) {
            allMethodsSafe = false;
            break;
          }
          const mClean = isTargetSymbolClean("callable", mName);
          if (!mClean.clean) {
            allMethodsSafe = false;
            break;
          }
          basis.push(...mClean.provenBasis);
          if (tTypeErasureProven.has(mName)) {
            basis.push({ label: `${afterPath}::${mName}`, proofMethod: "type-erasure", axioms: [] });
          }
        }
        if (allMethodsSafe) {
          safeExportedUnits.set(expName, { unitName: objName, provenBasis: dedupeProvenBasis(basis) });
        }
      }

      // 4. Unchanged/clean exported plain `const`s (pure init) & `enum`s (all pure).
      const objLitLocalNames = new Set(afterObjLits.values());
      for (const [expName, constName] of afterSurface.constExports) {
        if (safeExportedUnits.has(expName)) continue;
        if (aMap.has(constName) || objLitLocalNames.has(constName)) continue;
        if (beforeSurface.constExports.get(expName) !== constName) continue;
        const bVar = delta.beforeSafety.varMetaByName.get(constName);
        const aVar = delta.afterSafety.varMetaByName.get(constName);
        const pureConst = bVar?.kind === "const" && aVar?.kind === "const" && bVar.pureInit && aVar.pureInit;
        if (!pureConst && !isCompletelyUntouched) continue;
        if (tTainted.has(constName)) continue;
        const res = isTargetSymbolClean("nonfn", constName);
        if (res.clean) {
          safeExportedUnits.set(expName, { unitName: constName, provenBasis: res.provenBasis });
        }
      }
      for (const [expName, enumName] of afterSurface.enumExports) {
        if (safeExportedUnits.has(expName)) continue;
        if (beforeSurface.enumExports.get(expName) !== enumName) continue;
        const bEnum = delta.beforeSafety.enumMetaByName.get(enumName);
        const aEnum = delta.afterSafety.enumMetaByName.get(enumName);
        if (!(bEnum?.allPure && aEnum?.allPure) && !isCompletelyUntouched) continue;
        if (tTainted.has(enumName)) continue;
        const res = isTargetSymbolClean("nonfn", enumName);
        if (res.clean) {
          safeExportedUnits.set(expName, { unitName: enumName, provenBasis: res.provenBasis });
        }
      }

      // In a completely untouched module (not changed and reaches no changed files), any remaining
      // local runtime exports (e.g. unchanged impure consts/lets) are also identical before/after.
      if (isCompletelyUntouched) {
        for (const expName of afterSurface.localRuntimeExports) {
          if (!safeExportedUnits.has(expName) && beforeSurface.localRuntimeExports.has(expName)) {
            safeExportedUnits.set(expName, { unitName: expName, provenBasis: [] });
          }
        }
      }

      // 5. Pure type-only exports (`export type` / `export interface` with no runtime value before or after).
      for (const expName of afterSurface.typeOnlyExports) {
        if (
          !safeExportedUnits.has(expName) &&
          !beforeSurface.localRuntimeExports.has(expName) &&
          !afterSurface.localRuntimeExports.has(expName)
        ) {
          safeExportedUnits.set(expName, { unitName: expName, provenBasis: [], isTypeOnly: true });
        }
      }

      // 6. Re-exports (`export { x } from`, `export * from`, `export * as ns from`),
      //    cycle-guarded via `visitingTargets`.
      const beforeRuntimeExports = new Set<string>(beforeSurface.localRuntimeExports);
      const afterRuntimeExports = new Set<string>(afterSurface.localRuntimeExports);
      let hasOpaqueStarExport = false;

      const resolvedReExportTarget = (spec: string): CongruenceImportTarget | null => {
        const tgtA = resolveCongruenceImportTarget(tDir, spec, afterReader, normCwd, changedRealPaths);
        const tgtB = resolveCongruenceImportTarget(tDir, spec, beforeReader, normCwd, changedRealPaths);
        if (!sameCongruenceImportTarget(tgtA, tgtB) || tgtA.kind === "unresolved") return null;
        if (tgtA.kind === "local" && tgtA.abs === targetAbs) return null;
        return tgtA;
      };

      const reExportDeps = new Map<string, { tgt: CongruenceImportTarget; depInfo?: TargetExportSafety }>();
      const allReExportSpecs = new Set<string>([
        ...afterSurface.reExports.named.map((r) => r.spec),
        ...afterSurface.reExports.stars.map((r) => r.spec),
        ...afterSurface.reExports.namespaces.map((r) => r.spec),
      ]);
      for (const spec of allReExportSpecs) {
        const tgt = resolvedReExportTarget(spec);
        if (!tgt) {
          targetExportSafetyCache.set(targetAbs, empty);
          return empty;
        }
        if (tgt.kind === "local") {
          const depInfo = getTargetExportSafety(tgt.abs);
          if (!depInfo.safe) {
            targetExportSafetyCache.set(targetAbs, empty);
            return empty;
          }
          reExportDeps.set(spec, { tgt, depInfo });
        } else {
          reExportDeps.set(spec, { tgt });
        }
      }

      const explicitExportNames = new Set<string>([
        ...beforeSurface.localRuntimeExports,
        ...afterSurface.localRuntimeExports,
        ...afterSurface.reExports.named.map((r) => r.exportedName),
        ...afterSurface.reExports.namespaces.map((r) => r.exportedName),
      ]);

      for (const re of afterSurface.reExports.named) {
        const entry = reExportDeps.get(re.spec)!;
        if (entry.tgt.kind === "safe-external") {
          beforeRuntimeExports.add(re.exportedName);
          afterRuntimeExports.add(re.exportedName);
          safeExportedUnits.set(re.exportedName, { unitName: re.origName, provenBasis: [] });
        } else if (entry.depInfo) {
          const meta = entry.depInfo.safeExportedUnits.get(re.origName);
          const isBeforeRuntime = entry.depInfo.beforeRuntimeExports
            ? entry.depInfo.beforeRuntimeExports.has(re.origName)
            : !meta?.isTypeOnly;
          const isAfterRuntime = entry.depInfo.afterRuntimeExports
            ? entry.depInfo.afterRuntimeExports.has(re.origName)
            : !meta?.isTypeOnly;
          if (isBeforeRuntime) beforeRuntimeExports.add(re.exportedName);
          if (isAfterRuntime) afterRuntimeExports.add(re.exportedName);
          if (meta) safeExportedUnits.set(re.exportedName, meta);
        }
      }

      for (const re of afterSurface.reExports.namespaces) {
        beforeRuntimeExports.add(re.exportedName);
        afterRuntimeExports.add(re.exportedName);
        const entry = reExportDeps.get(re.spec)!;
        if (entry.tgt.kind === "safe-external") {
          safeExportedUnits.set(re.exportedName, { unitName: re.exportedName, provenBasis: [] });
        } else if (entry.depInfo && entry.depInfo.allExportsSafe) {
          const basis: ProvenBasisItem[] = [];
          for (const meta of entry.depInfo.safeExportedUnits.values()) {
            if (!meta.isTypeOnly) basis.push(...meta.provenBasis);
          }
          safeExportedUnits.set(re.exportedName, {
            unitName: re.exportedName,
            provenBasis: dedupeProvenBasis(basis),
          });
        }
      }

      if (afterSurface.reExports.stars.length > 0) {
        const starInfos: TargetExportSafety[] = [];
        for (const stRe of afterSurface.reExports.stars) {
          const entry = reExportDeps.get(stRe.spec)!;
          if (entry.tgt.kind !== "local" || !entry.depInfo || !entry.depInfo.beforeRuntimeExports || !entry.depInfo.afterRuntimeExports) {
            hasOpaqueStarExport = true;
            break;
          }
          starInfos.push(entry.depInfo);
        }
        if (!hasOpaqueStarExport) {
          const starNameCounts = new Map<string, number>();
          for (const depInfo of starInfos) {
            const unionNames = new Set<string>([...depInfo.beforeRuntimeExports!, ...depInfo.afterRuntimeExports!]);
            for (const n of unionNames) {
              if (n === "default") continue;
              starNameCounts.set(n, (starNameCounts.get(n) ?? 0) + 1);
            }
          }
          for (const depInfo of starInfos) {
            for (const n of depInfo.beforeRuntimeExports!) {
              if (n !== "default") beforeRuntimeExports.add(n);
            }
            for (const n of depInfo.afterRuntimeExports!) {
              if (n !== "default") afterRuntimeExports.add(n);
            }
            for (const [expName, meta] of depInfo.safeExportedUnits) {
              if (expName === "default" || explicitExportNames.has(expName)) continue;
              if ((starNameCounts.get(expName) ?? 0) > 1) continue;
              if (!meta.isTypeOnly) {
                if (!depInfo.beforeRuntimeExports!.has(expName) || !depInfo.afterRuntimeExports!.has(expName)) continue;
              }
              if (!safeExportedUnits.has(expName)) {
                safeExportedUnits.set(expName, meta);
              }
            }
          }
        }
      }

      const runtimeExportsKnown =
        !hasOpaqueStarExport && !beforeSurface.hasUnsupportedExport && !afterSurface.hasUnsupportedExport;
      let allExportsSafe = runtimeExportsKnown && setsEqual(beforeRuntimeExports, afterRuntimeExports);
      if (allExportsSafe) {
        for (const expName of afterRuntimeExports) {
          const meta = safeExportedUnits.get(expName);
          if (!meta || meta.isTypeOnly || meta.addedPrivateMethods) {
            allExportsSafe = false;
            break;
          }
        }
      }

      const val: TargetExportSafety = {
        safe: true,
        safeExportedUnits,
        allExportsSafe,
        ...(runtimeExportsKnown ? { beforeRuntimeExports, afterRuntimeExports } : {}),
      };
      targetExportSafetyCache.set(targetAbs, val);
      return val;
    } finally {
      visitingTargets.delete(targetAbs);
    }
  };

  for (let pass = 0; pass < 4; pass++) {
    let progressed = false;
    targetExportSafetyCache.clear();
    for (const f of files) {
    if (f.beforeText === null || f.afterText === null || f.beforeText === f.afterText) continue;
    const fileEntries = entriesByFile.get(f.afterPath);
    if (!fileEntries || fileEntries.length === 0) continue;

    const absF = resolve(normCwd, f.afterPath);
    const dirF = dirname(absF);
    const hasOtherChangedFiles = [...changedAbsSet].some((p) => p !== absF);
    const beforeUnits = extractCallables(f.beforeText, f.beforePath);
    const afterUnits = extractCallables(f.afterText, f.afterPath);
    const beforeMap = new Map(beforeUnits.map((u) => [u.name, u]));
    const afterMap = new Map(afterUnits.map((u) => [u.name, u]));
    const afterUnitNodes = collectCallableAstNodes(f.afterText, f.afterPath);

    const delta = hasSafeTopLevelDelta(f.beforeText, f.beforePath, f.afterText, f.afterPath);
    if (!delta.safe) continue;
    const { beforeImp, afterImp, beforeSafety, afterSafety, afterNonFnCol, taintedSymbols, changedTypeOnlyNames } = delta;
    const afterNonFns = afterNonFnCol.decls;
    const classFieldsByOwner = new Map<string, string[]>();
    for (const [key, info] of afterNonFns) {
      if (!info.classFieldOwner) continue;
      const arr = classFieldsByOwner.get(info.classFieldOwner);
      if (arr) arr.push(key);
      else classFieldsByOwner.set(info.classFieldOwner, [key]);
    }

    const crossFileProvenImports = new Map<string, ProvenBasisItem[]>();
    const partialSafeNamespaces = new Map<string, TargetExportSafety>();
    const restrictedClassImports = new Map<string, ReadonlySet<string>>();
    const crossFileChangedTypeImports = new Set<string>();

    // Taint any changed runtime import binding, any resolution target switch,
    // any non-type import pointing directly or transitively (e.g. via barrel) to another changed file
    // unless that exact exported symbol is safe in `getTargetExportSafety`,
    // and fail closed on unresolved non-builtin / non-external imports in multi-file diffs.
    for (const localName of new Set([...beforeImp.bindings.keys(), ...afterImp.bindings.keys()])) {
      const b = beforeImp.bindings.get(localName);
      const a = afterImp.bindings.get(localName);
      if ((!b || b.isTypeOnly) && (!a || a.isTypeOnly)) {
        if (!b || !a || b.key !== a.key) changedTypeOnlyNames.add(localName);
        continue;
      }
      if (!b || !a || b.key !== a.key) {
        taintedSymbols.add(localName);
        continue;
      }
      if (!a.isTypeOnly) {
        const tgtAfter = resolveCongruenceImportTarget(dirF, a.spec, afterReader, normCwd, changedRealPaths);
        const tgtBefore = resolveCongruenceImportTarget(dirF, a.spec, beforeReader, normCwd, changedRealPaths);
        if (!sameCongruenceImportTarget(tgtBefore, tgtAfter)) {
          taintedSymbols.add(localName);
          continue;
        }
        if (tgtAfter.kind === "local") {
          if (tgtAfter.abs !== absF && (changedAbsSet.has(tgtAfter.abs) || (hasOtherChangedFiles && moduleReachesChanged(tgtAfter.abs)))) {
            const targetInfo = getTargetExportSafety(tgtAfter.abs);
            if (!targetInfo.safe) {
              taintedSymbols.add(localName);
            } else if (a.isNamespace) {
              if (targetInfo.allExportsSafe) {
                const basis: ProvenBasisItem[] = [];
                for (const meta of targetInfo.safeExportedUnits.values()) {
                  if (!meta.isTypeOnly) basis.push(...meta.provenBasis);
                }
                if (basis.length > 0) crossFileProvenImports.set(localName, dedupeProvenBasis(basis));
              } else {
                partialSafeNamespaces.set(localName, targetInfo);
              }
            } else {
              const meta = targetInfo.safeExportedUnits.get(a.exportedName);
              if (!meta) {
                taintedSymbols.add(localName);
              } else {
                if (meta.isTypeOnly) crossFileChangedTypeImports.add(localName);
                if (meta.provenBasis.length > 0) crossFileProvenImports.set(localName, meta.provenBasis);
                if (meta.addedPrivateMethods) restrictedClassImports.set(localName, meta.addedPrivateMethods);
              }
            }
          }
        } else if (tgtAfter.kind === "unresolved" && hasOtherChangedFiles) {
          taintedSymbols.add(localName);
        }
      }
    }

    // Track classes that have any unproven, semantic-change, added, or removed member so
    // instantiation (`new Cls()`), static member access (`Cls.m()`), and subclasses (`Sub extends Cls`)
    // are blocked while isolated sibling methods of `Cls` that only call proven `this.good()` still pass.
    const taintedClassRefs = new Set<string>();

    // Taint all removed and added callables (and their class wildcard / class ref if class members).
    for (const [name, bu] of beforeMap) {
      if (!afterMap.has(name)) {
        taintedSymbols.add(name);
        const cls = classPrefixOf(bu);
        if (cls) {
          taintedSymbols.add(`${cls}__*`);
          taintedClassRefs.add(cls);
        }
      }
    }
    for (const [name, au] of afterMap) {
      if (!beforeMap.has(name)) {
        taintedSymbols.add(name);
        const cls = classPrefixOf(au);
        if (cls) {
          taintedSymbols.add(`${cls}__*`);
          taintedClassRefs.add(cls);
        }
      }
    }

    const directlyModified = new Set<string>();
    for (const [name, bu] of beforeMap) {
      const au = afterMap.get(name);
      if (!au) continue;
      if (!arraysEqual(bu.normalizedTokens, au.normalizedTokens) || bu.kind !== au.kind || bu.exported !== au.exported) {
        directlyModified.add(name);
      }
    }

    const directProven = new Map<string, AuditedEntryOutcome>();
    const typeErasureProven = new Map<string, AuditedEntryOutcome>();
    const semanticChangeNames = new Set<string>();
    for (const e of fileEntries) {
      if (e.verdict === "semantic-change") {
        semanticChangeNames.add(e.name);
        continue;
      }
      if (
        e.changeKind === "modified" &&
        e.verdict === "proven" &&
        (e.customAxioms ?? 0) === 0 &&
        e.fuzzStatus !== "discrepancy" &&
        e.importedFromFile &&
        (e.proofMethod === "lean" || e.proofMethod === "type-erasure")
      ) {
        const bu = beforeMap.get(e.name);
        if (
          bu &&
          !afterMap.has(e.name) &&
          !bu.exported &&
          (bu.kind === "function" || bu.kind === "const-function") &&
          !delta.beforeNonFnCol.decls.has(e.name) &&
          !afterNonFns.has(e.name)
        ) {
          const imp = afterImp.bindings.get(e.name);
          const expectedTargetAbs = resolve(normCwd, e.importedFromFile);
          const tgt =
            imp && !imp.isTypeOnly && !imp.isNamespace
              ? resolveCongruenceImportTarget(dirF, imp.spec, afterReader, normCwd, changedRealPaths)
              : undefined;
          const resolvedTargetAbs = tgt?.kind === "local" ? tgt.abs : undefined;
          if (imp && resolvedTargetAbs && resolvedTargetAbs === expectedTargetAbs && resolvedTargetAbs !== absF) {
            const targetText = afterReader(resolvedTargetAbs);
            const targetFile = changedFileByAbs.get(resolvedTargetAbs);
            const targetBeforeText = targetFile ? targetFile.beforeText : beforeReader(resolvedTargetAbs);
            if (targetText !== null) {
              const tUnits = extractCallables(targetText, e.importedFromFile);
              const tExports = collectExportedCallableMap(targetText, e.importedFromFile, tUnits);
              const tUnitName = tExports.get(imp.exportedName);
              const au = tUnitName ? tUnits.find((u) => u.name === tUnitName) : undefined;
              const tSafety = collectFileTopLevelSafetySnapshot(targetText, e.importedFromFile);
              const sameConstForm =
                beforeSafety.constFnFormByName.get(e.name) === tSafety.constFnFormByName.get(e.name);
              if (
                au &&
                au.name === bu.name &&
                au.kind === bu.kind &&
                sameConstForm &&
                isImportReplacementTargetSafe(
                  absF,
                  f.beforeText,
                  f.afterText,
                  resolvedTargetAbs,
                  targetText,
                  targetBeforeText,
                  beforeReader,
                  afterReader,
                )
              ) {
                taintedSymbols.delete(e.name);
                directProven.set(e.name, e);
              }
            }
          }
        }
        continue;
      }
      if (
        e.changeKind === "modified" &&
        e.verdict === "proven" &&
        (e.customAxioms ?? 0) === 0 &&
        e.fuzzStatus !== "discrepancy"
      ) {
        const bu = beforeMap.get(e.name);
        const au = afterMap.get(e.name);
        const sameConstForm =
          beforeSafety.constFnFormByName.get(e.name) === afterSafety.constFnFormByName.get(e.name);
        // Adding `export` to a previously unexported helper never changes same-file caller
        // semantics (whereas removing `export` is disallowed).
        const exportCompatible = bu && au && (bu.exported === au.exported || (!bu.exported && au.exported));
        if (bu && au && bu.kind === au.kind && exportCompatible && sameConstForm) {
          if (e.proofMethod === "type-erasure" && !e.congruent) {
            typeErasureProven.set(e.name, e);
          } else if (directlyModified.has(e.name) || e.proofMethod === "lean" || e.congruent) {
            directProven.set(e.name, e);
          }
        }
      }
    }
    if (
      directProven.size === 0 &&
      typeErasureProven.size === 0 &&
      crossFileProvenImports.size === 0 &&
      partialSafeNamespaces.size === 0 &&
      changedTypeOnlyNames.size === 0 &&
      crossFileChangedTypeImports.size === 0
    ) {
      continue;
    }

    const beforeBaseBySub = collectSameFileClassInheritance(f.beforeText, f.beforePath);
    const afterBaseBySub = collectSameFileClassInheritance(f.afterText, f.afterPath);
    const allBaseBySub = new Map<string, string>([...beforeBaseBySub, ...afterBaseBySub]);
    const taintBaseOverridesFor = (unitName: string): void => {
      const u = afterMap.get(unitName) ?? beforeMap.get(unitName);
      const subCls = u ? classPrefixOf(u) : undefined;
      const m = memberSuffixOf(unitName);
      if (!subCls || !m) return;
      for (const anc of collectAncestorBases(subCls, allBaseBySub)) {
        taintedSymbols.add(`${anc}__${m}`);
        if (u?.kind === "static-method") taintedSymbols.add(`${anc}__static__${m}`);
      }
    };

    // Any class with an unproven directly-modified member or semantic-change member taints `Cls__*`
    // AND `taintedClassRefs` (blocking `new Cls()`, `Cls.m()`, and `Sub extends Cls`), AND any
    // unproven/changed/added/removed subclass override taints `Base__m` so base methods calling
    // `this.m()` can never falsely prove via congruence when subclass dispatch could diverge.
    for (const name of beforeMap.keys()) if (!afterMap.has(name)) taintBaseOverridesFor(name);
    for (const name of afterMap.keys()) if (!beforeMap.has(name)) taintBaseOverridesFor(name);
    for (const name of directlyModified) {
      if (!directProven.has(name) && !typeErasureProven.has(name)) {
        const u = afterMap.get(name) ?? beforeMap.get(name);
        const cls = u ? classPrefixOf(u) : undefined;
        if (cls) {
          taintedSymbols.add(`${cls}__*`);
          taintedClassRefs.add(cls);
        }
        taintBaseOverridesFor(name);
      }
    }
    for (const name of semanticChangeNames) {
      const u = afterMap.get(name) ?? beforeMap.get(name);
      const cls = u ? classPrefixOf(u) : undefined;
      if (cls) {
        taintedSymbols.add(`${cls}__*`);
        taintedClassRefs.add(cls);
      }
      taintBaseOverridesFor(name);
    }
    // Also taint base members when a subclass modifies/adds/removes a non-callable override
    // (fields, setters, auto-accessors, computed members, or constructor field writes).
    const beforeNonFns = delta.beforeNonFnCol.decls;
    for (const key of new Set([...beforeNonFns.keys(), ...afterNonFns.keys()])) {
      const bInfo = beforeNonFns.get(key);
      const aInfo = afterNonFns.get(key);
      if (bInfo && aInfo && arraysEqual(bInfo.tokens, aInfo.tokens)) continue;
      const owner = bInfo?.classFieldOwner ?? aInfo?.classFieldOwner;
      if (owner) {
        const m = memberSuffixOf(key);
        if (m) {
          for (const anc of collectAncestorBases(owner, allBaseBySub)) {
            taintedSymbols.add(`${anc}__${m}`);
            if (bInfo?.isStatic || aInfo?.isStatic) taintedSymbols.add(`${anc}__static__${m}`);
          }
        }
      } else if (allBaseBySub.has(key)) {
        const ancs = collectAncestorBases(key, allBaseBySub);
        for (const sn of new Set([...(bInfo?.setterAccessorNames ?? []), ...(aInfo?.setterAccessorNames ?? [])])) {
          for (const anc of ancs) taintedSymbols.add(`${anc}__${sn}`);
        }
        if (bInfo?.hasComputedHeaderMember || aInfo?.hasComputedHeaderMember) {
          for (const anc of ancs) taintedSymbols.add(`${anc}__*`);
        }
      }
    }
    for (const subCls of allBaseBySub.keys()) {
      const bCtor = delta.beforeNonFnCol.constructors.get(subCls);
      const aCtor = afterNonFnCol.constructors.get(subCls);
      if ((!bCtor && !aCtor) || (bCtor && aCtor && arraysEqual(bCtor.tokens, aCtor.tokens))) continue;
      const ancs = collectAncestorBases(subCls, allBaseBySub);
      const prefix = `${subCls}__`;
      for (const r of new Set([...(bCtor?.referencedIds ?? []), ...(aCtor?.referencedIds ?? [])])) {
        if (r.startsWith(prefix)) {
          const suffix = r.slice(prefix.length);
          for (const anc of ancs) taintedSymbols.add(`${anc}__${suffix}`);
        }
      }
    }

    // Check that no unchanged impure top-level runtime code (e.g. `const _boot = badHelper()`,
    // `static x = badHelper()`, computed class member names, static blocks, decorators)
    // transitively reaches a tainted, semantic-change, or unproven modified symbol.
    const impureTainted = new Set<string>([
      ...taintedSymbols,
      ...partialSafeNamespaces.keys(),
      ...restrictedClassImports.keys(),
    ]);
    if (
      !areImpureTopRefsClean(
        afterSafety.impureTopRefs,
        impureTainted,
        taintedClassRefs,
        semanticChangeNames,
        directlyModified,
        directProven,
        afterMap,
        afterNonFnCol,
        typeErasureProven,
      )
    ) {
      continue;
    }

    const classCallablesByOwner = new Map<string, string[]>();
    for (const [name, u] of afterMap) {
      const cls = classPrefixOf(u);
      if (!cls) continue;
      const arr = classCallablesByOwner.get(cls);
      if (arr) arr.push(name);
      else classCallablesByOwner.set(cls, [name]);
    }

    for (const e of fileEntries) {
      if (
        e.changeKind !== "modified" ||
        e.verdict !== "unverified" ||
        e.fuzzStatus === "discrepancy" ||
        directlyModified.has(e.name)
      ) {
        continue;
      }
      if (!beforeMap.has(e.name) || !afterMap.has(e.name)) continue;

      const visitedCallables = new Set<string>();
      const visitedNonFns = new Set<string>();
      const visitedClassMembers = new Set<string>();
      const stack: Array<{ kind: "callable" | "nonfn"; name: string; ownClassOnly?: boolean }> = [
        { kind: "callable", name: e.name },
      ];
      const provenCallees = new Map<string, { proofMethod: "lean" | "type-erasure"; axioms: string[] }>();
      let touchedChangedTypeOnly = false;
      let ok = true;

      const recordProvenCallee = (label: string, proofMethod: "lean" | "type-erasure", axioms: readonly string[]): void => {
        const prev = provenCallees.get(label);
        if (!prev) {
          provenCallees.set(label, { proofMethod, axioms: [...axioms] });
        } else {
          if (proofMethod === "lean") prev.proofMethod = "lean";
          prev.axioms = [...new Set([...prev.axioms, ...axioms])].sort();
        }
      };

      const checkSpecialImportRefs = (node: ts.Node | undefined, refs: ReadonlySet<string>): boolean => {
        for (const r of refs) {
          const nsDep = partialSafeNamespaces.get(r);
          if (nsDep) {
            if (!node) return false;
            const usage = inspectNamespaceUsage(node, r);
            if (usage.escapesWhole) return false;
            for (const prop of usage.accessedProps) {
              const meta = nsDep.safeExportedUnits.get(prop);
              if (!meta || meta.usesTopLevelThis) return false;
              if (meta.addedPrivateMethods && hasUnsafeClassUsageForAddedPrivateMethods(node, prop, meta.addedPrivateMethods)) {
                return false;
              }
              if (meta.isTypeOnly) touchedChangedTypeOnly = true;
              for (const b of meta.provenBasis) recordProvenCallee(b.label, b.proofMethod, b.axioms);
            }
          }
          const privSet = restrictedClassImports.get(r);
          if (privSet) {
            if (!node || hasUnsafeClassUsageForAddedPrivateMethods(node, r, privSet)) return false;
          }
        }
        return true;
      };

      const resolveAncestorMember = (ownerCls: string, m: string, wantStatic: boolean): string | undefined => {
        for (const anc of collectAncestorBases(ownerCls, allBaseBySub)) {
          const staticCand = `${anc}__static__${m}`;
          const cand = `${anc}__${m}`;
          if (wantStatic) {
            if (afterMap.has(staticCand) || afterNonFns.has(staticCand)) return staticCand;
            const u = afterMap.get(cand);
            if (u && u.kind === "static-method") return cand;
            const nf = afterNonFns.get(cand);
            if (nf && nf.isStatic) return cand;
          } else {
            const u = afterMap.get(cand);
            if (u && u.kind !== "static-method") return cand;
            const nf = afterNonFns.get(cand);
            if (nf && !nf.isStatic) return cand;
          }
        }
        return undefined;
      };
      const visitRef = (r: string, ownerName: string, ownerCls?: string, ownerIsStatic = false): boolean => {
        if (r === ownerName) return true;
        // Resolve `super.m` (`Sub__super__m` / `Sub__superstatic__m`) strictly to nearest ancestor
        // declaring a matching static/instance member; fail closed if unresolved (e.g. imported base class).
        if (ownerCls && r.startsWith(`${ownerCls}__superstatic__`)) {
          const m = r.slice(`${ownerCls}__superstatic__`.length);
          const resolved = resolveAncestorMember(ownerCls, m, true);
          if (!resolved) return false;
          return visitRef(resolved, ownerName, ownerCls, true);
        }
        if (ownerCls && r.startsWith(`${ownerCls}__super__`)) {
          const m = r.slice(`${ownerCls}__super__`.length);
          const resolved = resolveAncestorMember(ownerCls, m, false);
          if (!resolved) return false;
          return visitRef(resolved, ownerName, ownerCls, false);
        }
        // Resolve inherited `this.m()` (`Sub__m` / `Sub__static__m` not declared on `Sub`) strictly
        // respecting static vs instance dispatch context.
        if (ownerCls && r.startsWith(`${ownerCls}__`) && !r.endsWith("__*") && !afterMap.has(r) && !afterNonFns.has(r)) {
          const isStaticRef = r.startsWith(`${ownerCls}__static__`);
          const m = isStaticRef ? r.slice(`${ownerCls}__static__`.length) : r.slice(`${ownerCls}__`.length);
          const wantStatic = isStaticRef || ownerIsStatic;
          const resolved = resolveAncestorMember(ownerCls, m, wantStatic);
          if (resolved) {
            if (!visitRef(resolved, ownerName, ownerCls, wantStatic)) return false;
          }
        }
        if (taintedSymbols.has(r) || taintedClassRefs.has(r)) return false;
        if (changedTypeOnlyNames.has(r) || crossFileChangedTypeImports.has(r)) {
          touchedChangedTypeOnly = true;
        }
        const cfBasis = crossFileProvenImports.get(r);
        if (cfBasis) {
          for (const b of cfBasis) recordProvenCallee(b.label, b.proofMethod, b.axioms);
        }
        if (directProven.has(r)) {
          const ce = directProven.get(r)!;
          recordProvenCallee(r, ce.proofMethod ?? "lean", ce.axioms ?? []);
          return true;
        }
        if (afterMap.has(r)) {
          if (directlyModified.has(r) && !typeErasureProven.has(r)) {
            return false;
          } else {
            if (semanticChangeNames.has(r)) return false;
            if (typeErasureProven.has(r)) {
              recordProvenCallee(r, "type-erasure", []);
            }
            if (!visitedCallables.has(r)) stack.push({ kind: "callable", name: r });
          }
        } else if (afterNonFns.has(r)) {
          if (!visitedNonFns.has(r) || (classCallablesByOwner.has(r) && !visitedClassMembers.has(r))) {
            stack.push({ kind: "nonfn", name: r });
          }
        }
        return true;
      };

      while (stack.length > 0 && ok) {
        const item = stack.pop()!;
        if (item.kind === "callable") {
          if (visitedCallables.has(item.name)) continue;
          visitedCallables.add(item.name);
          if (semanticChangeNames.has(item.name) || taintedSymbols.has(item.name)) {
            ok = false;
            break;
          }
          const u = afterMap.get(item.name);
          if (!u) {
            ok = false;
            break;
          }
          const cls = classPrefixOf(u);
          if (cls && taintedSymbols.has(cls)) {
            ok = false;
            break;
          }
          if (!checkSpecialImportRefs(afterUnitNodes.get(item.name), u.referencedIds)) {
            ok = false;
            break;
          }
          // Traverse the owning class's heritage clauses (superclasses) so `Sub extends Base`
          // inherits taint whenever `Base` has any unproven/changed member, without dragging
          // in unrelated sibling methods of `cls`.
          if (cls && afterNonFns.has(cls) && !visitedNonFns.has(cls)) {
            stack.push({ kind: "nonfn", name: cls, ownClassOnly: true });
          }
          const isStaticU = u.kind === "static-method";
          for (const r of u.referencedIds) {
            if (!visitRef(r, item.name, cls, isStaticU)) {
              ok = false;
              break;
            }
          }
        } else {
          if (!visitedNonFns.has(item.name)) {
            visitedNonFns.add(item.name);
            const nf = afterNonFns.get(item.name);
            if (nf) {
              if (!checkSpecialImportRefs(nf.node, nf.referencedIds)) {
                ok = false;
                break;
              }
              for (const r of nf.referencedIds) {
                if (!visitRef(r, item.name)) {
                  ok = false;
                  break;
                }
              }
            }
            if (!ok) break;
            const ctor = afterNonFnCol.constructors.get(item.name);
            if (ctor) {
              if (!checkSpecialImportRefs(ctor.node, ctor.referencedIds)) {
                ok = false;
                break;
              }
              for (const r of ctor.referencedIds) {
                if (!visitRef(r, item.name)) {
                  ok = false;
                  break;
                }
              }
            }
            if (!ok) break;
            for (const fieldKey of classFieldsByOwner.get(item.name) ?? []) {
              if (!visitedNonFns.has(fieldKey)) stack.push({ kind: "nonfn", name: fieldKey });
            }
          }
          if (!item.ownClassOnly && !visitedClassMembers.has(item.name)) {
            visitedClassMembers.add(item.name);
            for (const mName of classCallablesByOwner.get(item.name) ?? []) {
              if (!visitRef(mName, item.name)) {
                ok = false;
                break;
              }
            }
          }
        }
      }

      if (ok && (provenCallees.size > 0 || touchedChangedTypeOnly)) {
        const calleeList = [...provenCallees.keys()].sort();
        const allTypeErasure =
          calleeList.length === 0 || calleeList.every((n) => provenCallees.get(n)!.proofMethod === "type-erasure");
        const axiomSet = new Set<string>();
        for (const n of calleeList) {
          for (const ax of provenCallees.get(n)!.axioms) axiomSet.add(ax);
        }
        const entryKey = `${f.afterPath}::${e.name}`;
        if (!result.has(entryKey)) {
          const proofMethod = allTypeErasure ? "type-erasure" : "lean";
          const axioms = [...axiomSet].sort();
          result.set(entryKey, {
            provenCallees: calleeList,
            proofMethod,
            axioms,
          });
          e.verdict = "proven";
          e.proofMethod = proofMethod;
          e.customAxioms = 0;
          e.axioms = axioms;
          e.congruent = true;
          provenCrossFileUnits.add(`${absF}::${e.name}`);
          progressed = true;
        }
      }
    }
    }
    if (!progressed) break;
  }

  return result;
}
