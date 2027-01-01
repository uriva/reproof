// On-demand cross-file TypeScript type/interface/class-member loader for reproof.
// Resolves relative imports AND tsconfig `baseUrl` / `paths` aliases (including
// `.js` -> `.ts` ESM specifiers, extensionless paths, `/index.ts`, `.d.ts` for
// type-only loading, and barrel re-exports) using an optional virtual file reader
// so git-ref diffs never leak working-tree edits.
import { createHash } from "node:crypto";
import { existsSync, lstatSync, readFileSync, realpathSync, statSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import ts from "typescript";

/** Virtual file reader returning file contents at `absPath`, or `null` if absent. */
export type VirtualFileReader = (absPath: string) => string | null;

export interface ImportedSymbol {
  spec: string;
  exportedName: string;
}

export interface ModuleTypeEnv {
  dir: string;
  sf: ts.SourceFile;
  typeAliases: Map<string, ts.TypeNode>;
  genericTypeAliases: Map<string, ts.TypeAliasDeclaration>;
  interfaces: Map<string, ts.InterfaceDeclaration>;
  genericInterfaces: Map<string, ts.InterfaceDeclaration>;
  classes: Map<string, ts.ClassDeclaration>;
  enums: Map<string, ts.EnumDeclaration>;
  constInits: Map<string, ts.Expression>;
  varDecls: Map<string, ts.VariableDeclaration>;
  functions: Map<string, ts.FunctionDeclaration[]>;
  defaultExportExpr?: ts.Expression;
  localExports: Map<string, string>;
  exportEquals?: string;
  namespaces: Map<string, ts.ModuleDeclaration[]>;
  namespaceImports: Map<string, string>;
  importedFrom: Map<string, ImportedSymbol>;
  reexports: Map<string, ImportedSymbol>;
  namespaceReexports: Map<string, string>;
  starReexports: string[];
}

export function readDiskTsFile(absPath: string): string | null {
  try {
    if (!statSync(absPath).isFile()) return null;
    return readFileSync(absPath, "utf8");
  } catch {
    return null;
  }
}

export function isRelativeSpecifier(spec: string): boolean {
  return spec.startsWith("./") || spec.startsWith("../") || spec === "." || spec === "..";
}

const isDeclFile = (p: string): boolean => /\.d\.[cm]?ts$/i.test(p);
const isTsSourceFile = (p: string): boolean => /\.[cm]?tsx?$/i.test(p) && !isDeclFile(p);
const isAnyTsFile = (p: string): boolean => /\.[cm]?tsx?$/i.test(p);

// ---------------------------------------------------------------------------
// Workspace containment & tsconfig*.json `extends` / `baseUrl` / `paths` lookup
// ---------------------------------------------------------------------------

function resolveRealPathWithMissingTail(p: string): string | null {
  const abs = resolve(p);
  const tail: string[] = [];
  let cur = abs;
  for (;;) {
    try {
      const real = realpathSync(cur);
      return tail.length > 0 ? join(real, ...tail.reverse()) : real;
    } catch {
      try {
        if (lstatSync(cur).isSymbolicLink()) return null;
      } catch {
        // Non-existent path segment; walk up to nearest existing ancestor.
      }
      const parent = dirname(cur);
      if (parent === cur) return abs;
      tail.push(basename(cur));
      cur = parent;
    }
  }
}

/** True iff `candidatePath` stays strictly inside `rootDir` after resolving
 *  symlinks on its nearest existing ancestor (failing closed on dangling symlinks). */
export function isPathWithinRoot(rootDir: string, candidatePath: string): boolean {
  const rootReal = resolveRealPathWithMissingTail(rootDir);
  const candReal = resolveRealPathWithMissingTail(candidatePath);
  if (rootReal === null || candReal === null) return false;
  const rel = relative(rootReal, candReal);
  return rel === "" || (!rel.startsWith("..") && !isAbsolute(rel));
}

const WORKSPACE_ROOT_MARKERS = [
  "pnpm-workspace.yaml",
  "turbo.json",
  "nx.json",
  "lerna.json",
  "package.json",
  "tsconfig.json",
  "tsconfig.base.json",
] as const;

/** Infer the enclosing repository / monorepo workspace root for `startDir` so
 *  `tsconfig.json` `extends`, `paths`, `baseUrl`, and `references` can never
 *  escape outside the project boundary. */
export function inferWorkspaceRoot(startDir: string, readFile: VirtualFileReader = readDiskTsFile): string {
  const absStart = resolve(startDir);
  const absTmp = resolve(tmpdir());
  const absHome = resolve(homedir());
  const inTmp = isPathWithinRoot(absTmp, absStart) && absStart !== absTmp;
  const inHome = !inTmp && isPathWithinRoot(absHome, absStart) && absStart !== absHome;

  let dir = absStart;
  let highestMarkerDir: string | undefined;
  for (;;) {
    if (inTmp && !isPathWithinRoot(absTmp, dir)) break;
    if (inTmp && dir === absTmp) break;
    if (inHome && dir === absHome) break;

    if (existsSync(join(dir, ".git"))) {
      return dir;
    }
    for (const marker of WORKSPACE_ROOT_MARKERS) {
      const mPath = join(dir, marker);
      if (readFile(mPath) !== null || (readFile === readDiskTsFile && existsSync(mPath))) {
        highestMarkerDir = dir;
        break;
      }
    }
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return highestMarkerDir ?? absStart;
}

interface ParsedTsConfigPaths {
  configPath: string;
  configDir: string;
  baseUrl?: string;
  paths?: Record<string, string[]>;
  /** Directory against which `paths` entries resolve (`baseUrl` if set, else the config defining `paths`). */
  pathsBaseDir: string;
  include?: string[];
  exclude?: string[];
  references: string[];
}

function globPatternToRegex(pattern: string): RegExp {
  const norm = pattern.replace(/\\/g, "/").replace(/^\.\//, "");
  let re = "^";
  for (let i = 0; i < norm.length; ) {
    if (norm.startsWith("**/", i)) {
      re += "(?:.*/)?";
      i += 3;
    } else if (norm.startsWith("**", i)) {
      re += ".*";
      i += 2;
    } else if (norm[i] === "*") {
      re += "[^/]*";
      i += 1;
    } else if (norm[i] === "?") {
      re += "[^/]";
      i += 1;
    } else {
      re += norm[i]!.replace(/[.+^${}()|[\]\\]/g, "\\$&");
      i += 1;
    }
  }
  re += "$";
  return new RegExp(re);
}

function dirMatchesGlobs(configDir: string, targetDir: string, patterns: readonly string[]): boolean {
  const rel = relative(configDir, targetDir).split(sep).join("/");
  if (rel.startsWith("../") || rel === ".." || isAbsolute(rel)) return false;
  const probe = rel ? `${rel}/__reproof__.ts` : "__reproof__.ts";
  for (const raw of patterns) {
    if (typeof raw !== "string" || !raw) continue;
    let normalizedRaw = raw;
    if (isAbsolute(raw)) {
      const relRaw = relative(configDir, raw).split(sep).join("/");
      if (relRaw.startsWith("../") || relRaw === ".." || isAbsolute(relRaw)) continue;
      normalizedRaw = relRaw;
    }
    const pat = normalizedRaw.replace(/\\/g, "/").replace(/^\.\//, "").replace(/\/+$/, "");
    // Directory-style include (no glob / no extension) matches anything beneath it.
    if (!/[*?[\]]/.test(pat) && !/\.[a-z0-9]+$/i.test(pat)) {
      if (!pat || rel === pat || rel.startsWith(`${pat}/`)) return true;
      continue;
    }
    if (globPatternToRegex(pat).test(probe)) return true;
  }
  return false;
}

function expandTsConfigDirVar(raw: string, leafConfigDir: string): string {
  if (!raw.includes("${configDir}")) return raw;
  return raw.replace(/\$\{configDir\}/g, leafConfigDir);
}

function splitPkgExtendsSpec(spec: string): { pkgName: string; subpath: string } | undefined {
  if (!spec || spec.includes("\\") || spec.includes("\0")) return undefined;
  const parts = spec.split("/");
  if (parts.some((p) => !p || p === "." || p === "..")) return undefined;
  if (spec.startsWith("@")) {
    if (parts.length < 2) return undefined;
    return { pkgName: `${parts[0]}/${parts[1]}`, subpath: parts.slice(2).join("/") };
  }
  return { pkgName: parts[0]!, subpath: parts.slice(1).join("/") };
}

const EXTENDS_EXPORT_CONDITIONS = new Set(["node", "import", "require", "default"]);

function pickJsonExportTarget(val: unknown): { blocked: boolean; target?: string } {
  if (val === null) return { blocked: true };
  if (typeof val === "string") {
    return val.length > 0 ? { blocked: false, target: val } : { blocked: true };
  }
  if (Array.isArray(val)) {
    for (const item of val) {
      const hit = pickJsonExportTarget(item);
      if (hit.target) return hit;
    }
    return { blocked: true };
  }
  if (val && typeof val === "object") {
    const obj = val as Record<string, unknown>;
    // Follow Node.js conditional exports key-order semantics: the first matching
    // active condition decides (and `null` immediately fails closed without fallback).
    for (const cond of Object.keys(obj)) {
      if (!EXTENDS_EXPORT_CONDITIONS.has(cond)) continue;
      const sub = obj[cond];
      if (sub === null) return { blocked: true };
      const hit = pickJsonExportTarget(sub);
      if (hit.blocked || hit.target) return hit;
    }
  }
  return { blocked: false };
}

function resolvePkgExportTargetForExtends(
  exportsField: unknown,
  expKey: string,
): { matched: boolean; blocked: boolean; targetRel?: string } {
  if (exportsField === null) return { matched: true, blocked: true };
  if (typeof exportsField === "string") {
    return expKey === "." ? { matched: true, blocked: false, targetRel: exportsField } : { matched: false, blocked: false };
  }
  if (Array.isArray(exportsField)) {
    if (expKey !== ".") return { matched: false, blocked: false };
    const hit = pickJsonExportTarget(exportsField);
    return { matched: true, blocked: hit.blocked, targetRel: hit.target };
  }
  if (!exportsField || typeof exportsField !== "object") return { matched: false, blocked: false };
  const expMap = exportsField as Record<string, unknown>;
  const keys = Object.keys(expMap);
  const isSubpathMap = keys.some((k) => k === "." || k.startsWith("./"));
  if (!isSubpathMap) {
    if (expKey !== ".") return { matched: false, blocked: false };
    const hit = pickJsonExportTarget(expMap);
    return { matched: true, blocked: hit.blocked, targetRel: hit.target };
  }
  if (Object.prototype.hasOwnProperty.call(expMap, expKey)) {
    const val = expMap[expKey];
    if (val === null) return { matched: true, blocked: true };
    const hit = pickJsonExportTarget(val);
    return { matched: true, blocked: hit.blocked, targetRel: hit.target };
  }
  const wildcardHits: Array<{ prefixLen: number; suffixLen: number; matched: string; val: unknown }> = [];
  for (const [pat, val] of Object.entries(expMap)) {
    const star = pat.indexOf("*");
    if (star < 0 || pat.indexOf("*", star + 1) >= 0) continue;
    const prefix = pat.slice(0, star);
    const suffix = pat.slice(star + 1);
    if (expKey.length >= prefix.length + suffix.length && expKey.startsWith(prefix) && expKey.endsWith(suffix)) {
      wildcardHits.push({
        prefixLen: prefix.length,
        suffixLen: suffix.length,
        matched: expKey.slice(prefix.length, expKey.length - suffix.length),
        val,
      });
    }
  }
  if (wildcardHits.length === 0) return { matched: false, blocked: false };
  wildcardHits.sort((a, b) => b.prefixLen - a.prefixLen || b.suffixLen - a.suffixLen);
  const best = wildcardHits[0]!;
  if (best.val === null) return { matched: true, blocked: true };
  const hit = pickJsonExportTarget(best.val);
  return {
    matched: true,
    blocked: hit.blocked,
    targetRel: !hit.blocked && hit.target ? hit.target.replace(/\*/g, best.matched) : undefined,
  };
}

function resolveExtendsPath(
  fromConfigDir: string,
  extSpec: string,
  readFile: VirtualFileReader,
  workspaceRoot: string,
  fromNodeModules: boolean,
): { path: string; fromNodeModules: boolean } | undefined {
  if (!extSpec || extSpec.includes("\0")) return undefined;
  const reader = fromNodeModules ? readDiskTsFile : readFile;
  if (extSpec.startsWith(".") || extSpec.startsWith("/") || isAbsolute(extSpec)) {
    const base = resolve(fromConfigDir, extSpec);
    for (const cand of [base, `${base}.json`, join(base, "tsconfig.json")]) {
      if (!isPathWithinRoot(workspaceRoot, cand)) continue;
      if (reader(cand) !== null) return { path: cand, fromNodeModules };
    }
    return undefined;
  }
  // Package-based `extends` (e.g. `@scope/tsconfig/base` or `@scope/tsconfig/tsconfig.node.json`)
  // resolved strictly within `workspaceRoot`'s `node_modules`.
  const parsedPkg = splitPkgExtendsSpec(extSpec);
  if (!parsedPkg) return undefined;
  let dir = resolve(fromConfigDir);
  for (;;) {
    if (!isPathWithinRoot(workspaceRoot, dir)) break;
    const pkgDir = join(dir, "node_modules", parsedPkg.pkgName);
    const pjPath = join(pkgDir, "package.json");
    let hasPkgJson = false;
    try {
      hasPkgJson = lstatSync(pjPath).isFile() || lstatSync(pjPath).isSymbolicLink();
    } catch {
      hasPkgJson = false;
    }
    if (hasPkgJson) {
      // Nearest installed package shadows ancestor `node_modules` copies: once `package.json`
      // exists here, resolve strictly within this package or fail closed (never walk upward
      // and never fall back to raw file access on blocked `exports` or malformed JSON).
      if (!isPathWithinRoot(workspaceRoot, pkgDir) || !isPathWithinRoot(workspaceRoot, pjPath)) {
        return undefined;
      }
      const pjText = readDiskTsFile(pjPath);
      if (pjText === null) return undefined;
      let pj: Record<string, unknown>;
      try {
        const parsed = JSON.parse(pjText);
        if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) return undefined;
        pj = parsed as Record<string, unknown>;
      } catch {
        return undefined;
      }
      const expKey = parsedPkg.subpath ? `./${parsedPkg.subpath}` : ".";
      if (Object.prototype.hasOwnProperty.call(pj, "exports") && pj.exports !== undefined) {
        const res = resolvePkgExportTargetForExtends(pj.exports, expKey);
        if (res.matched && !res.blocked && res.targetRel) {
          const cand = resolve(pkgDir, res.targetRel);
          if (isPathWithinRoot(pkgDir, cand) && isPathWithinRoot(workspaceRoot, cand) && readDiskTsFile(cand) !== null) {
            return { path: cand, fromNodeModules: true };
          }
        }
        return undefined;
      }
      if (!parsedPkg.subpath && typeof pj.main === "string" && pj.main) {
        const cand = resolve(pkgDir, pj.main);
        if (isPathWithinRoot(pkgDir, cand) && isPathWithinRoot(workspaceRoot, cand) && readDiskTsFile(cand) !== null) {
          return { path: cand, fromNodeModules: true };
        }
      }
      const base = join(dir, "node_modules", extSpec);
      for (const cand of [base, `${base}.json`, join(base, "tsconfig.json")]) {
        if (!isPathWithinRoot(pkgDir, cand) || !isPathWithinRoot(workspaceRoot, cand)) continue;
        if (readDiskTsFile(cand) !== null) return { path: cand, fromNodeModules: true };
      }
      return undefined;
    }
    const base = join(dir, "node_modules", extSpec);
    for (const cand of [base, `${base}.json`, join(base, "tsconfig.json")]) {
      if (!isPathWithinRoot(pkgDir, cand) || !isPathWithinRoot(workspaceRoot, cand)) continue;
      if (readDiskTsFile(cand) !== null) return { path: cand, fromNodeModules: true };
    }
    if (dir === workspaceRoot) break;
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return undefined;
}

function loadTsConfigChain(
  configPath: string,
  readFile: VirtualFileReader,
  workspaceRoot: string,
  leafConfigDir: string,
  visiting = new Set<string>(),
  depth = 0,
  fromNodeModules = false,
): ParsedTsConfigPaths | undefined {
  const absPath = resolve(configPath);
  if (depth > 10 || visiting.has(absPath)) return undefined;
  if (!isPathWithinRoot(workspaceRoot, absPath)) return undefined;
  const text = fromNodeModules ? readDiskTsFile(absPath) : readFile(absPath);
  if (text === null) return undefined;

  // Path-scoped cycle detection: blocks A -> B -> A while permitting diamond `extends` arrays.
  const nextVisiting = new Set(visiting);
  nextVisiting.add(absPath);
  const parsed = ts.parseConfigFileTextToJson(absPath, text);
  if (parsed.error || !parsed.config || typeof parsed.config !== "object") return undefined;

  const cfg = parsed.config as Record<string, unknown>;
  const configDir = dirname(absPath);

  let parentMerged: ParsedTsConfigPaths | undefined;
  if (typeof cfg.extends === "string" && cfg.extends) {
    const ext = resolveExtendsPath(configDir, cfg.extends, readFile, workspaceRoot, fromNodeModules);
    if (ext) {
      parentMerged = loadTsConfigChain(ext.path, readFile, workspaceRoot, leafConfigDir, nextVisiting, depth + 1, ext.fromNodeModules);
    }
  } else if (Array.isArray(cfg.extends)) {
    for (const item of cfg.extends) {
      if (typeof item !== "string" || !item) continue;
      const ext = resolveExtendsPath(configDir, item, readFile, workspaceRoot, fromNodeModules);
      if (!ext) continue;
      const next = loadTsConfigChain(ext.path, readFile, workspaceRoot, leafConfigDir, nextVisiting, depth + 1, ext.fromNodeModules);
      if (next) {
        parentMerged = {
          configPath: next.configPath,
          configDir: next.configDir,
          baseUrl: next.baseUrl ?? parentMerged?.baseUrl,
          paths: next.paths ?? parentMerged?.paths,
          pathsBaseDir: next.paths ? next.pathsBaseDir : (parentMerged?.pathsBaseDir ?? next.pathsBaseDir),
          include: next.include ?? parentMerged?.include,
          exclude: next.exclude ?? parentMerged?.exclude,
          references: parentMerged ? [...parentMerged.references, ...next.references] : next.references,
        };
      }
    }
  }

  const co =
    cfg.compilerOptions && typeof cfg.compilerOptions === "object"
      ? (cfg.compilerOptions as Record<string, unknown>)
      : undefined;

  let ownBaseUrl: string | undefined;
  if (typeof co?.baseUrl === "string" && co.baseUrl) {
    const expanded = expandTsConfigDirVar(co.baseUrl, leafConfigDir);
    const resolvedBase = resolve(configDir, expanded);
    if (isPathWithinRoot(workspaceRoot, resolvedBase)) ownBaseUrl = resolvedBase;
  }
  const baseUrl = ownBaseUrl ?? parentMerged?.baseUrl;

  let ownPaths: Record<string, string[]> | undefined;
  if (co?.paths && typeof co.paths === "object") {
    const out: Record<string, string[]> = {};
    for (const [k, v] of Object.entries(co.paths as Record<string, unknown>)) {
      if (Array.isArray(v)) {
        const targets = v
          .filter((x): x is string => typeof x === "string" && x.length > 0)
          .map((x) => expandTsConfigDirVar(x, leafConfigDir));
        if (targets.length > 0) out[k] = targets;
      }
    }
    if (Object.keys(out).length > 0) ownPaths = out;
  }

  const paths = ownPaths ?? parentMerged?.paths;
  const pathsBaseDir = baseUrl ?? (ownPaths ? configDir : (parentMerged?.pathsBaseDir ?? configDir));
  const include = Array.isArray(cfg.include)
    ? cfg.include
        .filter((x): x is string => typeof x === "string")
        .map((x) => expandTsConfigDirVar(x, leafConfigDir))
    : parentMerged?.include;
  const exclude = Array.isArray(cfg.exclude)
    ? cfg.exclude
        .filter((x): x is string => typeof x === "string")
        .map((x) => expandTsConfigDirVar(x, leafConfigDir))
    : parentMerged?.exclude;
  const references: string[] = [];
  if (Array.isArray(cfg.references)) {
    for (const ref of cfg.references) {
      if (ref && typeof ref === "object" && typeof (ref as { path?: unknown }).path === "string") {
        const refBase = resolve(configDir, (ref as { path: string }).path);
        const refCfg = refBase.endsWith(".json") ? refBase : join(refBase, "tsconfig.json");
        if (isPathWithinRoot(workspaceRoot, refCfg)) references.push(refCfg);
      }
    }
  }

  return { configPath: absPath, configDir, baseUrl, paths, pathsBaseDir, include, exclude, references };
}

const tsConfigCacheByReader = new WeakMap<VirtualFileReader, Map<string, ParsedTsConfigPaths[]>>();

function discoverTsConfigsForDir(
  fromDir: string,
  readFile: VirtualFileReader,
  workspaceRoot: string,
): ParsedTsConfigPaths[] {
  let readerCache = tsConfigCacheByReader.get(readFile);
  if (!readerCache) {
    readerCache = new Map();
    tsConfigCacheByReader.set(readFile, readerCache);
  }
  const absFrom = resolve(fromDir);
  const absRoot = resolve(workspaceRoot);
  const cacheKey = `${absRoot}::${absFrom}`;
  const cached = readerCache.get(cacheKey);
  if (cached) return cached;

  const explicitMatched: ParsedTsConfigPaths[] = [];
  const rootDefault: ParsedTsConfigPaths[] = [];
  const fallback: ParsedTsConfigPaths[] = [];
  const seenConfigs = new Set<string>();

  const considerConfig = (cfgPath: string, isRootTsConfig: boolean): void => {
    const absCfg = resolve(cfgPath);
    if (seenConfigs.has(absCfg) || !isPathWithinRoot(absRoot, absCfg)) return;
    seenConfigs.add(absCfg);
    const parsed = loadTsConfigChain(absCfg, readFile, absRoot, dirname(absCfg));
    if (!parsed) return;
    const hasMapping = Boolean(parsed.paths || parsed.baseUrl);
    const isExcluded = parsed.exclude && parsed.exclude.length > 0 && dirMatchesGlobs(parsed.configDir, absFrom, parsed.exclude);
    const isIncluded = parsed.include && parsed.include.length > 0 && dirMatchesGlobs(parsed.configDir, absFrom, parsed.include);

    if (hasMapping) {
      if (isIncluded && !isExcluded) explicitMatched.push(parsed);
      else if (isRootTsConfig && !parsed.include && !isExcluded) rootDefault.push(parsed);
      else fallback.push(parsed);
    }
    for (const refPath of parsed.references) {
      considerConfig(refPath, false);
    }
  };

  let dir = absFrom;
  for (;;) {
    if (!isPathWithinRoot(absRoot, dir)) break;
    const candidates = [
      join(dir, "tsconfig.json"),
      join(dir, "tsconfig.node.json"),
      join(dir, "tsconfig.app.json"),
      join(dir, "tsconfig.base.json"),
    ];
    let foundAnyInDir = false;
    for (let i = 0; i < candidates.length; i++) {
      const c = candidates[i]!;
      if (readFile(c) !== null) {
        foundAnyInDir = true;
        considerConfig(c, i === 0);
      }
    }
    if (foundAnyInDir && (explicitMatched.length > 0 || rootDefault.length > 0 || fallback.length > 0)) break;
    if (dir === absRoot) break;
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }

  const ordered = [...explicitMatched, ...rootDefault, ...fallback];
  readerCache.set(cacheKey, ordered);
  return ordered;
}

/** Resolve candidate target paths (without file extensions added) from the nearest
 *  matching `tsconfig*.json` `compilerOptions.paths` and `compilerOptions.baseUrl`,
 *  enforcing strict workspace-root containment on every resolved path. */
export function resolveTsConfigPathTargets(
  fromDir: string,
  spec: string,
  readFile: VirtualFileReader = readDiskTsFile,
  opts?: { rootDir?: string },
): { pathTargets: string[]; baseUrlTargets: string[] } {
  const pathTargets: string[] = [];
  const baseUrlTargets: string[] = [];
  if (!fromDir || !spec || isRelativeSpecifier(spec) || spec.startsWith("node:") || isAbsolute(spec) || spec.includes("\0")) {
    return { pathTargets, baseUrlTargets };
  }
  const workspaceRoot = opts?.rootDir ? resolve(opts.rootDir) : inferWorkspaceRoot(fromDir, readFile);
  const configs = discoverTsConfigsForDir(fromDir, readFile, workspaceRoot);
  const seenPath = new Set<string>();
  const seenBase = new Set<string>();

  for (const cfg of configs) {
    if (cfg.paths) {
      const exact = cfg.paths[spec];
      if (exact) {
        for (const t of exact) {
          const full = resolve(cfg.pathsBaseDir, t);
          if (!isPathWithinRoot(workspaceRoot, full)) continue;
          if (!seenPath.has(full)) {
            seenPath.add(full);
            pathTargets.push(full);
          }
        }
      }
      const wildcardHits: Array<{ prefixLen: number; suffixLen: number; targets: string[]; matched: string }> = [];
      for (const [pattern, targets] of Object.entries(cfg.paths)) {
        const star = pattern.indexOf("*");
        if (star < 0 || pattern.indexOf("*", star + 1) >= 0) continue;
        const prefix = pattern.slice(0, star);
        const suffix = pattern.slice(star + 1);
        if (spec.length >= prefix.length + suffix.length && spec.startsWith(prefix) && spec.endsWith(suffix)) {
          wildcardHits.push({
            prefixLen: prefix.length,
            suffixLen: suffix.length,
            targets,
            matched: spec.slice(prefix.length, spec.length - suffix.length),
          });
        }
      }
      wildcardHits.sort((a, b) => b.prefixLen - a.prefixLen || b.suffixLen - a.suffixLen);
      for (const hit of wildcardHits) {
        for (const t of hit.targets) {
          const substituted = t.replace(/\*/g, hit.matched);
          const full = resolve(cfg.pathsBaseDir, substituted);
          if (!isPathWithinRoot(workspaceRoot, full)) continue;
          if (!seenPath.has(full)) {
            seenPath.add(full);
            pathTargets.push(full);
          }
        }
      }
    }
    if (cfg.baseUrl) {
      const full = resolve(cfg.baseUrl, spec);
      if (isPathWithinRoot(workspaceRoot, full) && !seenBase.has(full)) {
        seenBase.add(full);
        baseUrlTargets.push(full);
      }
    }
  }
  return { pathTargets, baseUrlTargets };
}

function candidateTsPathsForStem(base: string, allowDeclFiles: boolean): string[] {
  const stripped =
    base.endsWith(".js")
      ? base.slice(0, -3)
      : base.endsWith(".mjs") || base.endsWith(".cjs")
        ? base.slice(0, -4)
        : undefined;
  const stem = stripped ?? base;
  const out: string[] = [];
  if (allowDeclFiles ? isAnyTsFile(base) : isTsSourceFile(base)) {
    out.push(base);
  }
  out.push(
    `${stem}.ts`,
    `${stem}.tsx`,
    `${stem}.mts`,
    `${stem}.cts`,
    `${stem}/index.ts`,
    `${stem}/index.tsx`,
  );
  if (allowDeclFiles) {
    out.push(`${stem}.d.ts`, `${stem}.d.mts`, `${stem}.d.cts`, `${stem}/index.d.ts`);
  }
  return out;
}

/** Resolve a relative OR tsconfig-aliased TypeScript specifier (supporting ESM
 *  `.js`/`.mjs`/`.cjs` -> `.ts`/`.tsx`/`.mts`/`.cts`, extensionless imports,
 *  `/index.ts`, and optional `.d.ts` type declarations) via `readFile`. */
export function resolveTsModuleFile(
  searchDirs: readonly string[],
  spec: string,
  readFile: VirtualFileReader = readDiskTsFile,
  opts: { allowDeclFiles?: boolean; rootDir?: string } = {},
): { filePath: string; text: string } | undefined {
  const allowDecl = Boolean(opts.allowDeclFiles);
  const validExt = allowDecl ? isAnyTsFile : isTsSourceFile;
  const seen = new Set<string>();

  const tryBase = (baseAbs: string, enforceRoot?: string): { filePath: string; text: string } | undefined => {
    for (const full of candidateTsPathsForStem(baseAbs, allowDecl)) {
      if (seen.has(full) || !validExt(full)) continue;
      seen.add(full);
      if (enforceRoot && !isPathWithinRoot(enforceRoot, full)) continue;
      const text = readFile(full);
      if (text !== null) return { filePath: full, text };
    }
    return undefined;
  };

  if (isRelativeSpecifier(spec)) {
    for (const dir of searchDirs) {
      if (!dir) continue;
      const hit = tryBase(resolve(dir, spec), opts.rootDir);
      if (hit) return hit;
    }
    return undefined;
  }

  for (const dir of searchDirs) {
    if (!dir) continue;
    const workspaceRoot = opts.rootDir ? resolve(opts.rootDir) : inferWorkspaceRoot(dir, readFile);
    const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(dir, spec, readFile, { rootDir: workspaceRoot });
    for (const target of pathTargets) {
      const hit = tryBase(target, workspaceRoot);
      if (hit) return hit;
    }
    for (const target of baseUrlTargets) {
      const hit = tryBase(target, workspaceRoot);
      if (hit) return hit;
    }
  }
  return undefined;
}

/** Resolve a relative TypeScript specifier (supporting ESM `.js`/`.mjs`/`.cjs` -> `.ts`/`.tsx`/`.mts`/`.cts`,
 *  extensionless imports, and `/index.ts`) via `readFile` (defaulting to disk `fs`). */
export function resolveRelativeTsFile(
  searchDirs: readonly string[],
  spec: string,
  readFile: VirtualFileReader = readDiskTsFile,
): { filePath: string; text: string } | undefined {
  if (!isRelativeSpecifier(spec)) return undefined;
  return resolveTsModuleFile(searchDirs, spec, readFile);
}

const hasOnlyDefaultTypeParams = (tps: ts.NodeArray<ts.TypeParameterDeclaration> | undefined): boolean =>
  !tps || tps.length === 0 || tps.every((tp) => tp.default !== undefined);

export function collectModuleTypes(sf: ts.SourceFile, dir: string): ModuleTypeEnv {
  const typeAliases = new Map<string, ts.TypeNode>();
  const genericTypeAliases = new Map<string, ts.TypeAliasDeclaration>();
  const interfaces = new Map<string, ts.InterfaceDeclaration>();
  const genericInterfaces = new Map<string, ts.InterfaceDeclaration>();
  const classes = new Map<string, ts.ClassDeclaration>();
  const enums = new Map<string, ts.EnumDeclaration>();
  const constInits = new Map<string, ts.Expression>();
  const varDecls = new Map<string, ts.VariableDeclaration>();
  const functions = new Map<string, ts.FunctionDeclaration[]>();
  let defaultExportExpr: ts.Expression | undefined;
  const localExports = new Map<string, string>();
  const namespaces = new Map<string, ts.ModuleDeclaration[]>();
  const namespaceImports = new Map<string, string>();
  let exportEquals: string | undefined;
  const importedFrom = new Map<string, ImportedSymbol>();
  const reexports = new Map<string, ImportedSymbol>();
  const namespaceReexports = new Map<string, string>();
  const starReexports: string[] = [];

  const letDecls: { name: string; init: ts.Expression }[] = [];

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt)) {
      const spec = ts.isStringLiteral(stmt.moduleSpecifier) ? stmt.moduleSpecifier.text : "";
      const clause = stmt.importClause;
      if (!spec || !clause) continue;
      if (clause.name) {
        importedFrom.set(clause.name.text, { spec, exportedName: "default" });
      }
      if (clause.namedBindings) {
        if (ts.isNamedImports(clause.namedBindings)) {
          for (const el of clause.namedBindings.elements) {
            const local = el.name.text;
            const exportedName = el.propertyName ? el.propertyName.text : local;
            importedFrom.set(local, { spec, exportedName });
          }
        } else if (ts.isNamespaceImport(clause.namedBindings)) {
          namespaceImports.set(clause.namedBindings.name.text, spec);
        }
      }
    } else if (ts.isImportEqualsDeclaration(stmt) && ts.isExternalModuleReference(stmt.moduleReference)) {
      if (ts.isStringLiteral(stmt.moduleReference.expression)) {
        importedFrom.set(stmt.name.text, { spec: stmt.moduleReference.expression.text, exportedName: "default" });
      }
    } else if (ts.isExportAssignment(stmt)) {
      if (stmt.isExportEquals && ts.isIdentifier(stmt.expression)) {
        exportEquals = stmt.expression.text;
      } else if (!stmt.isExportEquals && ts.isIdentifier(stmt.expression)) {
        localExports.set("default", stmt.expression.text);
      } else if (!stmt.isExportEquals) {
        defaultExportExpr = stmt.expression;
      }
    } else if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const spec = stmt.moduleSpecifier.text;
      if (!stmt.exportClause) {
        starReexports.push(spec);
      } else if (ts.isNamespaceExport(stmt.exportClause)) {
        namespaceReexports.set(stmt.exportClause.name.text, spec);
      } else if (ts.isNamedExports(stmt.exportClause)) {
        for (const el of stmt.exportClause.elements) {
          const exported = el.name.text;
          const sourceName = el.propertyName ? el.propertyName.text : exported;
          reexports.set(exported, { spec, exportedName: sourceName });
        }
      }
    } else if (ts.isExportDeclaration(stmt) && !stmt.moduleSpecifier && stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
      for (const el of stmt.exportClause.elements) {
        const exported = el.name.text;
        const local = el.propertyName ? el.propertyName.text : exported;
        localExports.set(exported, local);
      }
    } else if (ts.isTypeAliasDeclaration(stmt)) {
      if (hasOnlyDefaultTypeParams(stmt.typeParameters)) typeAliases.set(stmt.name.text, stmt.type);
      if (stmt.typeParameters?.length) genericTypeAliases.set(stmt.name.text, stmt);
    } else if (ts.isInterfaceDeclaration(stmt)) {
      if (hasOnlyDefaultTypeParams(stmt.typeParameters)) interfaces.set(stmt.name.text, stmt);
      if (stmt.typeParameters?.length) genericInterfaces.set(stmt.name.text, stmt);
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      classes.set(stmt.name.text, stmt);
    } else if (ts.isEnumDeclaration(stmt)) {
      enums.set(stmt.name.text, stmt);
    } else if (ts.isFunctionDeclaration(stmt)) {
      const mods = ts.canHaveModifiers(stmt) ? ts.getModifiers(stmt) : undefined;
      const isDefault = Boolean(mods?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword));
      if (stmt.name) {
        const list = functions.get(stmt.name.text);
        if (list) list.push(stmt);
        else functions.set(stmt.name.text, [stmt]);
        if (isDefault && !localExports.has("default")) {
          localExports.set("default", stmt.name.text);
        }
      } else if (isDefault) {
        const list = functions.get("default");
        if (list) list.push(stmt);
        else functions.set("default", [stmt]);
      }
    } else if (ts.isVariableStatement(stmt)) {
      const isConst = (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0;
      const isLet = (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0;
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name)) {
          varDecls.set(decl.name.text, decl);
          if (isConst && decl.initializer) {
            constInits.set(decl.name.text, decl.initializer);
          } else if (isLet && decl.initializer) {
            letDecls.push({ name: decl.name.text, init: decl.initializer });
          }
        }
      }
    } else if (ts.isModuleDeclaration(stmt) && ts.isIdentifier(stmt.name)) {
      const list = namespaces.get(stmt.name.text);
      if (list) list.push(stmt);
      else namespaces.set(stmt.name.text, [stmt]);
    }
  }

  // Include unmodified top-level `let` declarations in `constInits` so `typeof arr[number]`
  // and `keyof typeof tbl` resolve in `prefer-let` codebases when the binding is never reassigned/mutated.
  if (letDecls.length > 0) {
    const mutated = new Set<string>();
    let hasEval = false;
    const ASSIGN_OPS = new Set<ts.SyntaxKind>([
      ts.SyntaxKind.EqualsToken, ts.SyntaxKind.PlusEqualsToken, ts.SyntaxKind.MinusEqualsToken,
      ts.SyntaxKind.AsteriskEqualsToken, ts.SyntaxKind.SlashEqualsToken, ts.SyntaxKind.PercentEqualsToken,
      ts.SyntaxKind.AsteriskAsteriskEqualsToken, ts.SyntaxKind.LessThanLessThanEqualsToken,
      ts.SyntaxKind.GreaterThanGreaterThanEqualsToken, ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken,
      ts.SyntaxKind.AmpersandEqualsToken, ts.SyntaxKind.BarEqualsToken, ts.SyntaxKind.CaretEqualsToken,
      ts.SyntaxKind.BarBarEqualsToken, ts.SyntaxKind.AmpersandAmpersandEqualsToken, ts.SyntaxKind.QuestionQuestionEqualsToken,
    ]);
    const MUT_METHODS = new Set([
      "push", "pop", "splice", "shift", "unshift", "sort", "reverse", "fill", "copyWithin",
      "set", "add", "delete", "clear",
    ]);
    const markTarget = (node: ts.Node): void => {
      if (ts.isIdentifier(node)) mutated.add(node.text);
      else if (ts.isParenthesizedExpression(node) || ts.isNonNullExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) markTarget(node.expression);
      else if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) markTarget(node.expression);
      else if (ts.isArrayLiteralExpression(node)) {
        for (const el of node.elements) {
          if (ts.isSpreadElement(el)) markTarget(el.expression);
          else if (ts.isBinaryExpression(el) && el.operatorToken.kind === ts.SyntaxKind.EqualsToken) markTarget(el.left);
          else markTarget(el);
        }
      } else if (ts.isObjectLiteralExpression(node)) {
        for (const p of node.properties) {
          if (ts.isShorthandPropertyAssignment(p)) mutated.add(p.name.text);
          else if (ts.isPropertyAssignment(p)) markTarget(ts.isBinaryExpression(p.initializer) && p.initializer.operatorToken.kind === ts.SyntaxKind.EqualsToken ? p.initializer.left : p.initializer);
          else if (ts.isSpreadAssignment(p)) markTarget(p.expression);
        }
      }
    };
    const scanMut = (n: ts.Node): void => {
      if (ts.isCallExpression(n)) {
        if (ts.isIdentifier(n.expression) && n.expression.text === "eval") hasEval = true;
        else if (ts.isPropertyAccessExpression(n.expression)) {
          const prop = n.expression.name.text;
          if (MUT_METHODS.has(prop)) markTarget(n.expression.expression);
          else if (
            ts.isIdentifier(n.expression.expression) &&
            ((n.expression.expression.text === "Object" && (prop === "assign" || prop === "defineProperty" || prop === "defineProperties" || prop === "setPrototypeOf")) ||
              (n.expression.expression.text === "Reflect" && (prop === "set" || prop === "deleteProperty" || prop === "defineProperty" || prop === "setPrototypeOf"))) &&
            n.arguments.length >= 1
          ) {
            markTarget(n.arguments[0]!);
          }
        }
      } else if (ts.isBinaryExpression(n) && ASSIGN_OPS.has(n.operatorToken.kind)) {
        markTarget(n.left);
      } else if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) {
        markTarget(n.operand);
      } else if (ts.isDeleteExpression(n)) {
        markTarget(n.expression);
      } else if ((ts.isForInStatement(n) || ts.isForOfStatement(n)) && !ts.isVariableDeclarationList(n.initializer)) {
        markTarget(n.initializer);
      }
      ts.forEachChild(n, scanMut);
    };
    scanMut(sf);
    if (!hasEval) {
      const seenLet = new Set<string>();
      for (const { name, init } of letDecls) {
        if (seenLet.has(name)) {
          constInits.delete(name);
          continue;
        }
        seenLet.add(name);
        if (!mutated.has(name) && !constInits.has(name)) {
          constInits.set(name, init);
        }
      }
    }
  }

  // Mirror local `export { localName as exportedName }` aliases (common in bundled `.d.ts` files)
  // so downstream type/export lookups work seamlessly without colliding with existing local names.
  for (const [exported, local] of localExports) {
    const imp = importedFrom.get(local);
    if (imp && !reexports.has(exported)) reexports.set(exported, imp);
    if (typeAliases.has(local) && !typeAliases.has(exported)) typeAliases.set(exported, typeAliases.get(local)!);
    if (genericTypeAliases.has(local) && !genericTypeAliases.has(exported)) genericTypeAliases.set(exported, genericTypeAliases.get(local)!);
    if (interfaces.has(local) && !interfaces.has(exported)) interfaces.set(exported, interfaces.get(local)!);
    if (genericInterfaces.has(local) && !genericInterfaces.has(exported)) genericInterfaces.set(exported, genericInterfaces.get(local)!);
    if (classes.has(local) && !classes.has(exported)) classes.set(exported, classes.get(local)!);
    if (enums.has(local) && !enums.has(exported)) enums.set(exported, enums.get(local)!);
    if (constInits.has(local) && !constInits.has(exported)) constInits.set(exported, constInits.get(local)!);
    if (varDecls.has(local) && !varDecls.has(exported)) varDecls.set(exported, varDecls.get(local)!);
    if (functions.has(local) && !functions.has(exported)) functions.set(exported, functions.get(local)!);
    if (namespaces.has(local) && !namespaces.has(exported)) namespaces.set(exported, namespaces.get(local)!);
  }

  return {
    dir,
    sf,
    typeAliases,
    genericTypeAliases,
    interfaces,
    genericInterfaces,
    classes,
    enums,
    constInits,
    varDecls,
    functions,
    defaultExportExpr,
    localExports,
    exportEquals,
    namespaces,
    namespaceImports,
    importedFrom,
    reexports,
    namespaceReexports,
    starReexports,
  };
}

// ---------------------------------------------------------------------------
// Generic npm package `.d.ts` discovery (exports, types/typings, @types/*)
// ---------------------------------------------------------------------------

export interface ResolvedPackageDts {
  filePath: string;
  text: string;
  pkgName: string;
  pkgVersion: string;
  pkgRoot: string;
  runtimeEntryPath?: string;
}

function parseBarePackageSpecifier(spec: string): { pkgName: string; subpath: string } | undefined {
  if (!spec || isRelativeSpecifier(spec) || spec.startsWith("node:") || isAbsolute(spec)) return undefined;
  const parts = spec.split("/");
  if (spec.startsWith("@")) {
    if (parts.length < 2 || !parts[1]) return undefined;
    const pkgName = `${parts[0]}/${parts[1]}`;
    const rest = parts.slice(2).join("/");
    return { pkgName, subpath: rest ? `./${rest}` : "." };
  }
  const pkgName = parts[0]!;
  const rest = parts.slice(1).join("/");
  return { pkgName, subpath: rest ? `./${rest}` : "." };
}

function candidateDtsForTarget(pkgRoot: string, rawTarget: string): string[] {
  const full = resolve(pkgRoot, rawTarget);
  if (isDeclFile(full)) return [full];
  const m = /^(.*)\.(?:[cm]?js)$/i.exec(full);
  if (m) {
    const stem = m[1]!;
    if (full.endsWith(".mjs")) return [`${stem}.d.mts`, `${stem}.d.ts`];
    if (full.endsWith(".cjs")) return [`${stem}.d.cts`, `${stem}.d.ts`];
    return [`${stem}.d.ts`, `${stem}.d.mts`, `${stem}.d.cts`];
  }
  return [`${full}.d.ts`, `${full}.d.mts`, `${full}.d.cts`, join(full, "index.d.ts")];
}

function collectExportTargetsForConditions(node: unknown, out: string[]): void {
  if (typeof node === "string") {
    out.push(node);
    return;
  }
  if (Array.isArray(node)) {
    for (const item of node) collectExportTargetsForConditions(item, out);
    return;
  }
  if (!node || typeof node !== "object") return;
  const obj = node as Record<string, unknown>;
  const priority = ["types", "import", "node", "default", "require"];
  for (const key of priority) {
    if (key in obj) collectExportTargetsForConditions(obj[key], out);
  }
  for (const [key, val] of Object.entries(obj)) {
    if (!priority.includes(key)) collectExportTargetsForConditions(val, out);
  }
}

function matchPackageExportsTargets(exportsField: unknown, subpath: string): string[] {
  if (typeof exportsField === "string") {
    return subpath === "." ? [exportsField] : [];
  }
  if (!exportsField || typeof exportsField !== "object" || Array.isArray(exportsField)) {
    return [];
  }
  const obj = exportsField as Record<string, unknown>;
  const keys = Object.keys(obj);
  const isSubpathMap = keys.some((k) => k === "." || k.startsWith("./"));
  if (!isSubpathMap) {
    if (subpath !== ".") return [];
    const out: string[] = [];
    collectExportTargetsForConditions(obj, out);
    return out;
  }
  if (subpath in obj) {
    const out: string[] = [];
    collectExportTargetsForConditions(obj[subpath], out);
    return out;
  }
  // Wildcard subpath patterns (e.g. "./*": "./dist/*.js")
  const hits: Array<{ prefixLen: number; rawTargets: string[]; matched: string }> = [];
  for (const [pattern, val] of Object.entries(obj)) {
    const star = pattern.indexOf("*");
    if (star < 0 || pattern.indexOf("*", star + 1) >= 0) continue;
    const prefix = pattern.slice(0, star);
    const suffix = pattern.slice(star + 1);
    if (subpath.length >= prefix.length + suffix.length && subpath.startsWith(prefix) && subpath.endsWith(suffix)) {
      const rawTargets: string[] = [];
      collectExportTargetsForConditions(val, rawTargets);
      hits.push({
        prefixLen: prefix.length,
        rawTargets,
        matched: subpath.slice(prefix.length, subpath.length - suffix.length),
      });
    }
  }
  hits.sort((a, b) => b.prefixLen - a.prefixLen);
  const out: string[] = [];
  for (const hit of hits) {
    for (const t of hit.rawTargets) out.push(t.replace(/\*/g, hit.matched));
  }
  return out;
}

function tryResolveDtsInPackageDir(
  pkgRoot: string,
  subpath: string,
): ResolvedPackageDts | undefined {
  const pkgJsonPath = join(pkgRoot, "package.json");
  const pkgJsonText = readDiskTsFile(pkgJsonPath);
  if (pkgJsonText === null) return undefined;
  let pkg: Record<string, unknown>;
  try {
    pkg = JSON.parse(pkgJsonText) as Record<string, unknown>;
  } catch {
    return undefined;
  }
  const pkgName = typeof pkg.name === "string" ? pkg.name : "";
  const pkgVersion = typeof pkg.version === "string" ? pkg.version : "0.0.0";

  const tryTargetList = (targets: string[]): ResolvedPackageDts | undefined => {
    let runtimeEntryPath: string | undefined;
    for (const raw of targets) {
      const absRaw = resolve(pkgRoot, raw);
      if (!isDeclFile(absRaw) && readDiskTsFile(absRaw) !== null) {
        runtimeEntryPath = absRaw;
        break;
      }
    }
    for (const raw of targets) {
      for (const cand of candidateDtsForTarget(pkgRoot, raw)) {
        const text = readDiskTsFile(cand);
        if (text !== null) {
          return { filePath: cand, text, pkgName, pkgVersion, pkgRoot, runtimeEntryPath };
        }
      }
    }
    return undefined;
  };

  if (pkg.exports !== undefined) {
    const expTargets = matchPackageExportsTargets(pkg.exports, subpath);
    const hit = tryTargetList(expTargets);
    if (hit) return hit;
  }

  const fallbackTargets: string[] = [];
  if (subpath === ".") {
    if (typeof pkg.types === "string") fallbackTargets.push(pkg.types);
    if (typeof pkg.typings === "string") fallbackTargets.push(pkg.typings);
    if (typeof pkg.module === "string") fallbackTargets.push(pkg.module);
    if (typeof pkg.main === "string") fallbackTargets.push(pkg.main);
    fallbackTargets.push("./index.d.ts", "./index.d.mts", "./index.d.cts");
  } else {
    fallbackTargets.push(subpath);
  }
  return tryTargetList(fallbackTargets);
}

/** Generically resolve a bare npm package specifier (e.g. `"example-pkg"`, `"@scope/pkg/sub"`)
 *  to its installed TypeScript `.d.ts` declaration file via `node_modules` and `@types/*`. */
export function resolvePackageDtsFile(
  searchDirs: readonly string[],
  spec: string,
): ResolvedPackageDts | undefined {
  const parsed = parseBarePackageSpecifier(spec);
  if (!parsed) return undefined;
  const { pkgName, subpath } = parsed;
  const typesPkgName = pkgName.startsWith("@")
    ? `@types/${pkgName.slice(1).replace("/", "__")}`
    : `@types/${pkgName}`;

  const visitedDirs = new Set<string>();
  const tryPkgName = (targetPkg: string): ResolvedPackageDts | undefined => {
    for (const startDir of searchDirs) {
      if (!startDir) continue;
      let dir = resolve(startDir);
      for (;;) {
        const key = `${targetPkg}|${dir}`;
        if (!visitedDirs.has(key)) {
          visitedDirs.add(key);
          const pkgRoot = join(dir, "node_modules", targetPkg);
          const hit = tryResolveDtsInPackageDir(pkgRoot, subpath);
          if (hit) return hit;
        }
        const parent = dirname(dir);
        if (parent === dir) break;
        dir = parent;
      }
    }
    return undefined;
  };

  const direct = tryPkgName(pkgName);
  if (direct) return direct;
  const fromAtTypes = tryPkgName(typesPkgName);
  if (fromAtTypes) {
    // Also attach the runtime package's own version if installed alongside @types/*.
    for (const startDir of searchDirs) {
      if (!startDir) continue;
      let dir = resolve(startDir);
      for (;;) {
        const runtimePkgText = readDiskTsFile(join(dir, "node_modules", pkgName, "package.json"));
        if (runtimePkgText !== null) {
          try {
            const rpkg = JSON.parse(runtimePkgText) as Record<string, unknown>;
            const ver = typeof rpkg.version === "string" ? rpkg.version : fromAtTypes.pkgVersion;
            return { ...fromAtTypes, pkgName, pkgVersion: `${ver}+types:${fromAtTypes.pkgVersion}` };
          } catch {
            // keep @types metadata
          }
        }
        const parent = dirname(dir);
        if (parent === dir) break;
        dir = parent;
      }
    }
  }
  return fromAtTypes;
}

export class CrossFileTypeLoader {
  private readonly cache = new Map<string, ModuleTypeEnv>();
  private readonly pkgMetaByFile = new Map<string, ResolvedPackageDts>();
  private readonly diskBackedDirs = new Set<string>();

  private readonly rootDir?: string;

  constructor(
    private readonly fallbackDirs: readonly string[],
    private readonly readFile: VirtualFileReader = readDiskTsFile,
    opts?: { rootDir?: string },
  ) {
    this.rootDir = opts?.rootDir;
  }

  loadModule(fromDir: string, spec: string): ModuleTypeEnv | undefined {
    const dirs = fromDir ? [fromDir, ...this.fallbackDirs] : this.fallbackDirs;
    const hit = resolveTsModuleFile(dirs, spec, this.readFile, { allowDeclFiles: true, rootDir: this.rootDir });
    if (hit) {
      const cached = this.cache.get(hit.filePath);
      if (cached) return cached;
      const sf = ts.createSourceFile(hit.filePath, hit.text, ts.ScriptTarget.Latest, true);
      const env = collectModuleTypes(sf, dirname(hit.filePath));
      this.cache.set(hit.filePath, env);
      return env;
    }
    // For relative imports inside a disk-loaded package `.d.ts` file (e.g. `node_modules`),
    // read directly from disk since virtual git-ref readers do not include `node_modules`.
    const absFrom = fromDir ? resolve(fromDir) : "";
    if (isRelativeSpecifier(spec) && absFrom && (this.diskBackedDirs.has(absFrom) || absFrom.includes(`${sep}node_modules${sep}`))) {
      const diskHit = resolveTsModuleFile([absFrom], spec, readDiskTsFile, { allowDeclFiles: true });
      if (diskHit) {
        this.diskBackedDirs.add(dirname(resolve(diskHit.filePath)));
        const cached = this.cache.get(diskHit.filePath);
        if (cached) return cached;
        const sf = ts.createSourceFile(diskHit.filePath, diskHit.text, ts.ScriptTarget.Latest, true);
        const env = collectModuleTypes(sf, dirname(diskHit.filePath));
        this.cache.set(diskHit.filePath, env);
        return env;
      }
    }
    const pkgHit = resolvePackageDtsFile(dirs, spec);
    if (!pkgHit) return undefined;
    this.pkgMetaByFile.set(pkgHit.filePath, pkgHit);
    this.diskBackedDirs.add(dirname(resolve(pkgHit.filePath)));
    const cached = this.cache.get(pkgHit.filePath);
    if (cached) return cached;
    const sf = ts.createSourceFile(pkgHit.filePath, pkgHit.text, ts.ScriptTarget.Latest, true);
    const env = collectModuleTypes(sf, dirname(pkgHit.filePath));
    this.cache.set(pkgHit.filePath, env);
    return env;
  }

  getPackageMeta(filePath: string): ResolvedPackageDts | undefined {
    return this.pkgMetaByFile.get(resolve(filePath));
  }

  /** Load a sibling declaration file (`.d.ts`/`.d.mts`/`.d.cts`) for a `.ts`
   *  source file, used as a type-annotation fallback when a verified-pure getter
   *  omits its explicit return type in `.ts`. */
  loadSiblingDeclModule(tsFilePath: string): ModuleTypeEnv | undefined {
    const abs = resolve(tsFilePath);
    if (isDeclFile(abs)) return undefined;
    const stem = abs.replace(/\.[cm]?tsx?$/i, "");
    for (const cand of [`${stem}.d.ts`, `${stem}.d.mts`, `${stem}.d.cts`]) {
      const cached = this.cache.get(cand);
      if (cached) return cached;
      const text = this.readFile(cand);
      if (text !== null) {
        const sf = ts.createSourceFile(cand, text, ts.ScriptTarget.Latest, true);
        const env = collectModuleTypes(sf, dirname(cand));
        this.cache.set(cand, env);
        return env;
      }
    }
    return undefined;
  }
}

/** Resolve a top-level immutable `const` or unmodified `let` declaration
 *  (initializer + optional explicit type annotation) across file/import/re-export chains. */
export function resolveConstDeclCrossFile(
  env: ModuleTypeEnv,
  name: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): { init: ts.Expression; typeNode?: ts.TypeNode; env: ModuleTypeEnv } | undefined {
  const key = `${env.sf.fileName}:cdecl:${name}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  const direct = env.constInits.get(name);
  if (direct) return { init: direct, typeNode: env.varDecls.get(name)?.type, env };

  const aliased = env.localExports.get(name);
  if (aliased && env.constInits.has(aliased)) {
    return { init: env.constInits.get(aliased)!, typeNode: env.varDecls.get(aliased)?.type, env };
  }

  const reexp = env.reexports.get(name);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveConstDeclCrossFile(next, reexp.exportedName, loader, visited);
  }

  const imp = env.importedFrom.get(name);
  if (imp) {
    const next = loader.loadModule(env.dir, imp.spec);
    if (next) return resolveConstDeclCrossFile(next, imp.exportedName, loader, visited);
  }

  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveConstDeclCrossFile(next, name, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

/** Resolve a top-level `const` initializer across file/import/re-export chains
 *  (e.g. `type Mode = typeof MODE_CHOICES[number]` where `MODE_CHOICES` is imported). */
export function resolveConstInitCrossFile(
  env: ModuleTypeEnv,
  name: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): { init: ts.Expression; env: ModuleTypeEnv } | undefined {
  const hit = resolveConstDeclCrossFile(env, name, loader, visited);
  return hit ? { init: hit.init, env: hit.env } : undefined;
}

export interface TypeArgSubstEntry {
  node: ts.TypeNode;
  env: ModuleTypeEnv;
  subst?: TypeArgSubst;
}

export type TypeArgSubst = Map<string, TypeArgSubstEntry>;

/** True iff `root` contains a type reference whose root identifier is in `names`. */
export function typeNodeRefsAny(root: ts.TypeNode, names: ReadonlySet<string>): boolean {
  if (names.size === 0) return false;
  let found = false;
  const scan = (n: ts.Node): void => {
    if (found) return;
    if (ts.isTypeReferenceNode(n)) {
      let base: ts.EntityName = n.typeName;
      while (ts.isQualifiedName(base)) base = base.left;
      if (names.has(base.text)) {
        found = true;
        return;
      }
    }
    ts.forEachChild(n, scan);
  };
  scan(root);
  return found;
}

/** Build a type-parameter substitution map for instantiating a generic declaration
 *  with optional explicit `typeArgs` and parameter defaults. */
export function buildTypeArgSubst(
  tps: readonly ts.TypeParameterDeclaration[] | undefined,
  typeArgs: readonly ts.TypeNode[] | undefined,
  callEnv: ModuleTypeEnv,
  declEnv: ModuleTypeEnv,
  callSubst?: TypeArgSubst,
): TypeArgSubst {
  const subst: TypeArgSubst = new Map();
  if (!tps) return subst;
  for (let i = 0; i < tps.length; i++) {
    const tp = tps[i]!;
    const arg = typeArgs?.[i];
    if (arg) {
      subst.set(tp.name.text, { node: arg, env: callEnv, subst: callSubst });
    } else if (tp.default) {
      subst.set(tp.name.text, { node: tp.default, env: declEnv, subst: subst.size > 0 ? new Map(subst) : undefined });
    }
  }
  return subst;
}

/** Unwrap parens and top-level type-parameter substitutions (`S` -> `Arg`) while
 *  preserving any remaining substitution environment for compound types. */
export function unwrapSubstTypeNode(
  node: ts.TypeNode,
  env: ModuleTypeEnv,
  subst?: TypeArgSubst,
): { node: ts.TypeNode; env: ModuleTypeEnv; subst?: TypeArgSubst } {
  let curNode = node;
  let curEnv = env;
  let curSubst = subst;
  for (let depth = 0; depth < 16; depth++) {
    while (ts.isParenthesizedTypeNode(curNode)) curNode = curNode.type;
    if (
      curSubst &&
      curSubst.size > 0 &&
      ts.isTypeReferenceNode(curNode) &&
      ts.isIdentifier(curNode.typeName) &&
      !curNode.typeArguments?.length
    ) {
      const hit = curSubst.get(curNode.typeName.text);
      if (hit) {
        curNode = hit.node;
        curEnv = hit.env;
        curSubst = hit.subst;
        continue;
      }
    }
    break;
  }
  return { node: curNode, env: curEnv, subst: curSubst };
}

export type ResolvedValueDecl =
  | { kind: "function"; decls: ts.FunctionDeclaration[]; env: ModuleTypeEnv }
  | { kind: "var"; decl: ts.VariableDeclaration; env: ModuleTypeEnv }
  | { kind: "defaultExpr"; expr: ts.Expression; env: ModuleTypeEnv };

/** Resolve a value binding (`function`, `const`/`let`/`var`, or `export default`)
 *  across imports, local aliases, named re-exports, and `export *` barrels. */
export function resolveValueDeclCrossFile(
  env: ModuleTypeEnv,
  name: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): ResolvedValueDecl | undefined {
  const key = `${env.sf.fileName}:val:${name}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  if (name === "default" && env.exportEquals) {
    const impEq = env.importedFrom.get(env.exportEquals);
    if (impEq) {
      const next = loader.loadModule(env.dir, impEq.spec);
      if (next) return resolveValueDeclCrossFile(next, impEq.exportedName, loader, visited);
    }
    const eqHit = resolveValueDeclCrossFile(env, env.exportEquals, loader, visited);
    if (eqHit) return eqHit;
  }

  const fns = env.functions.get(name);
  if (fns && fns.length > 0) return { kind: "function", decls: fns, env };

  const vd = env.varDecls.get(name);
  if (vd) return { kind: "var", decl: vd, env };

  if (name === "default" && env.defaultExportExpr) {
    return { kind: "defaultExpr", expr: env.defaultExportExpr, env };
  }

  const aliased = env.localExports.get(name);
  if (aliased && aliased !== name) {
    const hit = resolveValueDeclCrossFile(env, aliased, loader, visited);
    if (hit) return hit;
  }

  const reexp = env.reexports.get(name);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveValueDeclCrossFile(next, reexp.exportedName, loader, visited);
  }

  const imp = env.importedFrom.get(name);
  if (imp) {
    const next = loader.loadModule(env.dir, imp.spec);
    if (next) return resolveValueDeclCrossFile(next, imp.exportedName, loader, visited);
  }

  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveValueDeclCrossFile(next, name, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

/** Resolve a qualified value `ns.member` across namespace imports (`import * as ns`),
 *  `namespace ns { ... }` declarations, and namespace re-exports (`export * as ns`). */
export function resolveQualifiedValueDeclCrossFile(
  env: ModuleTypeEnv,
  nsName: string,
  memberName: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): ResolvedValueDecl | undefined {
  const key = `${env.sf.fileName}:qval:${nsName}.${memberName}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  const nsSpec = env.namespaceImports.get(nsName);
  if (nsSpec) {
    const target = loader.loadModule(env.dir, nsSpec);
    if (target) return resolveValueDeclCrossFile(target, memberName, loader, visited);
  }

  const nsReexp = env.namespaceReexports.get(nsName);
  if (nsReexp) {
    const target = loader.loadModule(env.dir, nsReexp);
    if (target) return resolveValueDeclCrossFile(target, memberName, loader, visited);
  }

  const localNs = env.namespaces.get(nsName);
  if (localNs && localNs.length > 0) {
    const fns: ts.FunctionDeclaration[] = [];
    for (const ns of localNs) {
      if (!ns.body || !ts.isModuleBlock(ns.body)) continue;
      for (const stmt of ns.body.statements) {
        if (ts.isFunctionDeclaration(stmt) && stmt.name?.text === memberName) {
          fns.push(stmt);
        } else if (ts.isVariableStatement(stmt)) {
          for (const d of stmt.declarationList.declarations) {
            if (ts.isIdentifier(d.name) && d.name.text === memberName) {
              return { kind: "var", decl: d, env };
            }
          }
        }
      }
    }
    if (fns.length > 0) return { kind: "function", decls: fns, env };
  }

  const imp = env.importedFrom.get(nsName);
  if (imp) {
    const next = loader.loadModule(env.dir, imp.spec);
    if (next) return resolveQualifiedValueDeclCrossFile(next, imp.exportedName, memberName, loader, visited);
  }

  const reexp = env.reexports.get(nsName);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveQualifiedValueDeclCrossFile(next, reexp.exportedName, memberName, loader, visited);
  }

  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveQualifiedValueDeclCrossFile(next, nsName, memberName, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

export interface ResolvedReturnType {
  node: ts.TypeNode;
  env: ModuleTypeEnv;
  subst?: TypeArgSubst;
}

type ResolvedCallableTypeDecl =
  | { kind: "genericAlias"; node: ts.TypeAliasDeclaration; env: ModuleTypeEnv }
  | { kind: "alias"; node: ts.TypeNode; env: ModuleTypeEnv }
  | { kind: "interface"; node: ts.InterfaceDeclaration; env: ModuleTypeEnv };

function resolveTypeDeclForReturnType(
  env: ModuleTypeEnv,
  name: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): ResolvedCallableTypeDecl | undefined {
  const key = `${env.sf.fileName}:rtdecl:${name}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  // Prefer generic declarations over `typeAliases`/`interfaces` so aliases whose type
  // parameters all have defaults (e.g. `type Reducer<S = any, A = AnyAction> = ...`)
  // retain their `typeParameters` for explicit instantiation (`Reducer<MyState>`).
  const genAlias = env.genericTypeAliases.get(name);
  if (genAlias) return { kind: "genericAlias", node: genAlias, env };
  const alias = env.typeAliases.get(name);
  if (alias) return { kind: "alias", node: alias, env };
  const genIface = env.genericInterfaces.get(name);
  if (genIface) return { kind: "interface", node: genIface, env };
  const iface = env.interfaces.get(name);
  if (iface) return { kind: "interface", node: iface, env };

  const localAlias = env.localExports.get(name);
  if (localAlias && localAlias !== name) {
    const hit = resolveTypeDeclForReturnType(env, localAlias, loader, visited);
    if (hit) return hit;
  }
  const reexp = env.reexports.get(name);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveTypeDeclForReturnType(next, reexp.exportedName, loader, visited);
  }
  const imp = env.importedFrom.get(name);
  if (imp) {
    const next = loader.loadModule(env.dir, imp.spec);
    if (next) return resolveTypeDeclForReturnType(next, imp.exportedName, loader, visited);
  }
  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveTypeDeclForReturnType(next, name, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

/** Soundly resolve the argument `T` of TypeScript's `ReturnType<T>` to its return
 *  `ts.TypeNode`, owning `ModuleTypeEnv`, and any active generic type-argument
 *  substitution. Supports function types, call-signature object/interface types,
 *  `typeof fn` (local, imported, re-exported, namespace-qualified, annotated `const`,
 *  arrow/function expressions with explicit return types, and overloaded functions),
 *  generic/non-generic type aliases (including `.d.ts` re-exports like `Reducer<S>`),
 *  and nested `ReturnType<ReturnType<...>>`. Returns `undefined` when `T` is unresolvable
 *  or returns an unbound function-level type parameter so callers fail closed / fall back. */
export function resolveReturnTypeNode(
  argNode: ts.TypeNode,
  env: ModuleTypeEnv,
  loader: CrossFileTypeLoader,
  seen = new Set<string>(),
  subst?: TypeArgSubst,
): ResolvedReturnType | undefined {
  let cur = argNode;
  while (ts.isParenthesizedTypeNode(cur)) cur = cur.type;
  if (ts.isTypeOperatorNode(cur) && cur.operator === ts.SyntaxKind.ReadonlyKeyword) {
    return resolveReturnTypeNode(cur.type, env, loader, seen, subst);
  }

  const filterShadowedSubst = (
    ownTpNames: ReadonlySet<string>,
    s: TypeArgSubst | undefined,
  ): TypeArgSubst | undefined => {
    if (!s || s.size === 0 || ownTpNames.size === 0) return s;
    let shadowed = false;
    for (const k of ownTpNames) {
      if (s.has(k)) {
        shadowed = true;
        break;
      }
    }
    if (!shadowed) return s;
    const out: TypeArgSubst = new Map();
    for (const [k, v] of s) {
      if (!ownTpNames.has(k)) out.set(k, v);
    }
    return out.size > 0 ? out : undefined;
  };

  const extractCallSigReturn = (
    members: readonly ts.TypeElement[],
    memberEnv: ModuleTypeEnv,
    memberSubst: TypeArgSubst | undefined,
  ): ResolvedReturnType | undefined => {
    const callSigs = members.filter((m): m is ts.CallSignatureDeclaration => ts.isCallSignatureDeclaration(m));
    if (callSigs.length === 0) return undefined;
    // Match TypeScript's conditional-type inference: `ReturnType` on overloaded call
    // signatures infers from the last call signature.
    const sig = callSigs[callSigs.length - 1]!;
    if (!sig.type) return undefined;
    const ownTps = new Set((sig.typeParameters ?? []).map((tp) => tp.name.text));
    if (ownTps.size > 0 && typeNodeRefsAny(sig.type, ownTps)) return undefined;
    return unwrapSubstTypeNode(sig.type, memberEnv, filterShadowedSubst(ownTps, memberSubst));
  };

  const resolveFromInitExpr = (
    rawInit: ts.Expression,
    initEnv: ModuleTypeEnv,
    nextSeen: Set<string>,
  ): ResolvedReturnType | undefined => {
    let init = rawInit;
    for (;;) {
      if (ts.isParenthesizedExpression(init) || ts.isNonNullExpression(init)) {
        init = init.expression;
        continue;
      }
      if (ts.isSatisfiesExpression(init)) {
        init = init.expression;
        continue;
      }
      if (
        (ts.isAsExpression(init) || ts.isTypeAssertionExpression(init)) &&
        ts.isTypeReferenceNode(init.type) &&
        ts.isIdentifier(init.type.typeName) &&
        init.type.typeName.text === "const"
      ) {
        init = init.expression;
        continue;
      }
      break;
    }
    if (ts.isAsExpression(init) || ts.isTypeAssertionExpression(init)) {
      return resolveReturnTypeNode(init.type, initEnv, loader, nextSeen);
    }
    if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) {
      if (!init.type) return undefined;
      const ownTps = new Set((init.typeParameters ?? []).map((tp) => tp.name.text));
      if (ownTps.size > 0 && typeNodeRefsAny(init.type, ownTps)) return undefined;
      return { node: init.type, env: initEnv };
    }
    if (ts.isIdentifier(init)) {
      return resolveReturnTypeNode(ts.factory.createTypeQueryNode(init), initEnv, loader, nextSeen);
    }
    return undefined;
  };

  if (ts.isFunctionTypeNode(cur)) {
    const ownTps = new Set((cur.typeParameters ?? []).map((tp) => tp.name.text));
    if (ownTps.size > 0 && typeNodeRefsAny(cur.type, ownTps)) return undefined;
    return unwrapSubstTypeNode(cur.type, env, filterShadowedSubst(ownTps, subst));
  }

  if (ts.isTypeLiteralNode(cur)) {
    return extractCallSigReturn(cur.members, env, subst);
  }

  if (ts.isIntersectionTypeNode(cur)) {
    const hits: ResolvedReturnType[] = [];
    for (const arm of cur.types) {
      const h = resolveReturnTypeNode(arm, env, loader, seen, subst);
      if (h) hits.push(h);
    }
    if (hits.length === 1) return hits[0]!;
    return undefined;
  }

  if (ts.isTypeQueryNode(cur)) {
    let resolved: ResolvedValueDecl | undefined;
    let qLabel = "";
    if (ts.isIdentifier(cur.exprName)) {
      qLabel = cur.exprName.text;
      resolved = resolveValueDeclCrossFile(env, qLabel, loader);
    } else if (ts.isQualifiedName(cur.exprName) && ts.isIdentifier(cur.exprName.left)) {
      qLabel = `${cur.exprName.left.text}.${cur.exprName.right.text}`;
      resolved = resolveQualifiedValueDeclCrossFile(env, cur.exprName.left.text, cur.exprName.right.text, loader);
    }
    if (!resolved) return undefined;
    const vKey = `val:${resolved.env.sf.fileName}:${qLabel}`;
    if (seen.has(vKey)) return undefined;
    const nextSeen = new Set(seen);
    nextSeen.add(vKey);

    if (resolved.kind === "function") {
      const overloadSigs = resolved.decls.filter((d) => !d.body);
      const target =
        overloadSigs.length > 0
          ? overloadSigs[overloadSigs.length - 1]!
          : resolved.decls[resolved.decls.length - 1]!;
      if (!target.type) return undefined;
      const ownTps = new Set((target.typeParameters ?? []).map((tp) => tp.name.text));
      if (ownTps.size > 0 && typeNodeRefsAny(target.type, ownTps)) return undefined;
      return { node: target.type, env: resolved.env };
    }
    if (resolved.kind === "var") {
      if (resolved.decl.type) {
        return resolveReturnTypeNode(resolved.decl.type, resolved.env, loader, nextSeen);
      }
      if (resolved.decl.initializer) {
        return resolveFromInitExpr(resolved.decl.initializer, resolved.env, nextSeen);
      }
      return undefined;
    }
    return resolveFromInitExpr(resolved.expr, resolved.env, nextSeen);
  }

  const resolveInterfaceCallSig = (
    iface: ts.InterfaceDeclaration,
    ifaceEnv: ModuleTypeEnv,
    typeArgs: readonly ts.TypeNode[] | undefined,
    callEnv: ModuleTypeEnv,
    callSubst: TypeArgSubst | undefined,
    nextSeen: Set<string>,
  ): ResolvedReturnType | undefined => {
    const nextSubst = iface.typeParameters?.length
      ? buildTypeArgSubst(iface.typeParameters, typeArgs, callEnv, ifaceEnv, callSubst)
      : undefined;
    const direct = extractCallSigReturn(iface.members, ifaceEnv, nextSubst);
    if (direct) return direct;
    for (const hc of iface.heritageClauses ?? []) {
      if (hc.token !== ts.SyntaxKind.ExtendsKeyword) continue;
      for (const ht of hc.types) {
        if (ts.isIdentifier(ht.expression)) {
          const baseRef = ts.factory.createTypeReferenceNode(ht.expression, ht.typeArguments);
          const hit = resolveReturnTypeNode(baseRef, ifaceEnv, loader, nextSeen, nextSubst);
          if (hit) return hit;
        }
      }
    }
    return undefined;
  };

  if (ts.isTypeReferenceNode(cur) && ts.isQualifiedName(cur.typeName) && ts.isIdentifier(cur.typeName.left)) {
    const nsName = cur.typeName.left.text;
    const memberName = cur.typeName.right.text;
    const key = `qtype:${env.sf.fileName}:${nsName}.${memberName}`;
    if (seen.has(key)) return undefined;
    const nextSeen = new Set(seen);
    nextSeen.add(key);
    const member = resolveNamespaceMemberTypeCrossFile(env, nsName, memberName, loader);
    if (!member) return undefined;
    if (member.kind === "typeAlias") {
      if (member.typeParams?.length) {
        const nextSubst = buildTypeArgSubst(member.typeParams, cur.typeArguments, env, member.env, subst);
        return resolveReturnTypeNode(member.node, member.env, loader, nextSeen, nextSubst);
      }
      if (!cur.typeArguments?.length) {
        return resolveReturnTypeNode(member.node, member.env, loader, nextSeen);
      }
    } else if (member.kind === "interface") {
      return resolveInterfaceCallSig(member.node, member.env, cur.typeArguments, env, subst, nextSeen);
    }
    return undefined;
  }

  if (ts.isTypeReferenceNode(cur) && ts.isIdentifier(cur.typeName)) {
    const refName = cur.typeName.text;
    if (subst?.has(refName) && !cur.typeArguments?.length) {
      const hit = subst.get(refName)!;
      return resolveReturnTypeNode(hit.node, hit.env, loader, seen, hit.subst);
    }
    if (refName === "Readonly" && cur.typeArguments?.length === 1) {
      return resolveReturnTypeNode(cur.typeArguments[0]!, env, loader, seen, subst);
    }
    if (refName === "NonNullable" && cur.typeArguments?.length === 1) {
      const innerArg = cur.typeArguments[0]!;
      if (ts.isUnionTypeNode(innerArg)) {
        const nonNullish = innerArg.types.filter(
          (m) =>
            m.kind !== ts.SyntaxKind.NullKeyword &&
            m.kind !== ts.SyntaxKind.UndefinedKeyword &&
            !(ts.isLiteralTypeNode(m) && m.literal.kind === ts.SyntaxKind.NullKeyword),
        );
        if (nonNullish.length === 1) return resolveReturnTypeNode(nonNullish[0]!, env, loader, seen, subst);
      }
      return resolveReturnTypeNode(innerArg, env, loader, seen, subst);
    }
    if (refName === "ReturnType" && cur.typeArguments?.length === 1) {
      const inner = resolveReturnTypeNode(cur.typeArguments[0]!, env, loader, seen, subst);
      if (!inner) return undefined;
      return resolveReturnTypeNode(inner.node, inner.env, loader, seen, inner.subst);
    }

    const tKey = `type:${env.sf.fileName}:${refName}`;
    if (seen.has(tKey)) return undefined;
    const nextSeen = new Set(seen);
    nextSeen.add(tKey);

    const decl = resolveTypeDeclForReturnType(env, refName, loader);
    if (!decl) return undefined;
    if (decl.kind === "genericAlias") {
      const nextSubst = buildTypeArgSubst(decl.node.typeParameters, cur.typeArguments, env, decl.env, subst);
      return resolveReturnTypeNode(decl.node.type, decl.env, loader, nextSeen, nextSubst);
    }
    if (decl.kind === "alias" && !cur.typeArguments?.length) {
      return resolveReturnTypeNode(decl.node, decl.env, loader, nextSeen);
    }
    if (decl.kind === "interface") {
      return resolveInterfaceCallSig(decl.node, decl.env, cur.typeArguments, env, subst, nextSeen);
    }
  }

  return undefined;
}

type ResolvedDtsExportBody =
  | { kind: "function"; decls: ts.FunctionDeclaration[]; env: ModuleTypeEnv }
  | { kind: "interface"; node: ts.InterfaceDeclaration; env: ModuleTypeEnv }
  | { kind: "typeAlias"; node: ts.TypeNode; env: ModuleTypeEnv }
  | { kind: "class"; node: ts.ClassDeclaration; env: ModuleTypeEnv }
  | { kind: "const"; init: ts.Expression; env: ModuleTypeEnv }
  | { kind: "namespace"; decls: ts.ModuleDeclaration[]; env: ModuleTypeEnv };

export type ResolvedDtsExport = ResolvedDtsExportBody & {
  pkgName: string;
  pkgVersion: string;
  contentHash: string;
};

/** Generically resolve a named (or `"default"`) export from an installed npm package's
 *  `.d.ts` declarations, following local aliases, re-exports, `export *`, and `export =`.
 *  Returns a deterministic content hash over package version + declaration/entry content. */
export function resolvePackageDtsExport(
  loader: CrossFileTypeLoader,
  fromDir: string,
  spec: string,
  exportName: string,
): ResolvedDtsExport | undefined {
  const entryEnv = loader.loadModule(fromDir, spec);
  if (!entryEnv) return undefined;
  const meta = loader.getPackageMeta(entryEnv.sf.fileName);
  if (!meta) return undefined;

  const visited = new Set<string>();
  const resolveInEnv = (
    env: ModuleTypeEnv,
    name: string,
  ): ResolvedDtsExportBody | undefined => {
    const key = `${env.sf.fileName}:${name}`;
    if (visited.has(key)) return undefined;
    visited.add(key);

    if (name === "default" && env.exportEquals) {
      const imp = env.importedFrom.get(env.exportEquals);
      if (imp) {
        const next = loader.loadModule(env.dir, imp.spec);
        if (next) return resolveInEnv(next, imp.exportedName);
      }
      const hit = resolveInEnv(env, env.exportEquals);
      if (hit) return hit;
    }

    const fnDecls = env.functions.get(name);
    if (fnDecls && fnDecls.length > 0) return { kind: "function", decls: fnDecls, env };

    const iface = env.interfaces.get(name);
    if (iface) return { kind: "interface", node: iface, env };

    const alias = env.typeAliases.get(name);
    if (alias) return { kind: "typeAlias", node: alias, env };

    const cls = env.classes.get(name);
    if (cls) return { kind: "class", node: cls, env };

    const init = env.constInits.get(name);
    if (init) return { kind: "const", init, env };

    const ns = env.namespaces.get(name);
    if (ns && ns.length > 0) return { kind: "namespace", decls: ns, env };

    const reexp = env.reexports.get(name);
    if (reexp) {
      const next = loader.loadModule(env.dir, reexp.spec);
      if (next) return resolveInEnv(next, reexp.exportedName);
    }

    const localAlias = env.localExports.get(name);
    if (localAlias) {
      const imp = env.importedFrom.get(localAlias);
      if (imp) {
        const next = loader.loadModule(env.dir, imp.spec);
        if (next) return resolveInEnv(next, imp.exportedName);
      }
      if (localAlias !== name) {
        const hit = resolveInEnv(env, localAlias);
        if (hit) return hit;
      }
    }

    for (const starSpec of env.starReexports) {
      const next = loader.loadModule(env.dir, starSpec);
      if (!next) continue;
      const hit = resolveInEnv(next, name);
      if (hit) return hit;
    }
    return undefined;
  };

  const found = resolveInEnv(entryEnv, exportName);
  if (!found) return undefined;

  const hash = createHash("sha256");
  hash.update(`pkg:${meta.pkgName}@${meta.pkgVersion}\0export:${exportName}\0`);
  hash.update(`entry:${meta.text.replace(/\r\n/g, "\n")}\0`);
  if (found.env.sf.fileName !== entryEnv.sf.fileName) {
    hash.update(`decl:${found.env.sf.getFullText().replace(/\r\n/g, "\n")}\0`);
  }
  if (meta.runtimeEntryPath) {
    const runtimeText = readDiskTsFile(meta.runtimeEntryPath);
    if (runtimeText !== null) {
      hash.update(`runtime:${runtimeText.replace(/\r\n/g, "\n")}\0`);
    }
  }
  const contentHash = hash.digest("hex").slice(0, 16);
  return {
    ...found,
    pkgName: meta.pkgName,
    pkgVersion: meta.pkgVersion,
    contentHash,
  } as ResolvedDtsExport;
}

/** Extract string-literal keys from a Pick/Omit key type (e.g. `'a' | 'b'`). */
export function extractStringKeys(node: ts.TypeNode): string[] | undefined {
  if (ts.isParenthesizedTypeNode(node)) return extractStringKeys(node.type);
  if (ts.isLiteralTypeNode(node) && ts.isStringLiteral(node.literal)) return [node.literal.text];
  if (ts.isUnionTypeNode(node)) {
    const out: string[] = [];
    for (const m of node.types) {
      const sub = extractStringKeys(m);
      if (!sub) return undefined;
      out.push(...sub);
    }
    return out;
  }
  return undefined;
}

/** Resolve an `enum` declaration across file/import/re-export chains. */
export function resolveEnumCrossFile(
  env: ModuleTypeEnv,
  name: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): { node: ts.EnumDeclaration; env: ModuleTypeEnv } | undefined {
  const key = `${env.sf.fileName}:${name}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  const direct = env.enums.get(name);
  if (direct) return { node: direct, env };

  const aliased = env.localExports.get(name);
  if (aliased && env.enums.has(aliased)) {
    return { node: env.enums.get(aliased)!, env };
  }

  const reexp = env.reexports.get(name);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveEnumCrossFile(next, reexp.exportedName, loader, visited);
  }

  const imp = env.importedFrom.get(name);
  if (imp) {
    const next = loader.loadModule(env.dir, imp.spec);
    if (next) return resolveEnumCrossFile(next, imp.exportedName, loader, visited);
  }

  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveEnumCrossFile(next, name, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

export type ResolvedNamespaceMemberType =
  | { kind: "typeAlias"; node: ts.TypeNode; typeParams?: ts.NodeArray<ts.TypeParameterDeclaration>; env: ModuleTypeEnv }
  | { kind: "interface"; node: ts.InterfaceDeclaration; env: ModuleTypeEnv }
  | { kind: "class"; node: ts.ClassDeclaration; env: ModuleTypeEnv }
  | { kind: "enum"; node: ts.EnumDeclaration; env: ModuleTypeEnv };

function resolveMemberInNamespaceDecls(
  decls: readonly ts.ModuleDeclaration[],
  memberName: string,
  env: ModuleTypeEnv,
): ResolvedNamespaceMemberType | undefined {
  for (const ns of decls) {
    if (!ns.body || !ts.isModuleBlock(ns.body)) continue;
    for (const stmt of ns.body.statements) {
      if (ts.isTypeAliasDeclaration(stmt) && stmt.name.text === memberName) {
        return { kind: "typeAlias", node: stmt.type, typeParams: stmt.typeParameters, env };
      }
      if (ts.isInterfaceDeclaration(stmt) && stmt.name.text === memberName) {
        return { kind: "interface", node: stmt, env };
      }
      if (ts.isClassDeclaration(stmt) && stmt.name?.text === memberName) {
        return { kind: "class", node: stmt, env };
      }
      if (ts.isEnumDeclaration(stmt) && stmt.name.text === memberName) {
        return { kind: "enum", node: stmt, env };
      }
    }
  }
  return undefined;
}

/** Resolve a qualified type `ns.Member` across both namespace imports
 *  (`import * as ns from "./mod"`) and TypeScript `namespace ns { ... }` blocks
 *  (local, imported, or re-exported). */
export function resolveNamespaceMemberTypeCrossFile(
  env: ModuleTypeEnv,
  nsName: string,
  memberName: string,
  loader: CrossFileTypeLoader,
  visited = new Set<string>(),
): ResolvedNamespaceMemberType | undefined {
  const key = `${env.sf.fileName}:${nsName}.${memberName}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  const nsSpec = env.namespaceImports.get(nsName);
  if (nsSpec) {
    const target = loader.loadModule(env.dir, nsSpec);
    if (!target) return undefined;
    return resolveExportedTypeInEnv(target, memberName, loader, visited);
  }

  const localNs = env.namespaces.get(nsName);
  if (localNs && localNs.length > 0) {
    const hit = resolveMemberInNamespaceDecls(localNs, memberName, env);
    if (hit) return hit;
  }

  const imp = env.importedFrom.get(nsName);
  if (imp) {
    const next = loader.loadModule(env.dir, imp.spec);
    if (next) return resolveNamespaceMemberTypeCrossFile(next, imp.exportedName, memberName, loader, visited);
  }

  const reexp = env.reexports.get(nsName);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveNamespaceMemberTypeCrossFile(next, reexp.exportedName, memberName, loader, visited);
  }

  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveNamespaceMemberTypeCrossFile(next, nsName, memberName, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

function resolveExportedTypeInEnv(
  env: ModuleTypeEnv,
  name: string,
  loader: CrossFileTypeLoader,
  visited: Set<string>,
): ResolvedNamespaceMemberType | undefined {
  const key = `${env.sf.fileName}::type:${name}`;
  if (visited.has(key)) return undefined;
  visited.add(key);

  const isExportedStmt = (stmt: ts.Statement, localName: string): boolean => {
    const hasExp = ts.canHaveModifiers(stmt) && Boolean(ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword));
    if (hasExp) return true;
    for (const [expName, orig] of env.localExports) {
      if (expName === name && orig === localName) return true;
    }
    return false;
  };

  for (const stmt of env.sf.statements) {
    if (ts.isTypeAliasDeclaration(stmt) && stmt.name.text === name && isExportedStmt(stmt, stmt.name.text)) {
      return { kind: "typeAlias", node: stmt.type, typeParams: stmt.typeParameters, env };
    }
    if (ts.isInterfaceDeclaration(stmt) && stmt.name.text === name && isExportedStmt(stmt, stmt.name.text)) {
      return { kind: "interface", node: stmt, env };
    }
    if (ts.isClassDeclaration(stmt) && stmt.name?.text === name && isExportedStmt(stmt, stmt.name.text)) {
      return { kind: "class", node: stmt, env };
    }
    if (ts.isEnumDeclaration(stmt) && stmt.name.text === name && isExportedStmt(stmt, stmt.name.text)) {
      return { kind: "enum", node: stmt, env };
    }
  }
  const localAlias = env.localExports.get(name);
  if (localAlias && localAlias !== name) {
    for (const stmt of env.sf.statements) {
      if (ts.isTypeAliasDeclaration(stmt) && stmt.name.text === localAlias) {
        return { kind: "typeAlias", node: stmt.type, typeParams: stmt.typeParameters, env };
      }
      if (ts.isInterfaceDeclaration(stmt) && stmt.name.text === localAlias) {
        return { kind: "interface", node: stmt, env };
      }
      if (ts.isClassDeclaration(stmt) && stmt.name?.text === localAlias) {
        return { kind: "class", node: stmt, env };
      }
      if (ts.isEnumDeclaration(stmt) && stmt.name.text === localAlias) {
        return { kind: "enum", node: stmt, env };
      }
    }
  }
  const reexp = env.reexports.get(name);
  if (reexp) {
    const next = loader.loadModule(env.dir, reexp.spec);
    if (next) return resolveExportedTypeInEnv(next, reexp.exportedName, loader, visited);
  }
  for (const starSpec of env.starReexports) {
    const next = loader.loadModule(env.dir, starSpec);
    if (!next) continue;
    const hit = resolveExportedTypeInEnv(next, name, loader, visited);
    if (hit) return hit;
  }
  return undefined;
}

type ResolvedLocalExportBody =
  | { kind: "function"; decls: ts.FunctionDeclaration[]; env: ModuleTypeEnv }
  | { kind: "var"; decl: ts.VariableDeclaration; env: ModuleTypeEnv }
  | { kind: "class"; node: ts.ClassDeclaration; env: ModuleTypeEnv }
  | { kind: "enum"; node: ts.EnumDeclaration; env: ModuleTypeEnv }
  | { kind: "interface"; node: ts.InterfaceDeclaration; env: ModuleTypeEnv }
  | { kind: "typeAlias"; node: ts.TypeNode; env: ModuleTypeEnv }
  | { kind: "namespace"; decls: ts.ModuleDeclaration[]; env: ModuleTypeEnv };

export type ResolvedLocalExport = ResolvedLocalExportBody & {
  filePath: string;
  contentHash: string;
};

/** Resolve an export from a local relative or tsconfig-aliased TS module (never
 *  npm `node_modules`) along with a deterministic SHA-256 `contentHash` over
 *  every file along the resolution chain. Enables sound world-threaded opaque
 *  helper fallback when a transitively imported local file contains unsupported
 *  declarations (e.g. custom `Error` subclasses or top-level runtime constructs). */
export function resolveLocalImportExport(
  loader: CrossFileTypeLoader,
  fromDir: string,
  spec: string,
  exportName: string,
): ResolvedLocalExport | undefined {
  const entryEnv = loader.loadModule(fromDir, spec);
  if (!entryEnv) return undefined;
  // Strictly for local repo modules, never npm packages.
  if (loader.getPackageMeta(entryEnv.sf.fileName)) return undefined;

  const visited = new Set<string>();
  const chainFiles: Array<{ filePath: string; text: string }> = [];
  const seenFiles = new Set<string>();
  const recordFile = (env: ModuleTypeEnv): void => {
    const abs = resolve(env.sf.fileName);
    if (seenFiles.has(abs)) return;
    seenFiles.add(abs);
    chainFiles.push({ filePath: abs, text: env.sf.getFullText() });
  };

  const hasMod = (node: ts.Node, kind: ts.SyntaxKind): boolean =>
    ts.canHaveModifiers(node) && Boolean(ts.getModifiers(node)?.some((m) => m.kind === kind));

  const findLocalDeclInEnv = (
    env: ModuleTypeEnv,
    targetName: string,
    requireExportMod: boolean,
  ): ResolvedLocalExportBody | undefined => {
    const fnDecls: ts.FunctionDeclaration[] = [];
    const nsDecls: ts.ModuleDeclaration[] = [];
    let foundVar: ts.VariableDeclaration | undefined;
    let foundClass: ts.ClassDeclaration | undefined;
    let foundEnum: ts.EnumDeclaration | undefined;
    let foundIface: ts.InterfaceDeclaration | undefined;
    let foundAlias: ts.TypeNode | undefined;

    for (const stmt of env.sf.statements) {
      const isExp = hasMod(stmt, ts.SyntaxKind.ExportKeyword);
      const isDef = hasMod(stmt, ts.SyntaxKind.DefaultKeyword);
      const matchesName = (declName: string): boolean => {
        if (requireExportMod) {
          if (targetName === "default") return isExp && isDef;
          return isExp && declName === targetName;
        }
        return declName === targetName;
      };

      if (ts.isFunctionDeclaration(stmt)) {
        if ((stmt.name && matchesName(stmt.name.text)) || (requireExportMod && targetName === "default" && isExp && isDef)) {
          fnDecls.push(stmt);
        }
      } else if (ts.isVariableStatement(stmt)) {
        if (!requireExportMod || isExp) {
          for (const d of stmt.declarationList.declarations) {
            if (ts.isIdentifier(d.name) && d.name.text === targetName && !foundVar) {
              foundVar = d;
            }
          }
        }
      } else if (ts.isClassDeclaration(stmt)) {
        if ((stmt.name && matchesName(stmt.name.text)) || (requireExportMod && targetName === "default" && isExp && isDef)) {
          if (!foundClass) foundClass = stmt;
        }
      } else if (ts.isEnumDeclaration(stmt)) {
        if (matchesName(stmt.name.text) && !foundEnum) foundEnum = stmt;
      } else if (ts.isInterfaceDeclaration(stmt)) {
        if (matchesName(stmt.name.text) && !foundIface) foundIface = stmt;
      } else if (ts.isTypeAliasDeclaration(stmt)) {
        if (matchesName(stmt.name.text) && !foundAlias) foundAlias = stmt.type;
      } else if (ts.isModuleDeclaration(stmt) && ts.isIdentifier(stmt.name)) {
        if (matchesName(stmt.name.text)) nsDecls.push(stmt);
      }
    }

    if (fnDecls.length > 0) return { kind: "function", decls: fnDecls, env };
    if (foundVar) return { kind: "var", decl: foundVar, env };
    if (foundClass) return { kind: "class", node: foundClass, env };
    if (foundEnum) return { kind: "enum", node: foundEnum, env };
    if (foundIface) return { kind: "interface", node: foundIface, env };
    if (foundAlias) return { kind: "typeAlias", node: foundAlias, env };
    if (nsDecls.length > 0) return { kind: "namespace", decls: nsDecls, env };
    return undefined;
  };

  const resolveInEnv = (env: ModuleTypeEnv, name: string): ResolvedLocalExportBody | undefined => {
    const key = `${env.sf.fileName}:${name}`;
    if (visited.has(key)) return undefined;
    visited.add(key);
    recordFile(env);

    if (name === "default" && env.exportEquals) {
      const imp = env.importedFrom.get(env.exportEquals);
      if (imp) {
        const next = loader.loadModule(env.dir, imp.spec);
        if (next && !loader.getPackageMeta(next.sf.fileName)) return resolveInEnv(next, imp.exportedName);
      }
      const direct = findLocalDeclInEnv(env, env.exportEquals, false);
      if (direct) return direct;
    }

    // 1. Explicitly `export`-modified local declarations (never let private locals shadow re-exports).
    const directExport = findLocalDeclInEnv(env, name, true);
    if (directExport) return directExport;

    // 2. Local `export { local as name }` or `export default local`.
    const localAlias = env.localExports.get(name);
    if (localAlias) {
      const imp = env.importedFrom.get(localAlias);
      if (imp) {
        const next = loader.loadModule(env.dir, imp.spec);
        if (next && !loader.getPackageMeta(next.sf.fileName)) return resolveInEnv(next, imp.exportedName);
      }
      const directAliased = findLocalDeclInEnv(env, localAlias, false);
      if (directAliased) return directAliased;
    }

    // 3. Named re-exports (`export { a as name } from "./mod"`).
    const reexp = env.reexports.get(name);
    if (reexp) {
      const next = loader.loadModule(env.dir, reexp.spec);
      if (next && !loader.getPackageMeta(next.sf.fileName)) return resolveInEnv(next, reexp.exportedName);
    }

    // 4. Star re-exports (`export * from "./mod"`).
    for (const starSpec of env.starReexports) {
      const next = loader.loadModule(env.dir, starSpec);
      if (!next || loader.getPackageMeta(next.sf.fileName)) continue;
      const hit = resolveInEnv(next, name);
      if (hit) return hit;
    }
    return undefined;
  };

  const found = resolveInEnv(entryEnv, exportName);
  if (!found) return undefined;

  // Transitively collect all reachable local non-type-only imported/re-exported modules
  // from every file in the resolution chain so any edit in a transitive local dependency
  // produces a distinct `contentHash` between `before` and `after` git revisions.
  const depQueue: ModuleTypeEnv[] = [entryEnv, found.env];
  const depVisited = new Set<string>();
  const allDepFiles: Array<{ filePath: string; text: string }> = [];
  while (depQueue.length > 0) {
    const cur = depQueue.pop()!;
    const abs = resolve(cur.sf.fileName);
    if (depVisited.has(abs)) continue;
    depVisited.add(abs);
    allDepFiles.push({ filePath: abs, text: cur.sf.getFullText() });
    for (const stmt of cur.sf.statements) {
      let depSpec: string | undefined;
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
        depSpec = stmt.moduleSpecifier.text;
      } else if (
        ts.isImportEqualsDeclaration(stmt) &&
        ts.isExternalModuleReference(stmt.moduleReference) &&
        ts.isStringLiteral(stmt.moduleReference.expression)
      ) {
        depSpec = stmt.moduleReference.expression.text;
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
        depSpec = stmt.moduleSpecifier.text;
      }
      if (!depSpec) continue;
      const next = loader.loadModule(cur.dir, depSpec);
      if (next && !loader.getPackageMeta(next.sf.fileName)) {
        depQueue.push(next);
      }
    }
  }
  for (const f of chainFiles) {
    if (!depVisited.has(f.filePath)) {
      depVisited.add(f.filePath);
      allDepFiles.push(f);
    }
  }
  allDepFiles.sort((a, b) => a.filePath.localeCompare(b.filePath));

  const hash = createHash("sha256");
  hash.update(`local:${exportName}\0`);
  for (const f of allDepFiles) {
    hash.update(`file:${f.filePath}\0${f.text.replace(/\r\n/g, "\n")}\0`);
  }
  const contentHash = hash.digest("hex").slice(0, 16);
  return {
    ...found,
    filePath: resolve(found.env.sf.fileName),
    contentHash,
  } as ResolvedLocalExport;
}

export interface AmbientGlobalDecl {
  name: string;
  type: "boolean" | "string" | "number";
  kind: "const" | "var" | "let";
  filePath: string;
}

function classifyAmbientPrimitiveType(t: ts.TypeNode | undefined): "boolean" | "string" | "number" | undefined {
  if (!t) return undefined;
  if (t.kind === ts.SyntaxKind.BooleanKeyword) return "boolean";
  if (t.kind === ts.SyntaxKind.StringKeyword) return "string";
  if (t.kind === ts.SyntaxKind.NumberKeyword) return "number";
  return undefined;
}

function collectAmbientVarsFromStatements(
  stmts: readonly ts.Statement[],
  filePath: string,
  requireDeclareMod: boolean,
  out: Map<string, AmbientGlobalDecl>,
): void {
  for (const stmt of stmts) {
    if (!ts.isVariableStatement(stmt)) continue;
    if (requireDeclareMod) {
      const hasDeclare = ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword);
      if (!hasDeclare) continue;
    }
    const flags = stmt.declarationList.flags;
    const kind: "const" | "var" | "let" =
      (flags & ts.NodeFlags.Const) !== 0 ? "const" : (flags & ts.NodeFlags.Let) !== 0 ? "let" : "var";
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name)) continue;
      const prim = classifyAmbientPrimitiveType(d.type);
      if (!prim || out.has(d.name.text)) continue;
      out.set(d.name.text, { name: d.name.text, type: prim, kind, filePath });
    }
  }
}

/** Discover ambient primitive global declarations (`declare const/var/let X: boolean | string | number`)
 *  from project ambient `.d.ts` files (script-mode `.d.ts` or `declare global { ... }` blocks)
 *  walking upward from `fromDir` up to the nearest project root. */
export function resolveAmbientGlobalDecls(
  fromDir: string,
  readFile: VirtualFileReader = readDiskTsFile,
): Map<string, AmbientGlobalDecl> {
  const out = new Map<string, AmbientGlobalDecl>();
  const candidateFiles: string[] = [];
  const seenCandidates = new Set<string>();
  const addCandidate = (p: string): void => {
    const abs = resolve(p);
    if (seenCandidates.has(abs) || !isDeclFile(abs)) return;
    seenCandidates.add(abs);
    candidateFiles.push(abs);
  };

  const ambientNames = ["global.d.ts", "globals.d.ts", "env.d.ts", "shims.d.ts"];
  let dir = resolve(fromDir);
  for (let depth = 0; depth < 6; depth += 1) {
    for (const name of ambientNames) {
      addCandidate(join(dir, name));
      addCandidate(join(dir, "src", name));
      addCandidate(join(dir, "types", name));
    }
    const tsconfigText = readFile(join(dir, "tsconfig.json"));
    if (tsconfigText !== null) {
      try {
        const parsed = ts.parseConfigFileTextToJson(join(dir, "tsconfig.json"), tsconfigText);
        const files = (parsed.config as { files?: unknown } | undefined)?.files;
        if (Array.isArray(files)) {
          for (const f of files) {
            if (typeof f === "string" && isDeclFile(f)) addCandidate(resolve(dir, f));
          }
        }
      } catch {
        // Ignore malformed tsconfig.json
      }
    }
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }

  for (const absPath of candidateFiles) {
    const text = readFile(absPath);
    if (text === null) continue;
    const sf = ts.createSourceFile(absPath, text, ts.ScriptTarget.Latest, true);
    const isExternalModule = sf.statements.some(
      (s) =>
        ts.isImportDeclaration(s) ||
        ts.isImportEqualsDeclaration(s) ||
        ts.isExportDeclaration(s) ||
        ts.isExportAssignment(s) ||
        (ts.canHaveModifiers(s) && ts.getModifiers(s)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword)),
    );
    if (!isExternalModule) {
      collectAmbientVarsFromStatements(sf.statements, absPath, true, out);
    }
    for (const stmt of sf.statements) {
      if (
        ts.isModuleDeclaration(stmt) &&
        (stmt.flags & ts.NodeFlags.GlobalAugmentation) !== 0 &&
        stmt.body &&
        ts.isModuleBlock(stmt.body)
      ) {
        collectAmbientVarsFromStatements(stmt.body.statements, absPath, false, out);
      }
    }
  }

  return out;
}
