// On-demand cross-file TypeScript type/interface/class-member loader for reproof.
// Resolves relative imports AND tsconfig `baseUrl` / `paths` aliases (including
// `.js` -> `.ts` ESM specifiers, extensionless paths, `/index.ts`, `.d.ts` for
// type-only loading, and barrel re-exports) using an optional virtual file reader
// so git-ref diffs never leak working-tree edits.
import { readFileSync, statSync } from "node:fs";
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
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
  interfaces: Map<string, ts.InterfaceDeclaration>;
  classes: Map<string, ts.ClassDeclaration>;
  importedFrom: Map<string, ImportedSymbol>;
  reexports: Map<string, ImportedSymbol>;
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
// tsconfig*.json discovery, `extends` resolution, and `baseUrl`/`paths` lookup
// ---------------------------------------------------------------------------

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
    const pat = raw.replace(/\\/g, "/").replace(/^\.\//, "").replace(/\/+$/, "");
    // Directory-style include (no glob / no extension) matches anything beneath it.
    if (!/[*?[\]]/.test(pat) && !/\.[a-z0-9]+$/i.test(pat)) {
      if (rel === pat || rel.startsWith(`${pat}/`)) return true;
      continue;
    }
    if (globPatternToRegex(pat).test(probe)) return true;
  }
  return false;
}

function resolveExtendsPath(fromConfigDir: string, extSpec: string, readFile: VirtualFileReader): string | undefined {
  if (extSpec.startsWith(".") || extSpec.startsWith("/") || isAbsolute(extSpec)) {
    const base = resolve(fromConfigDir, extSpec);
    for (const cand of [base, `${base}.json`, join(base, "tsconfig.json")]) {
      if (readFile(cand) !== null) return cand;
    }
    return undefined;
  }
  // Package-based `extends` (e.g. `@scope/tsconfig/tsconfig.node.json`) in node_modules.
  let dir = resolve(fromConfigDir);
  for (;;) {
    const base = join(dir, "node_modules", extSpec);
    for (const cand of [base, `${base}.json`, join(base, "tsconfig.json")]) {
      if (readDiskTsFile(cand) !== null) return cand;
    }
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return undefined;
}

function loadTsConfigChain(
  configPath: string,
  readFile: VirtualFileReader,
  seen = new Set<string>(),
  depth = 0,
): ParsedTsConfigPaths | undefined {
  const absPath = resolve(configPath);
  if (depth > 8 || seen.has(absPath)) return undefined;
  const text = readFile(absPath) ?? (depth > 0 ? readDiskTsFile(absPath) : null);
  if (text === null) return undefined;

  seen.add(absPath);
  const parsed = ts.parseConfigFileTextToJson(absPath, text);
  if (parsed.error || !parsed.config || typeof parsed.config !== "object") return undefined;

  const cfg = parsed.config as Record<string, unknown>;
  const configDir = dirname(absPath);

  let parentMerged: ParsedTsConfigPaths | undefined;
  if (typeof cfg.extends === "string" && cfg.extends) {
    const extPath = resolveExtendsPath(configDir, cfg.extends, readFile);
    if (extPath) parentMerged = loadTsConfigChain(extPath, readFile, seen, depth + 1);
  } else if (Array.isArray(cfg.extends)) {
    for (const item of cfg.extends) {
      if (typeof item !== "string" || !item) continue;
      const extPath = resolveExtendsPath(configDir, item, readFile);
      if (!extPath) continue;
      const next = loadTsConfigChain(extPath, readFile, seen, depth + 1);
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

  const ownBaseUrl = typeof co?.baseUrl === "string" && co.baseUrl ? resolve(configDir, co.baseUrl) : undefined;
  const baseUrl = ownBaseUrl ?? parentMerged?.baseUrl;

  let ownPaths: Record<string, string[]> | undefined;
  if (co?.paths && typeof co.paths === "object") {
    const out: Record<string, string[]> = {};
    for (const [k, v] of Object.entries(co.paths as Record<string, unknown>)) {
      if (Array.isArray(v)) {
        const targets = v.filter((x): x is string => typeof x === "string" && x.length > 0);
        if (targets.length > 0) out[k] = targets;
      }
    }
    if (Object.keys(out).length > 0) ownPaths = out;
  }

  const paths = ownPaths ?? parentMerged?.paths;
  const pathsBaseDir = baseUrl ?? (ownPaths ? configDir : (parentMerged?.pathsBaseDir ?? configDir));
  const include = Array.isArray(cfg.include)
    ? cfg.include.filter((x): x is string => typeof x === "string")
    : parentMerged?.include;
  const exclude = Array.isArray(cfg.exclude)
    ? cfg.exclude.filter((x): x is string => typeof x === "string")
    : parentMerged?.exclude;
  const references: string[] = [];
  if (Array.isArray(cfg.references)) {
    for (const ref of cfg.references) {
      if (ref && typeof ref === "object" && typeof (ref as { path?: unknown }).path === "string") {
        const refBase = resolve(configDir, (ref as { path: string }).path);
        references.push(refBase.endsWith(".json") ? refBase : join(refBase, "tsconfig.json"));
      }
    }
  }

  return { configPath: absPath, configDir, baseUrl, paths, pathsBaseDir, include, exclude, references };
}

const tsConfigCacheByReader = new WeakMap<VirtualFileReader, Map<string, ParsedTsConfigPaths[]>>();

function discoverTsConfigsForDir(fromDir: string, readFile: VirtualFileReader): ParsedTsConfigPaths[] {
  let readerCache = tsConfigCacheByReader.get(readFile);
  if (!readerCache) {
    readerCache = new Map();
    tsConfigCacheByReader.set(readFile, readerCache);
  }
  const absFrom = resolve(fromDir);
  const cached = readerCache.get(absFrom);
  if (cached) return cached;

  const explicitMatched: ParsedTsConfigPaths[] = [];
  const rootDefault: ParsedTsConfigPaths[] = [];
  const fallback: ParsedTsConfigPaths[] = [];
  const seenConfigs = new Set<string>();

  const considerConfig = (cfgPath: string, isRootTsConfig: boolean): void => {
    const absCfg = resolve(cfgPath);
    if (seenConfigs.has(absCfg)) return;
    seenConfigs.add(absCfg);
    const parsed = loadTsConfigChain(absCfg, readFile);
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
    const candidates = [
      join(dir, "tsconfig.json"),
      join(dir, "tsconfig.node.json"),
      join(dir, "tsconfig.app.json"),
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
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }

  const ordered = [...explicitMatched, ...rootDefault, ...fallback];
  readerCache.set(absFrom, ordered);
  return ordered;
}

/** Resolve candidate target paths (without file extensions added) from the nearest
 *  matching `tsconfig*.json` `compilerOptions.paths` and `compilerOptions.baseUrl`. */
export function resolveTsConfigPathTargets(
  fromDir: string,
  spec: string,
  readFile: VirtualFileReader = readDiskTsFile,
): { pathTargets: string[]; baseUrlTargets: string[] } {
  const pathTargets: string[] = [];
  const baseUrlTargets: string[] = [];
  if (!fromDir || !spec || isRelativeSpecifier(spec) || spec.startsWith("node:") || isAbsolute(spec)) {
    return { pathTargets, baseUrlTargets };
  }
  const configs = discoverTsConfigsForDir(fromDir, readFile);
  const seenPath = new Set<string>();
  const seenBase = new Set<string>();

  for (const cfg of configs) {
    if (cfg.paths) {
      const exact = cfg.paths[spec];
      if (exact) {
        for (const t of exact) {
          const full = resolve(cfg.pathsBaseDir, t);
          if (!seenPath.has(full)) {
            seenPath.add(full);
            pathTargets.push(full);
          }
        }
      }
      const wildcardHits: Array<{ prefixLen: number; targets: string[]; matched: string }> = [];
      for (const [pattern, targets] of Object.entries(cfg.paths)) {
        const star = pattern.indexOf("*");
        if (star < 0 || pattern.indexOf("*", star + 1) >= 0) continue;
        const prefix = pattern.slice(0, star);
        const suffix = pattern.slice(star + 1);
        if (spec.length >= prefix.length + suffix.length && spec.startsWith(prefix) && spec.endsWith(suffix)) {
          wildcardHits.push({
            prefixLen: prefix.length,
            targets,
            matched: spec.slice(prefix.length, spec.length - suffix.length),
          });
        }
      }
      wildcardHits.sort((a, b) => b.prefixLen - a.prefixLen);
      for (const hit of wildcardHits) {
        for (const t of hit.targets) {
          const substituted = t.replace(/\*/g, hit.matched);
          const full = resolve(cfg.pathsBaseDir, substituted);
          if (!seenPath.has(full)) {
            seenPath.add(full);
            pathTargets.push(full);
          }
        }
      }
    }
    if (cfg.baseUrl) {
      const full = resolve(cfg.baseUrl, spec);
      if (!seenBase.has(full)) {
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
  opts: { allowDeclFiles?: boolean } = {},
): { filePath: string; text: string } | undefined {
  const allowDecl = Boolean(opts.allowDeclFiles);
  const validExt = allowDecl ? isAnyTsFile : isTsSourceFile;
  const seen = new Set<string>();

  const tryBase = (baseAbs: string): { filePath: string; text: string } | undefined => {
    for (const full of candidateTsPathsForStem(baseAbs, allowDecl)) {
      if (seen.has(full) || !validExt(full)) continue;
      seen.add(full);
      const text = readFile(full);
      if (text !== null) return { filePath: full, text };
    }
    return undefined;
  };

  if (isRelativeSpecifier(spec)) {
    for (const dir of searchDirs) {
      if (!dir) continue;
      const hit = tryBase(resolve(dir, spec));
      if (hit) return hit;
    }
    return undefined;
  }

  for (const dir of searchDirs) {
    if (!dir) continue;
    const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(dir, spec, readFile);
    for (const target of pathTargets) {
      const hit = tryBase(target);
      if (hit) return hit;
    }
    for (const target of baseUrlTargets) {
      const hit = tryBase(target);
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
  const interfaces = new Map<string, ts.InterfaceDeclaration>();
  const classes = new Map<string, ts.ClassDeclaration>();
  const importedFrom = new Map<string, ImportedSymbol>();
  const reexports = new Map<string, ImportedSymbol>();
  const starReexports: string[] = [];

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt)) {
      const spec = ts.isStringLiteral(stmt.moduleSpecifier) ? stmt.moduleSpecifier.text : "";
      const clause = stmt.importClause;
      if (!spec || !clause) continue;
      if (clause.name) {
        importedFrom.set(clause.name.text, { spec, exportedName: "default" });
      }
      if (clause.namedBindings && ts.isNamedImports(clause.namedBindings)) {
        for (const el of clause.namedBindings.elements) {
          const local = el.name.text;
          const exportedName = el.propertyName ? el.propertyName.text : local;
          importedFrom.set(local, { spec, exportedName });
        }
      }
    } else if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const spec = stmt.moduleSpecifier.text;
      if (!stmt.exportClause) {
        starReexports.push(spec);
      } else if (ts.isNamedExports(stmt.exportClause)) {
        for (const el of stmt.exportClause.elements) {
          const exported = el.name.text;
          const sourceName = el.propertyName ? el.propertyName.text : exported;
          reexports.set(exported, { spec, exportedName: sourceName });
        }
      }
    } else if (ts.isTypeAliasDeclaration(stmt) && hasOnlyDefaultTypeParams(stmt.typeParameters)) {
      typeAliases.set(stmt.name.text, stmt.type);
    } else if (ts.isInterfaceDeclaration(stmt) && hasOnlyDefaultTypeParams(stmt.typeParameters)) {
      interfaces.set(stmt.name.text, stmt);
    } else if (ts.isClassDeclaration(stmt) && stmt.name) {
      classes.set(stmt.name.text, stmt);
    }
  }

  return { dir, sf, typeAliases, interfaces, classes, importedFrom, reexports, starReexports };
}

export class CrossFileTypeLoader {
  private readonly cache = new Map<string, ModuleTypeEnv>();

  constructor(
    private readonly fallbackDirs: readonly string[],
    private readonly readFile: VirtualFileReader = readDiskTsFile,
  ) {}

  loadModule(fromDir: string, spec: string): ModuleTypeEnv | undefined {
    const dirs = fromDir ? [fromDir, ...this.fallbackDirs] : this.fallbackDirs;
    const hit = resolveTsModuleFile(dirs, spec, this.readFile, { allowDeclFiles: true });
    if (!hit) return undefined;
    const cached = this.cache.get(hit.filePath);
    if (cached) return cached;
    const sf = ts.createSourceFile(hit.filePath, hit.text, ts.ScriptTarget.Latest, true);
    const env = collectModuleTypes(sf, dirname(hit.filePath));
    this.cache.set(hit.filePath, env);
    return env;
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
