// Loading installed library code.
//
// Reproof never hardcodes a dependency's semantics. When a kernel imports
// a library function, reproof resolves the *installed* package the way the
// host project sees it (node_modules, or Deno's npm cache for `npm:` and
// bare specifiers) and executes the real code — for inference (see
// inferlib.ts) and for counterexample evaluation. Resolution/execution
// failure is a loud LibraryLoadError, never a guessed semantics.
import { readFileSync, readdirSync, realpathSync, statSync } from "node:fs";
import { createRequire, isBuiltin } from "node:module";
import { homedir } from "node:os";
import { dirname, isAbsolute, join, relative, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import ts from "typescript";
import { resolveTsConfigPathTargets } from "./resolve-types.js";

export class LibraryLoadError extends Error {}

/** Pure / non-privileged Node.js built-in modules permitted inside Reproof's
 *  module loader and sandboxed evaluators. Privileged modules (`child_process`,
 *  `fs`, `net`, `http`, `https`, `os`, `worker_threads`, `vm`, `v8`, `inspector`,
 *  `process`, `module`, etc.) are rejected fail-closed. */
export const SAFE_NODE_BUILTINS = new Set<string>([
  "assert",
  "assert/strict",
  "buffer",
  "crypto",
  "events",
  "path",
  "path/posix",
  "path/win32",
  "querystring",
  "stream",
  "string_decoder",
  "url",
  "util",
  "zlib",
]);

export function normalizeBuiltinSpecifier(spec: string): string {
  return spec.startsWith("node:") ? spec.slice("node:".length) : spec;
}

export function isSafeNodeBuiltin(spec: string): boolean {
  const norm = normalizeBuiltinSpecifier(spec);
  return SAFE_NODE_BUILTINS.has(norm) && isBuiltin(norm);
}

const VALID_PKG_NAME_RE = /^(?:@[A-Za-z0-9._~-]+\/)?[A-Za-z0-9._~-]+$/;

function isSafePathSegment(seg: string): boolean {
  return seg.length > 0 && seg !== "." && seg !== ".." && !seg.includes("\\") && !seg.includes("\0");
}

function isValidPackageName(name: string): boolean {
  if (!VALID_PKG_NAME_RE.test(name)) return false;
  return name.split("/").every(isSafePathSegment);
}

function isValidSubpath(subpath: string): boolean {
  if (!subpath) return true;
  if (isAbsolute(subpath) || subpath.includes("\\") || subpath.includes("\0")) return false;
  return subpath.split("/").every(isSafePathSegment);
}

function isPathContainedIn(rootDir: string, candidatePath: string): boolean {
  let rootReal: string;
  let candReal: string;
  try {
    rootReal = realpathSync(rootDir);
  } catch {
    rootReal = resolve(rootDir);
  }
  try {
    candReal = realpathSync(candidatePath);
  } catch {
    candReal = resolve(candidatePath);
  }
  const rel = relative(rootReal, candReal);
  return rel === "" || (!rel.startsWith("..") && !isAbsolute(rel));
}

function assertContainedEntry(pkgDir: string, entryFile: string | undefined): string | undefined {
  if (!entryFile) return undefined;
  return isPathContainedIn(pkgDir, entryFile) ? entryFile : undefined;
}

const SAFE_PROCESS_STUB = Object.freeze({
  env: Object.freeze(Object.create(null) as Record<string, string | undefined>),
  platform: process.platform,
  arch: process.arch,
  versions: Object.freeze({ node: process.versions.node }),
  cwd: () => "/",
  nextTick: (fn: (...args: unknown[]) => void, ...args: unknown[]) => {
    queueMicrotask(() => fn(...args));
  },
});

interface ResolvedPackage {
  pkgDir: string;
  entryFile: string;
}

const isFile = (p: string): boolean => {
  try {
    return statSync(p).isFile();
  } catch {
    return false;
  }
};
const isDir = (p: string): boolean => {
  try {
    return statSync(p).isDirectory();
  } catch {
    return false;
  }
};
const isDeclFile = (p: string): boolean => /\.d\.[cm]?ts$/i.test(p);

/** Prefer CommonJS conditions over ESM because `libload` and `fuzz` execute
 *  transpiled modules inside CJS function wrappers. */
const EXPORT_CONDITION_PRIORITY = ["require", "node", "default", "import", "module"] as const;

function resolveFileCandidate(base: string): string | undefined {
  const stripped =
    base.endsWith(".js")
      ? base.slice(0, -3)
      : base.endsWith(".mjs") || base.endsWith(".cjs")
        ? base.slice(0, -4)
        : undefined;
  const candidates = [
    base,
    ...(stripped ? [`${stripped}.ts`, `${stripped}.tsx`, `${stripped}.mts`, `${stripped}.cts`] : []),
    `${base}.js`,
    `${base}.cjs`,
    `${base}.mjs`,
    `${base}.ts`,
    `${base}.tsx`,
    `${base}.mts`,
    `${base}.cts`,
    join(base, "index.js"),
    join(base, "index.cjs"),
    join(base, "index.mjs"),
    join(base, "index.ts"),
    join(base, "index.tsx"),
  ];
  for (const cand of candidates) {
    if (isFile(cand) && !isDeclFile(cand)) return cand;
  }
  return undefined;
}

function pickExportTarget(value: unknown, pkgDir: string, wildcardMatch?: string): string | undefined {
  if (value == null) return undefined;
  if (typeof value === "string") {
    const rel = wildcardMatch !== undefined ? value.replace(/\*/g, wildcardMatch) : value;
    if (!rel || isDeclFile(rel)) return undefined;
    return resolveFileCandidate(resolve(pkgDir, rel));
  }
  if (Array.isArray(value)) {
    for (const item of value) {
      const hit = pickExportTarget(item, pkgDir, wildcardMatch);
      if (hit) return hit;
    }
    return undefined;
  }
  if (typeof value === "object") {
    const obj = value as Record<string, unknown>;
    for (const cond of EXPORT_CONDITION_PRIORITY) {
      if (Object.prototype.hasOwnProperty.call(obj, cond)) {
        const hit = pickExportTarget(obj[cond], pkgDir, wildcardMatch);
        if (hit) return hit;
      }
    }
  }
  return undefined;
}

function resolveFromExports(exportsField: unknown, subpath: string, pkgDir: string): string | undefined {
  const key = subpath ? `./${subpath}` : ".";
  if (typeof exportsField === "string" || Array.isArray(exportsField)) {
    return key === "." ? pickExportTarget(exportsField, pkgDir) : undefined;
  }
  if (!exportsField || typeof exportsField !== "object") return undefined;

  const map = exportsField as Record<string, unknown>;
  const keys = Object.keys(map);
  const isSubpathMap = keys.some((k) => k.startsWith("."));
  if (!isSubpathMap) {
    return key === "." ? pickExportTarget(map, pkgDir) : undefined;
  }

  if (Object.prototype.hasOwnProperty.call(map, key)) {
    return pickExportTarget(map[key], pkgDir);
  }

  // Match wildcard patterns like `./*`, `./*.js`, `./internal/*` ordered by
  // Node.js specificity: longest prefix first, then longest suffix.
  const patternMatches: Array<{ prefixLen: number; suffixLen: number; target: unknown; matched: string }> = [];
  for (const pattern of keys) {
    const star = pattern.indexOf("*");
    if (star < 0 || pattern.indexOf("*", star + 1) >= 0) continue;
    const prefix = pattern.slice(0, star);
    const suffix = pattern.slice(star + 1);
    if (key.length >= prefix.length + suffix.length && key.startsWith(prefix) && key.endsWith(suffix)) {
      const matched = key.slice(prefix.length, key.length - suffix.length);
      patternMatches.push({ prefixLen: prefix.length, suffixLen: suffix.length, target: map[pattern], matched });
    }
  }
  patternMatches.sort((a, b) => b.prefixLen - a.prefixLen || b.suffixLen - a.suffixLen);
  for (const m of patternMatches) {
    const hit = pickExportTarget(m.target, pkgDir, m.matched);
    if (hit) return hit;
  }
  return undefined;
}

function entryFromPackageJson(pkgDir: string, subpath = ""): string | undefined {
  const pjPath = join(pkgDir, "package.json");
  let pj: Record<string, unknown> | undefined;
  if (isFile(pjPath)) {
    try {
      pj = JSON.parse(readFileSync(pjPath, "utf8")) as Record<string, unknown>;
    } catch {
      pj = undefined;
    }
  }

  if (pj && pj.exports !== undefined) {
    const fromExports = resolveFromExports(pj.exports, subpath, pkgDir);
    if (fromExports) return fromExports;
  }

  if (!subpath) {
    if (pj) {
      // Prefer CJS `main` over ESM `module`.
      for (const field of [pj.main, pj.module]) {
        if (typeof field === "string" && field && !isDeclFile(field)) {
          const hit = resolveFileCandidate(resolve(pkgDir, field));
          if (hit) return hit;
        }
      }
    }
    return undefined;
  }

  const subDir = join(pkgDir, subpath);
  if (isDir(subDir) && isFile(join(subDir, "package.json"))) {
    const nested = entryFromPackageJson(subDir);
    if (nested) return nested;
  }
  return resolveFileCandidate(subDir);
}

function compareVersions(a: string, b: string): number {
  const pa = a.split(".").map((x) => Number(x) || 0);
  const pb = b.split(".").map((x) => Number(x) || 0);
  for (let i = 0; i < Math.max(pa.length, pb.length); i++) {
    const d = (pa[i] ?? 0) - (pb[i] ?? 0);
    if (d !== 0) return d;
  }
  return a.localeCompare(b);
}

function denoCachePackage(name: string, version?: string, subpath = ""): ResolvedPackage | undefined {
  const base = join(homedir(), ".cache", "deno", "npm", "registry.npmjs.org", ...name.split("/"));
  if (!isDir(base)) return undefined;
  const versions = readdirSync(base)
    .filter((v) => isDir(join(base, v)))
    .sort((a, b) => compareVersions(b, a));
  const wanted = version ? versions.filter((v) => v === version) : versions;
  for (const v of wanted) {
    if (!isSafePathSegment(v)) continue;
    const pkgDir = join(base, v);
    const entry = assertContainedEntry(
      pkgDir,
      entryFromPackageJson(pkgDir, subpath) ??
        (!subpath
          ? [
              join(pkgDir, "script", "src", "index.js"),
              join(pkgDir, "esm", "src", "index.js"),
              join(pkgDir, "esm", "index.js"),
              join(pkgDir, "src", "index.ts"),
              join(pkgDir, "index.js"),
            ].find(isFile)
          : undefined),
    );
    if (entry) return { pkgDir, entryFile: entry };
  }
  return undefined;
}

function splitSpecifier(spec: string): { name: string; subpath: string } {
  const parts = spec.split("/");
  if (spec.startsWith("@")) return { name: parts.slice(0, 2).join("/"), subpath: parts.slice(2).join("/") };
  return { name: parts[0]!, subpath: parts.slice(1).join("/") };
}

function nodeModulesPackage(name: string, fromDir: string, subpath = ""): ResolvedPackage | undefined {
  const starts = new Set<string>();
  const addAncestors = (p: string): void => {
    let dir = resolve(p);
    for (;;) {
      starts.add(dir);
      const parent = dirname(dir);
      if (parent === dir) break;
      dir = parent;
    }
  };
  addAncestors(fromDir);
  try {
    addAncestors(realpathSync(fromDir));
  } catch {
    // virtual or non-existent directory
  }
  starts.add(process.cwd());
  const selfDir = dirname(fileURLToPath(import.meta.url));
  starts.add(resolve(selfDir, "..", ".."));
  starts.add(resolve(selfDir, ".."));
  for (const start of starts) {
    const nmDir = join(start, "node_modules");
    const pkgDir = join(nmDir, ...name.split("/"));
    const relFromNm = relative(nmDir, pkgDir);
    if (relFromNm.startsWith("..") || isAbsolute(relFromNm)) continue;
    if (isDir(pkgDir)) {
      const entry = assertContainedEntry(
        pkgDir,
        entryFromPackageJson(pkgDir, subpath) ?? (!subpath ? resolveFileCandidate(join(pkgDir, "index.js")) : undefined),
      );
      if (entry) return { pkgDir, entryFile: entry };
    }
  }
  return undefined;
}

export function resolveLibrary(spec: string, fromDir: string): ResolvedPackage {
  const fail = (hint: string): never => {
    throw new LibraryLoadError(
      `could not resolve library '${spec}' (looked in node_modules from '${fromDir}' and the Deno npm cache): ${hint}`,
    );
  };
  if (spec.startsWith("npm:")) {
    const rest = spec.slice("npm:".length);
    const at = rest.lastIndexOf("@");
    const name = at > 0 ? rest.slice(0, at) : rest;
    const version = at > 0 ? rest.slice(at + 1) : undefined;
    if (!isValidPackageName(name) || (version !== undefined && !isSafePathSegment(version))) {
      return fail("invalid package specifier");
    }
    return denoCachePackage(name, version) ?? nodeModulesPackage(name, fromDir) ?? fail("package is not installed; run your package manager's install first");
  }
  const { name, subpath } = splitSpecifier(spec);
  if (!isValidPackageName(name) || !isValidSubpath(subpath)) {
    return fail("invalid package specifier");
  }
  const found = nodeModulesPackage(name, fromDir, subpath) ?? denoCachePackage(name, undefined, subpath);
  if (found) return found;
  if (subpath) return fail(`subpath '${subpath}' not found in package '${name}'`);
  return fail("package is not installed; run your package manager's install first");
}

// ---------------------------------------------------------------------------
// Synchronous CommonJS-style loader over the package's CJS/ESM/TS files.
// Relative imports are loaded recursively; bare specifiers resolve like
// resolveLibrary; node builtins delegate to the real require.
// ---------------------------------------------------------------------------

const rewriteImportMetaTransformer: ts.TransformerFactory<ts.SourceFile> = (context) => (sf) => {
  const visit = (node: ts.Node): ts.Node => {
    if (ts.isMetaProperty(node) && node.keywordToken === ts.SyntaxKind.ImportKeyword && node.name.text === "meta") {
      return context.factory.createIdentifier("__reproof_import_meta");
    }
    return ts.visitEachChild(node, visit, context);
  };
  return ts.visitNode(sf, visit) as ts.SourceFile;
};

/** Transpile TS/ESM/CJS source to CommonJS while rewriting `import.meta` to
 *  the injected `__reproof_import_meta` binding so ESM modules can run inside
 *  CJS wrappers without SyntaxError. */
export function transpileToCommonJs(source: string, absPath: string): string {
  const { outputText } = ts.transpileModule(source, {
    fileName: absPath.replace(/\.[cm]js$/, ".js"),
    compilerOptions: {
      module: ts.ModuleKind.CommonJS,
      target: ts.ScriptTarget.ES2022,
      esModuleInterop: true,
    },
    transformers: { before: [rewriteImportMetaTransformer] },
  });
  return outputText;
}

export function makeImportMeta(absPath: string): { url: string; dirname: string; filename: string } {
  return {
    url: pathToFileURL(absPath).href,
    dirname: dirname(absPath),
    filename: absPath,
  };
}

const moduleCache = new Map<string, unknown>();

export function tryResolveFileCandidate(base: string): string | undefined {
  if (isDir(base) && isFile(join(base, "package.json"))) {
    const nested = entryFromPackageJson(base);
    if (nested) return nested;
  }
  return resolveFileCandidate(base);
}

function tryFile(base: string): string | undefined {
  return tryResolveFileCandidate(base);
}

const reflectEntryCache = new Map<string, string | null>();

/** Locate `reflect-metadata`'s runtime entry in `node_modules` starting from `fromDir`,
 *  if installed in the target project. */
export function resolveReflectMetadataEntry(fromDir: string): string | undefined {
  const key = resolve(fromDir);
  if (reflectEntryCache.has(key)) return reflectEntryCache.get(key) ?? undefined;
  const hit = nodeModulesPackage("reflect-metadata", key)?.entryFile;
  reflectEntryCache.set(key, hit ?? null);
  return hit;
}

/** Preload `reflect-metadata` into the host realm before evaluating transitive
 *  decorator-heavy modules (e.g. packages whose subpath imports run `__decorate`
 *  before the main entrypoint imports `reflect-metadata`). */
export function ensureReflectMetadata(fromDir: string): void {
  if (typeof (Reflect as { getOwnMetadata?: unknown }).getOwnMetadata === "function") return;
  const entry = resolveReflectMetadataEntry(fromDir);
  if (!entry) return;
  try {
    loadModuleFile(entry);
  } catch {
    // Non-fatal: let downstream module loading report the real error if needed.
  }
}

function makeRequire(dir: string, pkgRoot?: string): (spec: string) => unknown {
  const realRequire = createRequire(join(dir, "__reproof__.js"));
  return (spec: string): unknown => {
    if (spec.startsWith(".") || spec.startsWith("/")) {
      if (spec.startsWith("/")) {
        throw new LibraryLoadError(`blocked absolute import '${spec}' from '${dir}'`);
      }
      const f = tryFile(resolve(dir, spec));
      if (!f) throw new LibraryLoadError(`cannot resolve relative import '${spec}' from '${dir}'`);
      if (pkgRoot && !isPathContainedIn(pkgRoot, f)) {
        throw new LibraryLoadError(`blocked relative import '${spec}' escaping package root '${pkgRoot}'`);
      }
      return loadModuleFile(f, pkgRoot);
    }
    if (spec.startsWith("node:") || isBuiltin(spec)) {
      if (!isSafeNodeBuiltin(spec)) {
        throw new LibraryLoadError(`blocked unsafe Node builtin '${spec}'`);
      }
      return realRequire(spec);
    }
    ensureReflectMetadata(dir);
    try {
      const resolved = resolveLibrary(spec, dir);
      return loadModuleFile(resolved.entryFile, resolved.pkgDir);
    } catch (e) {
      // Never let a PR-edited tsconfig.json hijack optional/missing imports
      // inside an installed node_modules package into host loadModuleFile.
      if (!pkgRoot) {
        const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(dir, spec);
        for (const target of [...pathTargets, ...baseUrlTargets]) {
          const f = tryFile(target);
          if (f) return loadModuleFile(f);
        }
      }
      throw e;
    }
  };
}

export function loadModuleFile(absPath: string, pkgRoot?: string): Record<string, unknown> {
  if (moduleCache.has(absPath)) return moduleCache.get(absPath) as Record<string, unknown>;
  const source = readFileSync(absPath, "utf8");
  if (absPath.endsWith(".json")) {
    const parsed = JSON.parse(source) as Record<string, unknown>;
    moduleCache.set(absPath, parsed);
    return parsed;
  }
  const outputText = transpileToCommonJs(source, absPath);
  const mod: { exports: unknown } = { exports: {} };
  moduleCache.set(absPath, mod.exports);
  try {
    const fn = new Function(
      "module",
      "exports",
      "require",
      "__dirname",
      "__filename",
      "__reproof_import_meta",
      "process",
      "fetch",
      outputText,
    );
    fn(
      mod,
      mod.exports,
      makeRequire(dirname(absPath), pkgRoot),
      dirname(absPath),
      absPath,
      makeImportMeta(absPath),
      SAFE_PROCESS_STUB,
      undefined,
    );
  } catch (e) {
    moduleCache.delete(absPath);
    throw e;
  }
  moduleCache.set(absPath, mod.exports);
  return mod.exports as Record<string, unknown>;
}

export function loadLibraryExports(spec: string, fromDir: string): Record<string, unknown> {
  if (spec.startsWith("node:") || isBuiltin(spec)) {
    if (!isSafeNodeBuiltin(spec)) {
      throw new LibraryLoadError(`blocked unsafe Node builtin '${spec}'`);
    }
    return createRequire(join(fromDir, "__reproof__.js"))(spec) as Record<string, unknown>;
  }
  ensureReflectMetadata(fromDir);
  try {
    const resolved = resolveLibrary(spec, fromDir);
    return loadModuleFile(resolved.entryFile, resolved.pkgDir);
  } catch (e) {
    const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(fromDir, spec);
    for (const target of [...pathTargets, ...baseUrlTargets]) {
      const f = tryFile(target);
      if (f) return loadModuleFile(f);
    }
    throw e;
  }
}

function findDefiningFile(pkgDir: string, name: string): string | undefined {
  const defRe = new RegExp(`export\\s+(?:const|let|var|function|class)\\s+${name}\\b`);
  const cjsRe = new RegExp(`exports\\.${name}\\s*=`);
  const reRe = new RegExp(`export\\s*\\{[^}]*\\b${name}\\b[^}]*\\}`);
  const hits: { file: string; rank: number }[] = [];
  const walk = (dir: string, depth: number): void => {
    if (depth > 5) return;
    let entries: string[];
    try {
      entries = readdirSync(dir);
    } catch {
      return;
    }
    for (const e of entries) {
      if (e === "node_modules" || e.startsWith(".")) continue;
      const p = join(dir, e);
      if (isDir(p)) walk(p, depth + 1);
      else if (/\.(js|mjs|ts)$/.test(e) && !e.endsWith(".d.ts") && !e.includes(".test.")) {
        try {
          const text = readFileSync(p, "utf8");
          if (text.length > 2_000_000) continue;
          if (defRe.test(text) || cjsRe.test(text)) hits.push({ file: p, rank: 0 });
          else if (reRe.test(text)) hits.push({ file: p, rank: 1 });
        } catch {
          // unreadable file: skip
        }
      }
    }
  };
  walk(pkgDir, 0);
  hits.sort((a, b) => a.rank - b.rank || a.file.localeCompare(b.file));
  return hits[0]?.file;
}

/** Load one named export from an installed library, preferring the file
 *  that defines it (leaner graph) and falling back to the package entry. */
export function loadLibraryExport(spec: string, name: string, fromDir: string): unknown {
  ensureReflectMetadata(fromDir);
  const resolved = resolveLibrary(spec, fromDir);
  const defFile = findDefiningFile(resolved.pkgDir, name);
  const candidates = [...new Set([defFile, resolved.entryFile].filter((x): x is string => !!x))];
  const errors: string[] = [];
  for (const f of candidates) {
    try {
      const exps = loadModuleFile(f, resolved.pkgDir);
      if (name in exps) return exps[name];
      errors.push(`${f}: export '${name}' not present`);
    } catch (e) {
      errors.push(`${f}: ${e instanceof Error ? e.message : String(e)}`);
    }
  }
  throw new LibraryLoadError(
    `could not load '${name}' from '${spec}' (resolved at ${resolved.pkgDir}): ${errors.join("; ") || "no candidates"}`,
  );
}
