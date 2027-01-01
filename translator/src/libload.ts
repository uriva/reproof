// Loading installed library code.
//
// Reproof never hardcodes a dependency's semantics. When a kernel imports
// a library function, reproof resolves the *installed* package the way the
// host project sees it (node_modules, or Deno's npm cache for `npm:` and
// bare specifiers) and executes the real code — for inference (see
// inferlib.ts) and for counterexample evaluation. Resolution/execution
// failure is a loud LibraryLoadError, never a guessed semantics.
import { lstatSync, readFileSync, readdirSync, realpathSync, statSync } from "node:fs";
import { createRequire, isBuiltin } from "node:module";
import { homedir } from "node:os";
import { basename, dirname, isAbsolute, join, relative, resolve } from "node:path";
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

function resolveRealPathWithMissingTail(p: string): string | null {
  const abs = resolve(p);
  const tail: string[] = [];
  let cur = abs;
  for (;;) {
    try {
      const real = realpathSync(cur);
      return tail.length > 0 ? join(real, ...tail.reverse()) : real;
    } catch {
      // Fail closed on dangling symlinks rather than pretending they stay in-root.
      try {
        if (lstatSync(cur).isSymbolicLink()) return null;
      } catch {
        // Path segment genuinely does not exist; walk up to nearest existing ancestor.
      }
      const parent = dirname(cur);
      if (parent === cur) return abs;
      tail.push(basename(cur));
      cur = parent;
    }
  }
}

export function isPathContainedIn(rootDir: string, candidatePath: string): boolean {
  const rootReal = resolveRealPathWithMissingTail(rootDir);
  const candReal = resolveRealPathWithMissingTail(candidatePath);
  if (rootReal === null || candReal === null) return false;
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
      : base.endsWith(".mjs") || base.endsWith(".cjs") || base.endsWith(".jsx")
        ? base.slice(0, -4)
        : undefined;
  const candidates = [
    base,
    ...(stripped ? [`${stripped}.ts`, `${stripped}.tsx`, `${stripped}.mts`, `${stripped}.cts`] : []),
    `${base}.js`,
    `${base}.cjs`,
    `${base}.mjs`,
    `${base}.jsx`,
    `${base}.ts`,
    `${base}.tsx`,
    `${base}.mts`,
    `${base}.cts`,
    join(base, "index.js"),
    join(base, "index.cjs"),
    join(base, "index.mjs"),
    join(base, "index.jsx"),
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

export type ResolvedPackageImport =
  | { kind: "file"; pkgDir: string; entryFile: string; isExternalPkg: boolean }
  | { kind: "builtin"; spec: string };

export interface PackageImportResolveOptions {
  /** When loading from inside an installed package, never walk above `pkgRoot`
   *  for `package.json` and enforce containment inside `pkgRoot`. */
  pkgRoot?: string;
  /** Optional custom reader for `package.json` (used for virtual git-ref local modules). */
  readFile?: (absPath: string) => string | null;
  /** Optional custom file resolver for `./...` targets inside the local package. */
  resolveLocal?: (absBase: string) => string | undefined;
}

function pickPackageImportTarget(
  value: unknown,
  pkgDir: string,
  wildcardMatch: string | undefined,
  opts?: PackageImportResolveOptions,
): ResolvedPackageImport | undefined {
  if (value == null) return undefined;
  if (typeof value === "string") {
    const rel = wildcardMatch !== undefined ? value.replace(/\*/g, wildcardMatch) : value;
    if (!rel || isDeclFile(rel)) return undefined;
    if (rel.startsWith("./")) {
      const base = resolve(pkgDir, rel);
      if (!isPathContainedIn(pkgDir, base)) {
        throw new LibraryLoadError(
          `blocked package import target '${rel}' escaping package root '${pkgDir}'`,
        );
      }
      if (opts?.pkgRoot && !isPathContainedIn(opts.pkgRoot, base)) {
        throw new LibraryLoadError(
          `blocked package import target '${rel}' escaping package root '${opts.pkgRoot}'`,
        );
      }
      const hit = opts?.resolveLocal ? opts.resolveLocal(base) : resolveFileCandidate(base);
      if (!hit) return undefined;
      if (!isPathContainedIn(pkgDir, hit)) {
        throw new LibraryLoadError(
          `blocked package import target '${rel}' escaping package root '${pkgDir}'`,
        );
      }
      if (opts?.pkgRoot && !isPathContainedIn(opts.pkgRoot, hit)) {
        throw new LibraryLoadError(
          `blocked package import target '${rel}' escaping package root '${opts.pkgRoot}'`,
        );
      }
      return { kind: "file", pkgDir, entryFile: hit, isExternalPkg: Boolean(opts?.pkgRoot) };
    }
    if (rel.startsWith("/") || rel.startsWith("..") || rel.startsWith("#")) {
      throw new LibraryLoadError(`blocked invalid package import target '${rel}' in '${pkgDir}'`);
    }
    if (rel.startsWith("node:") || isBuiltin(rel)) {
      if (!isSafeNodeBuiltin(rel)) {
        throw new LibraryLoadError(`blocked unsafe Node builtin '${rel}'`);
      }
      return { kind: "builtin", spec: normalizeBuiltinSpecifier(rel) };
    }
    const resolved = resolveLibrary(rel, pkgDir);
    return { kind: "file", pkgDir: resolved.pkgDir, entryFile: resolved.entryFile, isExternalPkg: true };
  }
  if (Array.isArray(value)) {
    for (const item of value) {
      const hit = pickPackageImportTarget(item, pkgDir, wildcardMatch, opts);
      if (hit) return hit;
    }
    return undefined;
  }
  if (typeof value === "object") {
    const obj = value as Record<string, unknown>;
    for (const cond of EXPORT_CONDITION_PRIORITY) {
      if (Object.prototype.hasOwnProperty.call(obj, cond)) {
        const sub = obj[cond];
        if (sub === null) {
          throw new LibraryLoadError(
            `package import condition '${cond}' in '${pkgDir}' is explicitly blocked (null)`,
          );
        }
        const hit = pickPackageImportTarget(sub, pkgDir, wildcardMatch, opts);
        if (hit) return hit;
      }
    }
  }
  return undefined;
}

/** Resolve a Node.js package-private `#...` subpath import against the nearest
 *  enclosing `package.json`'s `"imports"` field (supporting conditions, `*` wildcards,
 *  bare package/safe-builtin targets, and strict package-root containment). */
export function resolvePackageImports(
  spec: string,
  fromDir: string,
  opts?: PackageImportResolveOptions,
): ResolvedPackageImport {
  if (
    !spec.startsWith("#") ||
    spec.length <= 1 ||
    spec.startsWith("#/") ||
    !isValidSubpath(spec.slice(1))
  ) {
    throw new LibraryLoadError(`invalid package import specifier '${spec}'`);
  }

  let dir = resolve(fromDir);
  let pkgDir: string | undefined;
  let pkgText: string | null = null;
  for (;;) {
    if (opts?.pkgRoot && !isPathContainedIn(opts.pkgRoot, dir)) break;
    const pjPath = join(dir, "package.json");
    if (opts?.readFile) {
      const txt = opts.readFile(pjPath);
      if (txt !== null) {
        pkgDir = dir;
        pkgText = txt;
        break;
      }
    } else if (isFile(pjPath)) {
      try {
        pkgDir = dir;
        pkgText = readFileSync(pjPath, "utf8");
      } catch {
        pkgDir = undefined;
        pkgText = null;
      }
      break;
    }
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }

  if (!pkgDir || pkgText === null) {
    throw new LibraryLoadError(`cannot resolve package import '${spec}': no enclosing package.json from '${fromDir}'`);
  }
  let pj: Record<string, unknown>;
  try {
    pj = JSON.parse(pkgText) as Record<string, unknown>;
  } catch {
    throw new LibraryLoadError(`cannot resolve package import '${spec}': invalid package.json in '${pkgDir}'`);
  }
  const importsField = pj.imports;
  if (!importsField || typeof importsField !== "object" || Array.isArray(importsField)) {
    throw new LibraryLoadError(`cannot resolve package import '${spec}': no 'imports' map in '${join(pkgDir, "package.json")}'`);
  }
  const map = importsField as Record<string, unknown>;

  if (Object.prototype.hasOwnProperty.call(map, spec)) {
    if (map[spec] === null) {
      throw new LibraryLoadError(`package import '${spec}' in '${pkgDir}' is explicitly blocked`);
    }
    const hit = pickPackageImportTarget(map[spec], pkgDir, undefined, opts);
    if (hit) return hit;
    throw new LibraryLoadError(`package import '${spec}' in '${pkgDir}' did not resolve to a loadable target`);
  }

  const patternMatches: Array<{ prefixLen: number; suffixLen: number; target: unknown; matched: string }> = [];
  for (const pattern of Object.keys(map)) {
    if (!pattern.startsWith("#")) continue;
    const star = pattern.indexOf("*");
    if (star < 0 || pattern.indexOf("*", star + 1) >= 0) continue;
    const prefix = pattern.slice(0, star);
    const suffix = pattern.slice(star + 1);
    if (spec.length >= prefix.length + suffix.length && spec.startsWith(prefix) && spec.endsWith(suffix)) {
      const matched = spec.slice(prefix.length, spec.length - suffix.length);
      if (!isValidSubpath(matched)) continue;
      patternMatches.push({ prefixLen: prefix.length, suffixLen: suffix.length, target: map[pattern], matched });
    }
  }
  patternMatches.sort((a, b) => b.prefixLen - a.prefixLen || b.suffixLen - a.suffixLen);
  if (patternMatches.length > 0) {
    // Per Node.js PACKAGE_IMPORTS_EXPORTS_RESOLVE spec, only the single highest-specificity
    // matching `*` pattern applies; never fall back to less-specific patterns on null/failure.
    const best = patternMatches[0]!;
    if (best.target === null) {
      throw new LibraryLoadError(`package import '${spec}' in '${pkgDir}' is explicitly blocked`);
    }
    const hit = pickPackageImportTarget(best.target, pkgDir, best.matched, opts);
    if (hit) return hit;
    throw new LibraryLoadError(`package import '${spec}' in '${pkgDir}' did not resolve to a loadable target`);
  }
  throw new LibraryLoadError(`cannot resolve package import '${spec}' in '${pkgDir}'`);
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

const CJS_WRAPPER_PARAM_NAMES = new Set(["require", "__filename", "__dirname", "module", "exports"]);

function collectBindingIdentifiers(b: ts.BindingName, out: Set<string>): void {
  if (ts.isIdentifier(b)) out.add(b.text);
  else if (ts.isObjectBindingPattern(b)) {
    for (const el of b.elements) collectBindingIdentifiers(el.name, out);
  } else if (ts.isArrayBindingPattern(b)) {
    for (const el of b.elements) {
      if (ts.isBindingElement(el)) collectBindingIdentifiers(el.name, out);
    }
  }
}

function isSourceFileEsm(sf: ts.SourceFile, absPath: string): boolean {
  if (/\.(?:mjs|mts)$/i.test(absPath)) return true;
  for (const stmt of sf.statements) {
    if (
      ts.isImportDeclaration(stmt) ||
      ts.isExportDeclaration(stmt) ||
      ts.isExportAssignment(stmt)
    ) {
      return true;
    }
    if (
      ts.canHaveModifiers(stmt) &&
      ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword)
    ) {
      return true;
    }
  }
  return false;
}

/** Rename top-level bindings that collide with CJS wrapper parameters (`require`,
 *  `__filename`, `__dirname`, `module`, `exports` — e.g. ESM `const require = createRequire(import.meta.url)`)
 *  to fresh hygienic identifiers BEFORE TypeScript emits CommonJS `require(...)` / `exports`
 *  so `new Function("exports", "require", ...)` never throws `SyntaxError: Identifier 'require' has already been declared`
 *  and hoisted ESM `function require()` never clobbers the CJS loader. */
function makeRenameCjsWrapperCollisionsTransformer(absPath: string): ts.TransformerFactory<ts.SourceFile> {
  return (context) => (sf) => {
    const isEsm = isSourceFileEsm(sf, absPath);
    const colliding = new Set<string>();

    const checkName = (n: string): void => {
      if (CJS_WRAPPER_PARAM_NAMES.has(n)) colliding.add(n);
    };

    const collectModuleScopeHoistedVars = (node: ts.Node, out: Set<string>): void => {
      if (
        ts.isFunctionLike(node) ||
        ts.isClassDeclaration(node) ||
        ts.isClassExpression(node) ||
        ts.isClassStaticBlockDeclaration(node)
      ) {
        return;
      }
      if (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.BlockScoped) === 0) {
        for (const d of node.declarations) collectBindingIdentifiers(d.name, out);
      }
      ts.forEachChild(node, (c) => collectModuleScopeHoistedVars(c, out));
    };

    for (const stmt of sf.statements) {
      if (ts.isVariableStatement(stmt)) {
        const isBlockScoped = (stmt.declarationList.flags & ts.NodeFlags.BlockScoped) !== 0;
        if (isBlockScoped || isEsm) {
          const ids = new Set<string>();
          for (const d of stmt.declarationList.declarations) collectBindingIdentifiers(d.name, ids);
          for (const id of ids) checkName(id);
        }
      } else if (ts.isClassDeclaration(stmt) && stmt.name) {
        checkName(stmt.name.text);
      } else if (isEsm && ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
        checkName(stmt.name.text);
      } else if (ts.isImportDeclaration(stmt) && stmt.importClause && !stmt.importClause.isTypeOnly) {
        if (stmt.importClause.name) checkName(stmt.importClause.name.text);
        const nb = stmt.importClause.namedBindings;
        if (nb && ts.isNamespaceImport(nb)) checkName(nb.name.text);
        else if (nb && ts.isNamedImports(nb)) {
          for (const el of nb.elements) {
            if (!el.isTypeOnly) checkName(el.name.text);
          }
        }
      } else if (ts.isImportEqualsDeclaration(stmt) && !stmt.isTypeOnly) {
        checkName(stmt.name.text);
      } else if (isEsm) {
        const hoisted = new Set<string>();
        collectModuleScopeHoistedVars(stmt, hoisted);
        for (const id of hoisted) checkName(id);
      }
    }

    if (colliding.size === 0) return sf;

    const allIds = new Set<string>();
    const gatherIds = (n: ts.Node): void => {
      if (ts.isIdentifier(n)) allIds.add(n.text);
      ts.forEachChild(n, gatherIds);
    };
    gatherIds(sf);

    const renames = new Map<string, string>();
    for (const name of colliding) {
      let cand = `__reproof_esm_${name}`;
      let idx = 1;
      while (allIds.has(cand)) cand = `__reproof_esm_${name}_${idx++}`;
      allIds.add(cand);
      renames.set(name, cand);
    }

    const f = context.factory;
    const shadowed: Set<string>[] = [];
    const activeRename = (name: string): string | undefined => {
      const target = renames.get(name);
      if (!target) return undefined;
      for (let i = shadowed.length - 1; i >= 0; i--) {
        if (shadowed[i]!.has(name)) return undefined;
      }
      return target;
    };

    const collectDirectBlockDecls = (stmts: readonly ts.Statement[], out: Set<string>): void => {
      for (const st of stmts) {
        if (ts.isVariableStatement(st) && (st.declarationList.flags & ts.NodeFlags.BlockScoped) !== 0) {
          for (const d of st.declarationList.declarations) collectBindingIdentifiers(d.name, out);
        } else if (ts.isFunctionDeclaration(st) && st.name) {
          out.add(st.name.text);
        } else if (ts.isClassDeclaration(st) && st.name) {
          out.add(st.name.text);
        }
      }
    };

    const collectFnBodyHoistedVars = (node: ts.Node, out: Set<string>): void => {
      if (
        ts.isFunctionLike(node) ||
        ts.isClassDeclaration(node) ||
        ts.isClassExpression(node) ||
        ts.isClassStaticBlockDeclaration(node)
      ) {
        return;
      }
      if (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.BlockScoped) === 0) {
        for (const d of node.declarations) collectBindingIdentifiers(d.name, out);
      }
      ts.forEachChild(node, (c) => collectFnBodyHoistedVars(c, out));
    };

    const renameBindingName = (b: ts.BindingName): ts.BindingName => {
      if (ts.isIdentifier(b)) {
        const rn = activeRename(b.text);
        return rn ? f.createIdentifier(rn) : b;
      }
      if (ts.isObjectBindingPattern(b)) {
        return f.updateObjectBindingPattern(
          b,
          b.elements.map((el) => {
            const propName =
              el.propertyName && ts.isComputedPropertyName(el.propertyName)
                ? f.updateComputedPropertyName(
                    el.propertyName,
                    ts.visitNode(el.propertyName.expression, visit) as ts.Expression,
                  )
                : el.propertyName;
            const init = el.initializer
              ? (ts.visitNode(el.initializer, visit) as ts.Expression)
              : undefined;
            if (!el.propertyName && ts.isIdentifier(el.name)) {
              const rn = activeRename(el.name.text);
              if (rn) {
                return f.updateBindingElement(el, el.dotDotDotToken, el.name, f.createIdentifier(rn), init);
              }
            }
            return f.updateBindingElement(el, el.dotDotDotToken, propName, renameBindingName(el.name), init);
          }),
        );
      }
      return f.updateArrayBindingPattern(
        b,
        b.elements.map((el) => {
          if (!ts.isBindingElement(el)) return el;
          const init = el.initializer
            ? (ts.visitNode(el.initializer, visit) as ts.Expression)
            : undefined;
          return f.updateBindingElement(el, el.dotDotDotToken, el.propertyName, renameBindingName(el.name), init);
        }),
      );
    };

    const visitShadowedBindingName = (b: ts.BindingName): ts.BindingName => {
      if (ts.isIdentifier(b)) return b;
      if (ts.isObjectBindingPattern(b)) {
        return f.updateObjectBindingPattern(
          b,
          b.elements.map((el) => {
            const propName =
              el.propertyName && ts.isComputedPropertyName(el.propertyName)
                ? f.updateComputedPropertyName(
                    el.propertyName,
                    ts.visitNode(el.propertyName.expression, visit) as ts.Expression,
                  )
                : el.propertyName;
            const init = el.initializer
              ? (ts.visitNode(el.initializer, visit) as ts.Expression)
              : undefined;
            return f.updateBindingElement(
              el,
              el.dotDotDotToken,
              propName,
              visitShadowedBindingName(el.name),
              init,
            );
          }),
        );
      }
      return f.updateArrayBindingPattern(
        b,
        b.elements.map((el) => {
          if (!ts.isBindingElement(el)) return el;
          const init = el.initializer
            ? (ts.visitNode(el.initializer, visit) as ts.Expression)
            : undefined;
          return f.updateBindingElement(
            el,
            el.dotDotDotToken,
            el.propertyName,
            visitShadowedBindingName(el.name),
            init,
          );
        }),
      );
    };

    let fnDepth = 0;

    const visitClassNode = <T extends ts.ClassDeclaration | ts.ClassExpression>(
      node: T,
      shadowOwnName: boolean,
    ): T => {
      const cShadow = new Set<string>();
      if (shadowOwnName && node.name) cShadow.add(node.name.text);
      shadowed.push(cShadow);
      fnDepth += 1;
      try {
        const visitMember = (m: ts.ClassElement): ts.ClassElement => {
          if (ts.isPropertyDeclaration(m)) {
            const mName = ts.isComputedPropertyName(m.name)
              ? f.updateComputedPropertyName(m.name, ts.visitNode(m.name.expression, visit) as ts.Expression)
              : m.name;
            const init = m.initializer ? (ts.visitNode(m.initializer, visit) as ts.Expression) : undefined;
            return f.updatePropertyDeclaration(m, m.modifiers, mName, m.questionToken ?? m.exclamationToken, m.type, init);
          }
          return ts.visitNode(m, visit) as ts.ClassElement;
        };
        const newHeritage = node.heritageClauses
          ? node.heritageClauses.map((hc) => ts.visitNode(hc, visit) as ts.HeritageClause)
          : undefined;
        const newMembers = node.members.map(visitMember);
        return (
          ts.isClassDeclaration(node)
            ? f.updateClassDeclaration(node, node.modifiers, node.name, node.typeParameters, newHeritage, newMembers)
            : f.updateClassExpression(node, node.modifiers, node.name, node.typeParameters, newHeritage, newMembers)
        ) as T;
      } finally {
        fnDepth -= 1;
        shadowed.pop();
      }
    };

    const visit = (node: ts.Node): ts.Node => {
      if (ts.isExpressionWithTypeArguments(node)) {
        return f.updateExpressionWithTypeArguments(
          node,
          ts.visitNode(node.expression, visit) as ts.LeftHandSideExpression,
          node.typeArguments,
        );
      }
      if (
        ts.isTypeNode(node) ||
        ts.isTypeAliasDeclaration(node) ||
        ts.isInterfaceDeclaration(node) ||
        ts.isTypeParameterDeclaration(node)
      ) {
        return node;
      }
      if (ts.isIdentifier(node)) {
        const rn = activeRename(node.text);
        return rn ? f.createIdentifier(rn) : node;
      }
      if (ts.isPropertyAccessExpression(node)) {
        return f.updatePropertyAccessExpression(
          node,
          ts.visitNode(node.expression, visit) as ts.Expression,
          node.name,
        );
      }
      if (ts.isPropertyAssignment(node)) {
        const name = ts.isComputedPropertyName(node.name)
          ? f.updateComputedPropertyName(node.name, ts.visitNode(node.name.expression, visit) as ts.Expression)
          : node.name;
        return f.updatePropertyAssignment(node, name, ts.visitNode(node.initializer, visit) as ts.Expression);
      }
      if (ts.isShorthandPropertyAssignment(node)) {
        const rn = activeRename(node.name.text);
        if (rn) {
          const val = node.objectAssignmentInitializer
            ? f.createBinaryExpression(
                f.createIdentifier(rn),
                ts.SyntaxKind.EqualsToken,
                ts.visitNode(node.objectAssignmentInitializer, visit) as ts.Expression,
              )
            : f.createIdentifier(rn);
          return f.createPropertyAssignment(node.name, val);
        }
        return ts.visitEachChild(node, visit, context);
      }
      if (ts.isLabeledStatement(node)) {
        return f.updateLabeledStatement(node, node.label, ts.visitNode(node.statement, visit) as ts.Statement);
      }
      if (ts.isJsxAttribute(node)) {
        const newInit = node.initializer
          ? (ts.visitNode(node.initializer, visit) as ts.JsxAttributeValue)
          : undefined;
        return newInit === node.initializer ? node : f.updateJsxAttribute(node, node.name, newInit);
      }
      if (ts.isJsxOpeningElement(node)) {
        const newTag =
          ts.isIdentifier(node.tagName) && /^[a-z]/.test(node.tagName.text)
            ? node.tagName
            : (ts.visitNode(node.tagName, visit) as ts.JsxTagNameExpression);
        const newAttrs = ts.visitNode(node.attributes, visit) as ts.JsxAttributes;
        return newTag === node.tagName && newAttrs === node.attributes
          ? node
          : f.updateJsxOpeningElement(node, newTag, node.typeArguments, newAttrs);
      }
      if (ts.isJsxSelfClosingElement(node)) {
        const newTag =
          ts.isIdentifier(node.tagName) && /^[a-z]/.test(node.tagName.text)
            ? node.tagName
            : (ts.visitNode(node.tagName, visit) as ts.JsxTagNameExpression);
        const newAttrs = ts.visitNode(node.attributes, visit) as ts.JsxAttributes;
        return newTag === node.tagName && newAttrs === node.attributes
          ? node
          : f.updateJsxSelfClosingElement(node, newTag, node.typeArguments, newAttrs);
      }
      if (ts.isJsxClosingElement(node)) {
        if (ts.isIdentifier(node.tagName) && /^[a-z]/.test(node.tagName.text)) return node;
        const newTag = ts.visitNode(node.tagName, visit) as ts.JsxTagNameExpression;
        return newTag === node.tagName ? node : f.updateJsxClosingElement(node, newTag);
      }
      if (ts.isBreakOrContinueStatement(node)) {
        return node;
      }
      if (
        ts.isFunctionDeclaration(node) ||
        ts.isFunctionExpression(node) ||
        ts.isArrowFunction(node) ||
        ts.isMethodDeclaration(node) ||
        ts.isGetAccessorDeclaration(node) ||
        ts.isSetAccessorDeclaration(node) ||
        ts.isConstructorDeclaration(node)
      ) {
        const computedName =
          (ts.isMethodDeclaration(node) ||
            ts.isGetAccessorDeclaration(node) ||
            ts.isSetAccessorDeclaration(node)) &&
          ts.isComputedPropertyName(node.name)
            ? f.updateComputedPropertyName(node.name, ts.visitNode(node.name.expression, visit) as ts.Expression)
            : undefined;
        const paramShadow = new Set<string>();
        if (ts.isFunctionExpression(node) && node.name) paramShadow.add(node.name.text);
        shadowed.push(paramShadow);
        fnDepth += 1;
        try {
          const newParams = node.parameters.map((p) => {
            const newName = visitShadowedBindingName(p.name);
            const newInit = p.initializer ? (ts.visitNode(p.initializer, visit) as ts.Expression) : undefined;
            collectBindingIdentifiers(p.name, paramShadow);
            if (newName === p.name && newInit === p.initializer) return p;
            return f.updateParameterDeclaration(
              p,
              p.modifiers,
              p.dotDotDotToken,
              newName,
              p.questionToken,
              p.type,
              newInit,
            );
          });
          const bodyShadow = new Set<string>();
          if (node.body) {
            collectFnBodyHoistedVars(node.body, bodyShadow);
            if (ts.isBlock(node.body)) collectDirectBlockDecls(node.body.statements, bodyShadow);
          }
          shadowed.push(bodyShadow);
          let newBody = node.body;
          try {
            if (node.body) {
              newBody = ts.isBlock(node.body)
                ? f.updateBlock(
                    node.body,
                    node.body.statements.map((st) => ts.visitNode(st, visit) as ts.Statement),
                  )
                : (ts.visitNode(node.body, visit) as ts.ConciseBody);
            }
          } finally {
            shadowed.pop();
          }
          if (ts.isArrowFunction(node)) {
            return f.updateArrowFunction(node, node.modifiers, node.typeParameters, newParams, node.type, node.equalsGreaterThanToken, newBody as ts.ConciseBody);
          }
          if (ts.isFunctionExpression(node)) {
            return f.updateFunctionExpression(node, node.modifiers, node.asteriskToken, node.name, node.typeParameters, newParams, node.type, newBody as ts.Block);
          }
          if (ts.isFunctionDeclaration(node)) {
            return f.updateFunctionDeclaration(node, node.modifiers, node.asteriskToken, node.name, node.typeParameters, newParams, node.type, newBody as ts.Block | undefined);
          }
          if (ts.isMethodDeclaration(node)) {
            return f.updateMethodDeclaration(node, node.modifiers, node.asteriskToken, computedName ?? node.name, node.questionToken, node.typeParameters, newParams, node.type, newBody as ts.Block | undefined);
          }
          if (ts.isGetAccessorDeclaration(node)) {
            return f.updateGetAccessorDeclaration(node, node.modifiers, computedName ?? node.name, newParams, node.type, newBody as ts.Block | undefined);
          }
          if (ts.isSetAccessorDeclaration(node)) {
            return f.updateSetAccessorDeclaration(node, node.modifiers, computedName ?? node.name, newParams, newBody as ts.Block | undefined);
          }
          if (ts.isConstructorDeclaration(node)) {
            return f.updateConstructorDeclaration(node, node.modifiers, newParams, newBody as ts.Block | undefined);
          }
          return node;
        } finally {
          fnDepth -= 1;
          shadowed.pop();
        }
      }
      if (ts.isBlock(node)) {
        const bShadow = new Set<string>();
        collectDirectBlockDecls(node.statements, bShadow);
        shadowed.push(bShadow);
        try {
          return f.updateBlock(
            node,
            node.statements.map((st) => ts.visitNode(st, visit) as ts.Statement),
          );
        } finally {
          shadowed.pop();
        }
      }
      if (ts.isCaseBlock(node)) {
        const cShadow = new Set<string>();
        for (const cl of node.clauses) collectDirectBlockDecls(cl.statements, cShadow);
        shadowed.push(cShadow);
        try {
          return f.updateCaseBlock(
            node,
            node.clauses.map((cl) => ts.visitNode(cl, visit) as ts.CaseOrDefaultClause),
          );
        } finally {
          shadowed.pop();
        }
      }
      if (ts.isCatchClause(node)) {
        const cShadow = new Set<string>();
        if (node.variableDeclaration) collectBindingIdentifiers(node.variableDeclaration.name, cShadow);
        shadowed.push(cShadow);
        try {
          const newVarDecl = node.variableDeclaration
            ? f.updateVariableDeclaration(
                node.variableDeclaration,
                visitShadowedBindingName(node.variableDeclaration.name),
                node.variableDeclaration.exclamationToken,
                node.variableDeclaration.type,
                node.variableDeclaration.initializer
                  ? (ts.visitNode(node.variableDeclaration.initializer, visit) as ts.Expression)
                  : undefined,
              )
            : undefined;
          return f.updateCatchClause(
            node,
            newVarDecl,
            ts.visitNode(node.block, visit) as ts.Block,
          );
        } finally {
          shadowed.pop();
        }
      }
      if (ts.isForStatement(node) || ts.isForInStatement(node) || ts.isForOfStatement(node)) {
        const lShadow = new Set<string>();
        if (node.initializer && ts.isVariableDeclarationList(node.initializer) && (node.initializer.flags & ts.NodeFlags.BlockScoped) !== 0) {
          for (const d of node.initializer.declarations) collectBindingIdentifiers(d.name, lShadow);
        }
        shadowed.push(lShadow);
        try {
          return ts.visitEachChild(node, visit, context);
        } finally {
          shadowed.pop();
        }
      }
      if (ts.isClassDeclaration(node) || ts.isClassExpression(node)) {
        return visitClassNode(node, true);
      }
      if (ts.isVariableDeclarationList(node)) {
        const isModuleHoistedVar = isEsm && fnDepth === 0 && (node.flags & ts.NodeFlags.BlockScoped) === 0;
        const newDecls = node.declarations.map((d) => {
          const newInit = d.initializer ? (ts.visitNode(d.initializer, visit) as ts.Expression) : undefined;
          const newName = isModuleHoistedVar ? renameBindingName(d.name) : visitShadowedBindingName(d.name);
          return f.updateVariableDeclaration(d, newName, d.exclamationToken, d.type, newInit);
        });
        return f.updateVariableDeclarationList(node, newDecls);
      }
      if (ts.isVariableDeclaration(node)) {
        const init = node.initializer ? (ts.visitNode(node.initializer, visit) as ts.Expression) : undefined;
        return f.updateVariableDeclaration(node, visitShadowedBindingName(node.name), node.exclamationToken, node.type, init);
      }
      return ts.visitEachChild(node, visit, context);
    };

    const stripExportModifiers = (
      mods: readonly ts.ModifierLike[] | undefined,
    ): { rest: ts.ModifierLike[] | undefined; hasExport: boolean; hasDefault: boolean } => {
      if (!mods) return { rest: undefined, hasExport: false, hasDefault: false };
      let hasExport = false;
      let hasDefault = false;
      const kept: ts.ModifierLike[] = [];
      for (const m of mods) {
        if (m.kind === ts.SyntaxKind.ExportKeyword) hasExport = true;
        else if (m.kind === ts.SyntaxKind.DefaultKeyword) hasDefault = true;
        else kept.push(m);
      }
      return { rest: kept.length > 0 ? kept : undefined, hasExport, hasDefault };
    };

    const extraExports: ts.Statement[] = [];
    const newStmts: ts.Statement[] = [];

    for (const stmt of sf.statements) {
      if (ts.isVariableStatement(stmt) && ((stmt.declarationList.flags & ts.NodeFlags.BlockScoped) !== 0 || isEsm)) {
        const ids = new Set<string>();
        for (const d of stmt.declarationList.declarations) collectBindingIdentifiers(d.name, ids);
        const hits = [...ids].filter((id) => renames.has(id));
        const newDecls = stmt.declarationList.declarations.map((d) => {
          const newInit = d.initializer ? (ts.visitNode(d.initializer, visit) as ts.Expression) : undefined;
          return f.updateVariableDeclaration(d, renameBindingName(d.name), d.exclamationToken, d.type, newInit);
        });
        const newList = f.updateVariableDeclarationList(stmt.declarationList, newDecls);
        if (hits.length > 0) {
          const { rest, hasExport } = stripExportModifiers(stmt.modifiers);
          newStmts.push(f.updateVariableStatement(stmt, rest, newList));
          if (hasExport) {
            const specs = [...ids].map((orig) => {
              const rn = renames.get(orig);
              return rn
                ? f.createExportSpecifier(false, f.createIdentifier(rn), f.createIdentifier(orig))
                : f.createExportSpecifier(false, undefined, f.createIdentifier(orig));
            });
            extraExports.push(f.createExportDeclaration(undefined, false, f.createNamedExports(specs)));
          }
        } else {
          newStmts.push(f.updateVariableStatement(stmt, stmt.modifiers, newList));
        }
        continue;
      }
      if (isEsm && ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body && renames.has(stmt.name.text)) {
        const orig = stmt.name.text;
        const rn = renames.get(orig)!;
        const { rest, hasExport, hasDefault } = stripExportModifiers(stmt.modifiers);
        const visited = visit(stmt) as ts.FunctionDeclaration;
        newStmts.push(
          f.updateFunctionDeclaration(
            visited,
            rest,
            visited.asteriskToken,
            f.createIdentifier(rn),
            visited.typeParameters,
            visited.parameters,
            visited.type,
            visited.body,
          ),
        );
        if (hasExport && hasDefault) {
          extraExports.push(f.createExportAssignment(undefined, undefined, f.createIdentifier(rn)));
        } else if (hasExport) {
          extraExports.push(
            f.createExportDeclaration(
              undefined,
              false,
              f.createNamedExports([f.createExportSpecifier(false, f.createIdentifier(rn), f.createIdentifier(orig))]),
            ),
          );
        }
        continue;
      }
      if (ts.isClassDeclaration(stmt) && stmt.name && renames.has(stmt.name.text)) {
        const orig = stmt.name.text;
        const rn = renames.get(orig)!;
        const { rest, hasExport, hasDefault } = stripExportModifiers(stmt.modifiers);
        const visited = visitClassNode(stmt, false);
        newStmts.push(
          f.updateClassDeclaration(
            visited,
            rest,
            f.createIdentifier(rn),
            visited.typeParameters,
            visited.heritageClauses,
            visited.members,
          ),
        );
        if (hasExport && hasDefault) {
          extraExports.push(f.createExportAssignment(undefined, undefined, f.createIdentifier(rn)));
        } else if (hasExport) {
          extraExports.push(
            f.createExportDeclaration(
              undefined,
              false,
              f.createNamedExports([f.createExportSpecifier(false, f.createIdentifier(rn), f.createIdentifier(orig))]),
            ),
          );
        }
        continue;
      }
      if (ts.isImportDeclaration(stmt) && stmt.importClause && !stmt.importClause.isTypeOnly) {
        const cl = stmt.importClause;
        const newDef = cl.name && renames.has(cl.name.text) ? f.createIdentifier(renames.get(cl.name.text)!) : cl.name;
        let newNb = cl.namedBindings;
        if (newNb && ts.isNamespaceImport(newNb) && renames.has(newNb.name.text)) {
          newNb = f.updateNamespaceImport(newNb, f.createIdentifier(renames.get(newNb.name.text)!));
        } else if (newNb && ts.isNamedImports(newNb)) {
          newNb = f.updateNamedImports(
            newNb,
            newNb.elements.map((el) => {
              if (el.isTypeOnly || !renames.has(el.name.text)) return el;
              const rn = renames.get(el.name.text)!;
              return f.updateImportSpecifier(el, false, el.propertyName ?? el.name, f.createIdentifier(rn));
            }),
          );
        }
        newStmts.push(
          f.updateImportDeclaration(
            stmt,
            stmt.modifiers,
            f.updateImportClause(cl, cl.isTypeOnly, newDef, newNb),
            stmt.moduleSpecifier,
            stmt.attributes,
          ),
        );
        continue;
      }
      if (ts.isImportEqualsDeclaration(stmt) && !stmt.isTypeOnly && renames.has(stmt.name.text)) {
        newStmts.push(
          f.updateImportEqualsDeclaration(
            stmt,
            stmt.modifiers,
            false,
            f.createIdentifier(renames.get(stmt.name.text)!),
            stmt.moduleReference,
          ),
        );
        continue;
      }
      if (
        ts.isExportDeclaration(stmt) &&
        !stmt.isTypeOnly &&
        !stmt.moduleSpecifier &&
        stmt.exportClause &&
        ts.isNamedExports(stmt.exportClause)
      ) {
        const newEls = stmt.exportClause.elements.map((el) => {
          if (el.isTypeOnly) return el;
          const localId = el.propertyName ?? el.name;
          const rn = renames.get(localId.text);
          if (!rn) return el;
          return f.updateExportSpecifier(el, false, f.createIdentifier(rn), el.name);
        });
        newStmts.push(
          f.updateExportDeclaration(
            stmt,
            stmt.modifiers,
            false,
            f.updateNamedExports(stmt.exportClause, newEls),
            stmt.moduleSpecifier,
            stmt.attributes,
          ),
        );
        continue;
      }
      newStmts.push(ts.visitNode(stmt, visit) as ts.Statement);
    }

    return f.updateSourceFile(sf, [...newStmts, ...extraExports]);
  };
}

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
 *  the injected `__reproof_import_meta` binding and hygienically renaming any
 *  top-level bindings colliding with CJS wrapper parameters (`require`, `__filename`,
 *  `__dirname`, `module`, `exports`) so ESM modules run cleanly inside CJS wrappers. */
export function transpileToCommonJs(source: string, absPath: string): string {
  const { outputText } = ts.transpileModule(source, {
    fileName: absPath.replace(/\.[cm]js$/, ".js"),
    compilerOptions: {
      module: ts.ModuleKind.CommonJS,
      target: ts.ScriptTarget.ES2022,
      esModuleInterop: true,
      jsx: ts.JsxEmit.React,
    },
    transformers: { before: [makeRenameCjsWrapperCollisionsTransformer(absPath), rewriteImportMetaTransformer] },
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
    if (spec.startsWith("#")) {
      const hit = resolvePackageImports(spec, dir, { pkgRoot });
      if (hit.kind === "builtin") return realRequire(hit.spec);
      return loadModuleFile(hit.entryFile, hit.pkgDir);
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
      if (e === "node_modules" || e.startsWith(".") || /^(?:__tests__|__mocks__|__fixtures__)$/i.test(e)) continue;
      const p = join(dir, e);
      if (isDir(p)) walk(p, depth + 1);
      else if (/\.(js|mjs|ts)$/.test(e) && !e.endsWith(".d.ts") && !/[._-](?:test|tests|spec|specs)\.[cm]?[jt]sx?$/i.test(e)) {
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
