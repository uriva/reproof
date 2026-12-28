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
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";

export class LibraryLoadError extends Error {}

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

function entryFromPackageJson(pkgDir: string): string | undefined {
  const pjPath = join(pkgDir, "package.json");
  if (!isFile(pjPath)) return undefined;
  let pj: any;
  try {
    pj = JSON.parse(readFileSync(pjPath, "utf8"));
  } catch {
    return undefined;
  }
  const pick = (v: unknown): string | undefined => {
    if (typeof v === "string") return v;
    if (v && typeof v === "object") {
      const o = v as Record<string, unknown>;
      return pick(o.import ?? o.module ?? o.require ?? o.default ?? o.types);
    }
    return undefined;
  };
  const fromExports = pj.exports ? pick(typeof pj.exports === "object" && "." in pj.exports ? pj.exports["."] : undefined) : undefined;
  const cand = fromExports ?? pick(pj.module) ?? pick(pj.main);
  if (!cand || cand.endsWith(".d.ts")) return undefined;
  const abs = resolve(pkgDir, cand);
  if (isFile(abs)) return abs;
  if (isDir(abs) && isFile(join(abs, "index.js"))) return join(abs, "index.js");
  return undefined;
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

function denoCachePackage(name: string, version?: string): ResolvedPackage | undefined {
  const base = join(homedir(), ".cache", "deno", "npm", "registry.npmjs.org", ...name.split("/"));
  if (!isDir(base)) return undefined;
  const versions = readdirSync(base)
    .filter((v) => isDir(join(base, v)))
    .sort((a, b) => compareVersions(b, a));
  const wanted = version ? versions.filter((v) => v === version) : versions;
  for (const v of wanted) {
    const pkgDir = join(base, v);
    const entry =
      entryFromPackageJson(pkgDir) ??
      [
        join(pkgDir, "esm", "src", "index.js"),
        join(pkgDir, "esm", "index.js"),
        join(pkgDir, "src", "index.ts"),
        join(pkgDir, "index.js"),
      ].find(isFile);
    if (entry) return { pkgDir, entryFile: entry };
  }
  return undefined;
}

function splitSpecifier(spec: string): { name: string; subpath: string } {
  const parts = spec.split("/");
  if (spec.startsWith("@")) return { name: parts.slice(0, 2).join("/"), subpath: parts.slice(2).join("/") };
  return { name: parts[0]!, subpath: parts.slice(1).join("/") };
}

function nodeModulesPackage(name: string, fromDir: string): ResolvedPackage | undefined {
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
    const pkgDir = join(start, "node_modules", ...name.split("/"));
    if (isDir(pkgDir)) {
      const entry = entryFromPackageJson(pkgDir) ?? join(pkgDir, "index.js");
      if (isFile(entry)) return { pkgDir, entryFile: entry };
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
    return denoCachePackage(name, version) ?? nodeModulesPackage(name, fromDir) ?? fail("package is not installed; run your package manager's install first");
  }
  const { name, subpath } = splitSpecifier(spec);
  const nm = nodeModulesPackage(name, fromDir);
  if (subpath) {
    if (nm) {
      for (const cand of [join(nm.pkgDir, subpath), join(nm.pkgDir, subpath) + ".js", join(nm.pkgDir, subpath) + ".ts"]) {
        if (isFile(cand)) return { pkgDir: nm.pkgDir, entryFile: cand };
      }
    }
    const dc = denoCachePackage(name);
    if (dc) {
      for (const cand of [join(dc.pkgDir, subpath), join(dc.pkgDir, subpath) + ".js", join(dc.pkgDir, subpath) + ".ts"]) {
        if (isFile(cand)) return { pkgDir: dc.pkgDir, entryFile: cand };
      }
    }
    return fail(`subpath '${subpath}' not found in package '${name}'`);
  }
  return nm ?? denoCachePackage(name) ?? fail("package is not installed; run your package manager's install first");
}

// ---------------------------------------------------------------------------
// Synchronous CommonJS-style loader over the package's ESM/TS files.
// Relative imports are loaded recursively; bare specifiers resolve like
// resolveLibrary; node builtins delegate to the real require.
// ---------------------------------------------------------------------------

const moduleCache = new Map<string, Record<string, unknown>>();

function tryFile(base: string): string | undefined {
  for (const cand of [base, base + ".js", base + ".ts", base + ".mjs", join(base, "index.js"), join(base, "index.ts")]) {
    if (isFile(cand) && !cand.endsWith(".d.ts")) return cand;
  }
  return undefined;
}

function makeRequire(dir: string): (spec: string) => unknown {
  const realRequire = createRequire(join(dir, "__reproof__.js"));
  return (spec: string): unknown => {
    if (spec.startsWith(".") || spec.startsWith("/")) {
      const f = tryFile(resolve(dir, spec));
      if (!f) throw new LibraryLoadError(`cannot resolve relative import '${spec}' from '${dir}'`);
      return loadModuleFile(f);
    }
    if (spec.startsWith("node:") || isBuiltin(spec)) return realRequire(spec);
    const resolved = resolveLibrary(spec, dir);
    return loadModuleFile(resolved.entryFile);
  };
}

export function loadModuleFile(absPath: string): Record<string, unknown> {
  const cached = moduleCache.get(absPath);
  if (cached) return cached;
  const source = readFileSync(absPath, "utf8");
  const { outputText } = ts.transpileModule(source, {
    fileName: absPath.replace(/\.mjs$/, ".js"),
    compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022, esModuleInterop: true },
  });
  const mod: { exports: Record<string, unknown> } = { exports: {} };
  moduleCache.set(absPath, mod.exports);
  const fn = new Function("module", "exports", "require", "__dirname", "__filename", outputText);
  fn(mod, mod.exports, makeRequire(dirname(absPath)), dirname(absPath), absPath);
  return mod.exports;
}

export function loadLibraryExports(spec: string, fromDir: string): Record<string, unknown> {
  if (spec.startsWith("node:") || isBuiltin(spec)) {
    return createRequire(join(fromDir, "__reproof__.js"))(spec) as Record<string, unknown>;
  }
  const resolved = resolveLibrary(spec, fromDir);
  return loadModuleFile(resolved.entryFile);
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
  const resolved = resolveLibrary(spec, fromDir);
  const defFile = findDefiningFile(resolved.pkgDir, name);
  const candidates = [...new Set([defFile, resolved.entryFile].filter((x): x is string => !!x))];
  const errors: string[] = [];
  for (const f of candidates) {
    try {
      const exps = loadModuleFile(f);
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
