// Parent-side static module bundler + zero-permission subprocess executor.
//
// Untrusted target code (PR before/after files and their dependencies) NEVER
// executes in the host Node.js process for counterexample search or fuzzing.
// Instead:
//   1. The parent statically desugars, transpiles, and bundles all required
//      modules to CommonJS without executing any target code.
//   2. The parent spawns an isolated child `node --permission` process with:
//        - `env: {}` (zero host secrets / GITHUB_TOKEN / credentials)
//        - zero `--allow-fs-read`, `--allow-fs-write`, `--allow-child-process`,
//          `--allow-worker`, `--allow-addons`, `--allow-net` permissions
//        - locked-down `Module._load` allowing only pure Node built-ins
//        - deleted `fetch` / `WebSocket` / `XMLHttpRequest`
//        - hard wall-clock timeout with SIGKILL
//   3. If the Node permission model is unavailable, execution fails closed
//      (never falls back to in-process `new Function`).
import { spawn, spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { existsSync, readFileSync, statSync } from "node:fs";
import { isBuiltin } from "node:module";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { desugarClasses } from "./desugar-classes.js";
import {
  isSafeNodeBuiltin,
  makeImportMeta,
  normalizeBuiltinSpecifier,
  resolveLibrary,
  resolveReflectMetadataEntry,
  SAFE_NODE_BUILTINS,
  transpileToCommonJs,
  tryResolveFileCandidate,
} from "./libload.js";
import { resolveTsConfigPathTargets, type VirtualFileReader } from "./resolve-types.js";
import type { BundledModule, ModuleBundle, SandboxJob } from "./sandbox-worker.js";

function makeResultMarker(): string {
  return `__REPROOF_SANDBOX_RESULT_${randomBytes(16).toString("hex")}__:`;
}

let cachedPermFlag: string | null | undefined;
let cachedWorkerCode: string | undefined;

function detectPermissionFlag(): string {
  if (cachedPermFlag !== undefined) {
    if (cachedPermFlag === null) {
      throw new Error("Node.js permission model (--permission) is required for sandboxed JS evaluation");
    }
    return cachedPermFlag;
  }
  for (const flag of ["--permission", "--experimental-permission"]) {
    const res = spawnSync(process.execPath, [flag, "-e", "process.exit(0)"], {
      env: {},
      stdio: "ignore",
      timeout: 3000,
    });
    if (!res.error && res.status === 0) {
      cachedPermFlag = flag;
      return flag;
    }
  }
  cachedPermFlag = null;
  throw new Error("Node.js permission model (--permission) is required for sandboxed JS evaluation");
}

function getWorkerCode(): string {
  if (cachedWorkerCode !== undefined) return cachedWorkerCode;
  const selfDir = dirname(fileURLToPath(import.meta.url));
  const jsPath = resolve(selfDir, "sandbox-worker.js");
  const tsPath = resolve(selfDir, "sandbox-worker.ts");
  let srcPath: string;
  if (existsSync(jsPath)) srcPath = jsPath;
  else if (existsSync(tsPath)) srcPath = tsPath;
  else throw new Error(`reproof sandbox worker not found at ${jsPath} or ${tsPath}`);
  const raw = readFileSync(srcPath, "utf8");
  cachedWorkerCode = transpileToCommonJs(raw, srcPath);
  return cachedWorkerCode;
}

function readDiskFile(absPath: string): string | null {
  try {
    if (!statSync(absPath).isFile()) return null;
    return readFileSync(absPath, "utf8");
  } catch {
    return null;
  }
}

function extractRequireSpecifiers(cjsCode: string, fileName: string): string[] {
  const sf = ts.createSourceFile(fileName, cjsCode, ts.ScriptTarget.ES2022, false, ts.ScriptKind.JS);
  const specs = new Set<string>();
  const visit = (node: ts.Node): void => {
    if (
      ts.isCallExpression(node) &&
      ts.isIdentifier(node.expression) &&
      node.expression.text === "require" &&
      node.arguments.length >= 1
    ) {
      const arg = node.arguments[0]!;
      if (ts.isStringLiteral(arg) || ts.isNoSubstitutionTemplateLiteral(arg)) {
        specs.add(arg.text);
      }
    }
    ts.forEachChild(node, visit);
  };
  visit(sf);
  return [...specs];
}

function tryResolveVirtualLocal(
  baseAbs: string,
  readFile: VirtualFileReader,
): { filePath: string; text: string } | undefined {
  const stripped =
    baseAbs.endsWith(".js")
      ? baseAbs.slice(0, -3)
      : baseAbs.endsWith(".mjs") || baseAbs.endsWith(".cjs")
        ? baseAbs.slice(0, -4)
        : undefined;
  const candidates = [
    ...(stripped
      ? [`${stripped}.ts`, `${stripped}.tsx`, `${stripped}.mts`, `${stripped}.cts`]
      : []),
    baseAbs,
    `${baseAbs}.ts`,
    `${baseAbs}.tsx`,
    `${baseAbs}.mts`,
    `${baseAbs}.cts`,
    `${baseAbs}.js`,
    `${baseAbs}.mjs`,
    `${baseAbs}.cjs`,
    resolve(baseAbs, "index.ts"),
    resolve(baseAbs, "index.tsx"),
    resolve(baseAbs, "index.js"),
    resolve(baseAbs, "index.cjs"),
    resolve(baseAbs, "index.mjs"),
  ];
  for (const c of candidates) {
    const text = readFile(c);
    if (text !== null) return { filePath: c, text };
  }
  return undefined;
}

export interface BundleOptions {
  entryName?: string;
  desugarMode: "always" | "class-method-only";
  resolveDir?: string;
  readFile?: VirtualFileReader;
}

/** Statically collect and transpile the entry module plus all transitively
 *  imported local modules, tsconfig-aliased modules, and installed library
 *  modules WITHOUT executing a single line of target code. */
export function collectTranspiledBundle(
  entrySource: string,
  entryFilePath: string,
  opts: BundleOptions,
): ModuleBundle {
  const abs = resolve(entryFilePath);
  const readFile = opts.readFile ?? readDiskFile;
  const rootResolveDir = opts.resolveDir ? resolve(opts.resolveDir) : dirname(abs);

  let effectiveSource = entrySource;
  const shouldDesugar =
    opts.entryName &&
    (opts.desugarMode === "always" || opts.entryName.includes("__"));
  if (shouldDesugar && opts.entryName) {
    const dirs = opts.resolveDir ? [rootResolveDir, dirname(abs)] : [dirname(abs)];
    try {
      effectiveSource = desugarClasses(
        entrySource,
        abs,
        opts.entryName,
        (_node, msg) => {
          throw new Error(msg);
        },
        { resolveDirs: dirs, readFile },
      ).source;
    } catch {
      effectiveSource = entrySource;
    }
  }

  const modules: Record<string, BundledModule> = {};
  const resolveMap: Record<string, Record<string, { target: string } | { error: string }>> = {};

  const addModule = (
    modAbs: string,
    rawSource: string,
    isEntry: boolean,
    fromPackage: boolean,
    modResolveDir?: string,
  ): void => {
    if (Object.prototype.hasOwnProperty.call(modules, modAbs)) return;
    if (modAbs.endsWith(".json")) {
      modules[modAbs] = {
        code: rawSource,
        isJson: true,
        dir: dirname(modAbs),
        importMeta: makeImportMeta(modAbs),
      };
      return;
    }
    const exposeEntry =
      isEntry && opts.entryName && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(opts.entryName)
        ? `\nif (typeof exports[${JSON.stringify(opts.entryName)}] === "undefined") { try { if (typeof ${opts.entryName} === "function") exports[${JSON.stringify(opts.entryName)}] = ${opts.entryName}; } catch (_) {} }\n`
        : "";
    const cjsCode = `${transpileToCommonJs(rawSource, modAbs)}${exposeEntry}`;
    modules[modAbs] = {
      code: cjsCode,
      dir: dirname(modAbs),
      importMeta: makeImportMeta(modAbs),
    };
    const perFile: Record<string, { target: string } | { error: string }> = {};
    resolveMap[modAbs] = perFile;

    const dir = modResolveDir ?? dirname(modAbs);
    const specs = extractRequireSpecifiers(cjsCode, modAbs);
    for (const spec of specs) {
      const norm = normalizeBuiltinSpecifier(spec);
      if (norm === "module" || isSafeNodeBuiltin(spec)) continue;
      if (spec.startsWith("node:") || isBuiltin(spec)) {
        perFile[spec] = { error: `blocked unsafe Node builtin '${spec}'` };
        continue;
      }
      if (spec.startsWith("./") || spec.startsWith("../") || spec === "." || spec === "..") {
        if (fromPackage) {
          const hitFile = tryResolveFileCandidate(resolve(dir, spec));
          if (hitFile) {
            const text = readDiskFile(hitFile);
            if (text !== null) {
              perFile[spec] = { target: hitFile };
              addModule(hitFile, text, false, true);
              continue;
            }
          }
        } else {
          const hit = tryResolveVirtualLocal(resolve(dir, spec), readFile);
          if (hit) {
            perFile[spec] = { target: hit.filePath };
            addModule(hit.filePath, hit.text, false, false);
            continue;
          }
        }
        perFile[spec] = { error: `cannot resolve relative import '${spec}' from '${dir}'` };
        continue;
      }
      if (spec.startsWith("/")) {
        perFile[spec] = { error: `blocked absolute import '${spec}'` };
        continue;
      }

      // Bare / package specifier: try installed library first, then tsconfig paths.
      let resolvedPkg: { pkgDir: string; entryFile: string } | undefined;
      let pkgErr: string | undefined;
      try {
        resolvedPkg = resolveLibrary(spec, dir);
      } catch (e) {
        pkgErr = e instanceof Error ? e.message : String(e);
      }
      if (resolvedPkg) {
        const text = readDiskFile(resolvedPkg.entryFile);
        if (text !== null) {
          perFile[spec] = { target: resolvedPkg.entryFile };
          addModule(resolvedPkg.entryFile, text, false, true);
          continue;
        }
      }
      const { pathTargets, baseUrlTargets } = resolveTsConfigPathTargets(dir, spec, fromPackage ? readDiskFile : readFile);
      let matchedTsConfig = false;
      for (const target of [...pathTargets, ...baseUrlTargets]) {
        const hit = tryResolveVirtualLocal(target, fromPackage ? readDiskFile : readFile);
        if (hit) {
          perFile[spec] = { target: hit.filePath };
          addModule(hit.filePath, hit.text, false, fromPackage);
          matchedTsConfig = true;
          break;
        }
      }
      if (!matchedTsConfig) {
        perFile[spec] = { error: pkgErr ?? `cannot resolve module '${spec}' from '${dir}'` };
      }
    }
  };

  addModule(abs, effectiveSource, true, false, rootResolveDir);

  let reflectSource: string | undefined;
  const reflectEntry = resolveReflectMetadataEntry(rootResolveDir);
  if (reflectEntry) {
    reflectSource = readDiskFile(reflectEntry) ?? undefined;
  }

  return { entryAbs: abs, modules, resolveMap, reflectSource };
}

// Bootstrap executed inside `node --permission` with `env: {}` and zero
// filesystem/process/worker/addon/net permissions.
//
// The per-invocation 128-bit CSPRNG result marker is passed on line 1 of stdin
// (never as a static string, never in process.argv, never inside msg) so
// untrusted code cannot forge IPC verdicts even if it reaches child stdout.
const SANDBOX_BOOTSTRAP = `
"use strict";
const Module = require("node:module");
const vm = require("node:vm");
const SAFE_NAMES = ${JSON.stringify([...SAFE_NODE_BUILTINS])};
const safeBuiltins = Object.create(null);
for (const name of SAFE_NAMES) {
  safeBuiltins[name] = require("node:" + name);
}
const writeOut = process.stdout.write.bind(process.stdout);
const realExit = typeof process.reallyExit === "function"
  ? process.reallyExit.bind(process)
  : process.exit.bind(process);
const nodeVersion = process.versions.node;
const platform = process.platform;
const arch = process.arch;

const blockedLoad = function blockedLoad(request) {
  const norm = typeof request === "string" && request.startsWith("node:") ? request.slice(5) : request;
  if (Object.prototype.hasOwnProperty.call(safeBuiltins, norm)) {
    return safeBuiltins[norm];
  }
  const err = new Error("Module '" + String(request) + "' is blocked inside reproof sandbox");
  err.code = "ERR_SANDBOX_BLOCKED";
  throw err;
};
Object.defineProperty(Module, "_load", { value: blockedLoad, configurable: false, writable: false });
for (const modProp of ["createRequire", "register", "registerHooks", "syncBuiltinESMExports", "findSourceMap"]) {
  try { Object.defineProperty(Module, modProp, { value: undefined, configurable: false, writable: false }); } catch (_) {}
}

for (const g of ["fetch", "WebSocket", "XMLHttpRequest", "EventSource"]) {
  try { delete globalThis[g]; } catch (_) {}
  try { Object.defineProperty(globalThis, g, { value: undefined, configurable: false, writable: false }); } catch (_) {}
}

const lockProcessSurface = () => {
  try { process.argv.length = 0; } catch (_) {}
  try { Object.defineProperty(process, "argv", { value: Object.freeze([]), configurable: false, writable: false }); } catch (_) {}
  try { Object.defineProperty(process, "execArgv", { value: Object.freeze([]), configurable: false, writable: false }); } catch (_) {}
  const procProto = Object.getPrototypeOf(process);
  for (const prop of [
    "getBuiltinModule",
    "binding",
    "_linkedBinding",
    "dlopen",
    "kill",
    "abort",
    "exit",
    "reallyExit",
    "setuid",
    "setgid",
    "seteuid",
    "setegid",
    "setgroups",
    "initgroups",
    "umask",
    "openStdin",
    "mainModule",
    "loadEnvFile",
  ]) {
    try { delete process[prop]; } catch (_) {}
    try { Object.defineProperty(process, prop, { value: undefined, configurable: false, writable: false }); } catch (_) {}
    if (procProto && prop in procProto) {
      try { delete procProto[prop]; } catch (_) {}
      try { Object.defineProperty(procProto, prop, { value: undefined, configurable: false, writable: false }); } catch (_) {}
    }
  }
};

process.on("unhandledRejection", () => {});

const chunks = [];
process.stdin.on("data", (c) => chunks.push(c));
process.stdin.on("end", async () => {
  const raw = Buffer.concat(chunks).toString("utf8");
  const nl = raw.indexOf("\\n");
  if (nl < 0) realExit(1);
  const resultMarker = raw.slice(0, nl);
  const bodyJson = raw.slice(nl + 1);
  lockProcessSurface();
  try {
    const msg = JSON.parse(bodyJson);
    const mod = { exports: {} };
    const fn = new Function("exports", "module", msg.workerCode);
    fn(mod.exports, mod);
    const res = await mod.exports.runSandboxJob(msg.job, {
      vm,
      safeBuiltins,
      safeBuiltinNames: SAFE_NAMES,
      nodeVersion,
      platform,
      arch,
    });
    writeOut("\\n" + resultMarker + JSON.stringify(res) + "\\n");
    realExit(0);
  } catch (err) {
    const out = { ok: false, error: err && err.message ? err.message : String(err) };
    writeOut("\\n" + resultMarker + JSON.stringify(out) + "\\n");
    realExit(0);
  }
});
`;

function parseMarkerLine(stdout: string, marker: string): unknown {
  const idx = stdout.lastIndexOf(marker);
  if (idx < 0) return undefined;
  const tail = stdout.slice(idx + marker.length);
  const nl = tail.indexOf("\n");
  const jsonText = nl >= 0 ? tail.slice(0, nl) : tail;
  return JSON.parse(jsonText);
}

export function runSandboxSync<T>(job: SandboxJob, timeoutMs = 10000): T {
  const permFlag = detectPermissionFlag();
  const workerCode = getWorkerCode();
  const marker = makeResultMarker();
  const input = `${marker}\n${JSON.stringify({ workerCode, job })}`;
  const res = spawnSync(process.execPath, [permFlag, "-e", SANDBOX_BOOTSTRAP], {
    input,
    env: {},
    encoding: "utf8",
    timeout: timeoutMs,
    killSignal: "SIGKILL",
    maxBuffer: 16 * 1024 * 1024,
  });
  if (res.error) {
    throw new Error(`sandboxed execution failed: ${res.error.message}`);
  }
  const parsed = parseMarkerLine(res.stdout ?? "", marker);
  if (parsed === undefined) {
    throw new Error(`sandboxed execution exited (${res.status ?? res.signal}) without result: ${(res.stderr ?? "").trim()}`);
  }
  return parsed as T;
}

export function runSandboxAsync<T>(job: SandboxJob, timeoutMs = 20000): Promise<T> {
  const permFlag = detectPermissionFlag();
  const workerCode = getWorkerCode();
  const marker = makeResultMarker();
  const input = `${marker}\n${JSON.stringify({ workerCode, job })}`;

  return new Promise<T>((resolvePromise, rejectPromise) => {
    const child = spawn(process.execPath, [permFlag, "-e", SANDBOX_BOOTSTRAP], {
      env: {},
      stdio: ["pipe", "pipe", "pipe"],
    });
    const outChunks: Buffer[] = [];
    const errChunks: Buffer[] = [];
    let settled = false;

    const finish = (fn: () => void): void => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      fn();
    };

    const timer = setTimeout(() => {
      child.kill("SIGKILL");
      finish(() => rejectPromise(new Error(`sandboxed execution timed out after ${timeoutMs}ms`)));
    }, timeoutMs);
    timer.unref?.();

    child.stdout.on("data", (chunk: Buffer) => outChunks.push(chunk));
    child.stderr.on("data", (chunk: Buffer) => errChunks.push(chunk));
    child.on("error", (err) => {
      finish(() => rejectPromise(new Error(`sandboxed execution failed: ${err.message}`)));
    });
    child.on("close", (code, signal) => {
      const stdout = Buffer.concat(outChunks).toString("utf8");
      const stderr = Buffer.concat(errChunks).toString("utf8");
      try {
        const parsed = parseMarkerLine(stdout, marker);
        if (parsed !== undefined) {
          finish(() => resolvePromise(parsed as T));
          return;
        }
      } catch (e) {
        finish(() => rejectPromise(e instanceof Error ? e : new Error(String(e))));
        return;
      }
      finish(() =>
        rejectPromise(
          new Error(`sandboxed execution exited (${code ?? signal}) without result: ${stderr.trim()}`),
        ),
      );
    });

    child.stdin.on("error", () => {});
    child.stdin.end(input, "utf8");
  });
}
