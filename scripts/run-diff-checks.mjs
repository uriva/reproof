// Unit and end-to-end integration tests for `reproof diff` (git-diff assurance mode).
// All fixtures are synthetic (zero real PII or external proprietary code).
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { collectUnverifiedDiagnostics } from "../dist/diagnostics.js";
import { desugarClasses } from "../dist/desugar-classes.js";
import {
  computeCongruentUnchangedCallers,
  computeCrossFileCoveredAddedCallables,
  extractChangedCallables,
  filterAuditableChangedFiles,
  isTestFilePath,
  resolveCrossFileImportReplacements,
} from "../dist/diff-extract.js";
import { fuzzSourcePair } from "../dist/fuzz.js";
import { loadLibraryExports } from "../dist/libload.js";
import { parseLeanAxioms } from "../dist/proof.js";
import { findLeanCwd, provePair } from "../dist/prove.js";
import {
  CrossFileTypeLoader,
  inferWorkspaceRoot,
  isPathWithinRoot,
  resolveAmbientGlobalDecls,
  resolveConstInitCrossFile,
  resolveEnumCrossFile,
  resolveLocalImportExport,
  resolveNamespaceMemberTypeCrossFile,
  resolvePackageDtsExport,
  resolveTsConfigPathTargets,
  resolveTsModuleFile,
} from "../dist/resolve-types.js";

const repoRoot = join(dirname(fileURLToPath(import.meta.url)), "..");
const cli = join(repoRoot, "dist", "cli.js");

let passed = 0;
let failed = 0;

async function test(name, fn) {
  try {
    await fn();
    passed += 1;
    console.log(`PASS (${name})`);
  } catch (err) {
    failed += 1;
    console.log(`FAIL (${name}): ${err instanceof Error ? err.message : String(err)}`);
  }
}

// ---------------------------------------------------------------------------
// 1. Unit tests
// ---------------------------------------------------------------------------

await test("unit: parseLeanAxioms distinguishes standard vs custom/sorry axioms", () => {
  const none = parseLeanAxioms("'old_f_equiv_new_f' does not depend on any axioms");
  assert.deepEqual(none.axioms, []);
  assert.deepEqual(none.customAxioms, []);

  const std = parseLeanAxioms("'old_f_equiv_new_f' depends on axioms: [propext, Classical.choice, Quot.sound]");
  assert.deepEqual(std.axioms, ["propext", "Classical.choice", "Quot.sound"]);
  assert.deepEqual(std.customAxioms, []);

  const bad = parseLeanAxioms("'old_f_equiv_new_f' depends on axioms: [propext, sorryAx, customTrust]");
  assert.deepEqual(bad.customAxioms, ["sorryAx", "customTrust"]);
});

await test("unit: multi-diagnostic AST collector reports ALL blockers without bailing at first error", () => {
  const srcBefore = `
import { RemoteStore } from "./remote-store";

export function syncPayload(raw: string, store: RemoteStore): number {
  const cache = new Map<string, number>();
  let retries = 0;
  while (retries < 2) {
    retries = cache.size;
  }
  try {
    const parsed = JSON.parse(raw);
    const weight = 1.5;
    cache.set("k", parsed.count * weight);
    store.persist(parsed.count);
    return cache.get("k") ?? 0;
  } catch (e) {
    throw e;
  } finally {
    cache.clear();
  }
}
`;
  const srcAfter = srcBefore.replace("retries < 2", "retries < 3");
  const reasons = collectUnverifiedDiagnostics(
    srcBefore,
    srcAfter,
    "src/sync.ts",
    "src/sync.ts",
    "syncPayload",
  );
  const constructs = reasons.map((r) => r.construct);
  assert.ok(constructs.some((c) => c === "try/finally"), `expected try/finally in ${JSON.stringify(constructs)}`);
  assert.ok(constructs.some((c) => c === "JSON.parse()"), `expected JSON.parse() in ${JSON.stringify(constructs)}`);
  assert.ok(constructs.some((c) => c === "new Map()"), `expected new Map() in ${JSON.stringify(constructs)}`);
  assert.ok(constructs.some((c) => c.includes("RemoteStore.persist")), `expected external class method RemoteStore.persist() in ${JSON.stringify(constructs)}`);
  assert.ok(constructs.some((c) => c === "while loop"), `expected while loop in ${JSON.stringify(constructs)}`);
  assert.ok(constructs.some((c) => c.includes("float literal")), `expected float literal in ${JSON.stringify(constructs)}`);
  assert.ok(reasons.length >= 6, `expected >= 6 itemized blockers, got ${reasons.length}`);
});

await test("unit: AST collector detects external class method via this.<field> inside a class", () => {
  const src = `
import type { RemoteRepo } from "./remote-repo";

export class SyncWorker {
  constructor(private readonly repo: RemoteRepo) {}
  run(raw: string): number {
    try {
      const parsed = JSON.parse(raw);
      this.repo.save(parsed);
      return 1;
    } catch {
      return 0;
    } finally {
      this.repo.save(raw);
    }
  }
}
`;
  const reasons = collectUnverifiedDiagnostics(src, src, "src/worker.ts", "src/worker.ts", "SyncWorker__run");
  const constructs = reasons.map((r) => r.construct);
  assert.ok(constructs.some((c) => c === "try/finally"));
  assert.ok(constructs.some((c) => c === "JSON.parse()"));
  assert.ok(constructs.some((c) => c.includes("RemoteRepo.save")), `got ${JSON.stringify(constructs)}`);
});

await test("unit: AST collector allows supported loop break/decrementing/multi-init/bounded-while and flags unsupported loops", () => {
  const supported = `
export function scanAll(text: string, xs: number[]): number {
  let acc = 0;
  for (const x of xs) {
    if (x < 0) break;
    acc += x;
  }
  for (let i = xs.length - 1; i >= 0; i--) {
    if (xs[i] === 0) break;
    acc += 1;
  }
  for (let i = 0, len = text.length; i < len; i++) {
    if (text.charCodeAt(i) === 59) break;
    acc += 1;
  }
  let pos = 0;
  while (pos < text.length) {
    if (text.charCodeAt(pos) === 32) break;
    pos++;
  }
  return acc + pos;
}
`;
  const okReasons = collectUnverifiedDiagnostics(supported, supported, "src/scan.ts", "src/scan.ts", "scanAll");
  assert.equal(okReasons.length, 0, `expected 0 blockers for supported loops, got ${JSON.stringify(okReasons)}`);

  const unsupported = `
export function badLoops(limit: number, step: number): number {
  let i = 0;
  while (i < limit) {
    i += step;
  }
  do {
    i++;
  } while (i < 5);
  outer: for (let k = 0; k < limit; k++) {
    if (k === 1) break outer;
  }
  for (let j = 0; j < limit; j++) {
    j--;
  }
  return i;
}
`;
  const badReasons = collectUnverifiedDiagnostics(unsupported, unsupported, "src/bad.ts", "src/bad.ts", "badLoops");
  const badConstructs = badReasons.map((r) => r.construct);
  assert.ok(badConstructs.includes("while loop"), `expected while loop in ${JSON.stringify(badConstructs)}`);
  assert.ok(badConstructs.includes("do-while loop"), `expected do-while loop in ${JSON.stringify(badConstructs)}`);
  assert.ok(badConstructs.includes("labeled break"), `expected labeled break in ${JSON.stringify(badConstructs)}`);
  assert.ok(badConstructs.includes("unstructured for loop"), `expected unstructured for loop in ${JSON.stringify(badConstructs)}`);
});

await test("unit: extractChangedCallables handles extract-function, class methods, renames, and const tables", () => {
  // Extract-function refactor: private helper added should NOT be falsely flagged.
  const extracted = extractChangedCallables({
    status: "M",
    beforePath: "src/price.ts",
    afterPath: "src/price.ts",
    beforeText: `export function price(qty: number): number { return qty * 3 + 5; }\nexport function untouched(x: number): number { return x; }\n`,
    afterText: `function sub(qty: number): number { return qty * 3; }\nexport function price(qty: number): number { return sub(qty) + 5; }\nexport function untouched(x: number): number { return x; }\n`,
  });
  assert.equal(extracted.length, 1);
  assert.equal(extracted[0].displayName, "price");
  assert.equal(extracted[0].changeKind, "modified");

  // Transitive const table change marks referencing function as modified.
  const constChanged = extractChangedCallables({
    status: "M",
    beforePath: "src/tax.ts",
    afterPath: "src/tax.ts",
    beforeText: `const TAX = 2;\nexport function total(x: number): number { return x + TAX; }\n`,
    afterText: `const TAX = 3;\nexport function total(x: number): number { return x + TAX; }\n`,
  });
  assert.equal(constChanged.length, 1);
  assert.equal(constChanged[0].displayName, "total");
  assert.equal(constChanged[0].changeKind, "modified");

  // Exported rename detection.
  const renamed = extractChangedCallables({
    status: "M",
    beforePath: "src/rename.ts",
    afterPath: "src/rename.ts",
    beforeText: `export function oldName(x: number): number { return x + 1; }\n`,
    afterText: `export function newName(x: number): number { return x + 1; }\n`,
  });
  assert.equal(renamed.length, 1);
  assert.equal(renamed[0].changeKind, "renamed");
  assert.equal(renamed[0].exported, true);
  assert.equal(renamed[0].beforeName, "oldName");
  assert.equal(renamed[0].afterName, "newName");

  // Unrelated 1-to-1 removed/added functions (even with identical signature) must NOT falsely pair as rename.
  const unrelatedOneToOne = extractChangedCallables({
    status: "M",
    beforePath: "src/unrelated.ts",
    afterPath: "src/unrelated.ts",
    beforeText: `export function keep(x: number): number { return x; }\nexport function oldCalc(x: number): number { return x * 3 + 7; }\n`,
    afterText: `export function keep(x: number): number { return x; }\nexport function newFormat(x: number): number { const clamped = Math.max(0, Math.min(100, x)); return clamped - 42; }\n`,
  });
  assert.equal(unrelatedOneToOne.some((p) => p.changeKind === "renamed"), false, `unexpected rename in ${JSON.stringify(unrelatedOneToOne)}`);
  assert.ok(unrelatedOneToOne.some((p) => p.changeKind === "removed" && p.displayName === "oldCalc"));
  assert.ok(unrelatedOneToOne.some((p) => p.changeKind === "added" && p.displayName === "newFormat"));

  // Non-exported removed wrapper vs extracted sub-helper with different signature must NOT falsely pair as rename.
  const helperSwap = extractChangedCallables({
    status: "M",
    beforePath: "src/filter.ts",
    afterPath: "src/filter.ts",
    beforeText: `
export function selectActive(items: number[], flag: boolean | undefined): boolean {
  return matchesFilter({ items, flag });
}
function matchesFilter({ items, flag }: { items: number[]; flag: boolean | undefined }): boolean {
  const onlyPos = allPositive();
  if (flag === undefined) return true;
  return flag ? onlyPos : !onlyPos;
  function allPositive(): boolean {
    return items.every((n) => n > 0 && n < 1000);
  }
}
`,
    afterText: `
import { checkFlag } from "./shared-flag";
export function selectActive(items: number[], flag: boolean | undefined): boolean {
  return checkFlag(flag, () => hasOnlyPositive(items));
}
function hasOnlyPositive(items: number[]): boolean {
  return items.every((n) => n > 0 && n < 1000);
}
`,
  });
  assert.equal(helperSwap.length, 1, `expected only selectActive modified, got ${JSON.stringify(helperSwap.map((p) => [p.displayName, p.changeKind]))}`);
  assert.equal(helperSwap[0].displayName, "selectActive");
  assert.equal(helperSwap[0].changeKind, "modified");

  // Private class methods called via `this.privHelper()` (including multi-hop chains) are tracked
  // when refactored out of a modified caller, while removing a public method is still flagged.
  const classPrivateRefactored = extractChangedCallables({
    status: "M",
    beforePath: "src/worker.ts",
    afterPath: "src/worker.ts",
    beforeText: `
export class TaskWorker {
  private runId = 0;
  private cache = new Map<string, number>();

  isCurrent(runId: number): boolean {
    return this.runId === runId;
  }

  process(key: string): boolean {
    return this.rememberKey(key);
  }

  private rememberKey(key: string): boolean {
    this.pruneCache();
    if (this.cache.has(key)) return true;
    this.cache.set(key, 1);
    return false;
  }

  private pruneCache(): void {
    if (this.cache.size > 10) this.cache.clear();
  }
}
`,
    afterText: `
import { KeyDedup } from "./key-dedup";
export class TaskWorker {
  private runId = 0;
  private dedup = new KeyDedup();

  isCurrent(runId: number): boolean {
    return this.runId === runId;
  }

  process(key: string): boolean {
    return this.dedup.remember(key);
  }
}
`,
  });
  assert.deepEqual(
    classPrivateRefactored.map((p) => `${p.displayName}:${p.changeKind}`),
    ["TaskWorker.process:modified"],
    `expected only TaskWorker.process modified (not private helpers or untouched isCurrent), got ${JSON.stringify(classPrivateRefactored.map((p) => [p.displayName, p.changeKind]))}`,
  );
});

await test("unit: adversarial fuzzer catches synthetic undefined error-sentinel regression (throw undefined)", async () => {
  const before = `
export function executeWithGuard(run: () => unknown): { ok: boolean; value?: unknown; error?: unknown } {
  let failed = false;
  let caught: unknown = undefined;
  let value: unknown = undefined;
  try {
    value = run();
  } catch (err) {
    failed = true;
    caught = err;
  }
  if (failed) {
    return { ok: false, error: caught };
  }
  return { ok: true, value };
}
`;
  const after = `
export function executeWithGuard(run: () => unknown): { ok: boolean; value?: unknown; error?: unknown } {
  let caught: unknown = undefined;
  let value: unknown = undefined;
  try {
    value = run();
  } catch (err) {
    caught = err;
  }
  if (caught !== undefined) {
    return { ok: false, error: caught };
  }
  return { ok: true, value };
}
`;
  const res = await fuzzSourcePair(before, after, "guard.ts", "guard.ts", "executeWithGuard", 150);
  assert.equal(res.ok, false);
  assert.ok(res.discrepancy, "expected fuzz discrepancy");
  assert.ok(res.discrepancy.label.includes("throws undefined"), `got label: ${res.discrepancy.label}`);
});

await test("unit: adversarial fuzzer catches nullable/undefined callback return regression (null vs ??)", async () => {
  const before = `
export function dispatchOrFallback(
  handler: (input: string) => unknown,
  input: string,
  fallback: string,
): unknown {
  const outcome = handler(input);
  return outcome === null ? fallback : outcome;
}
`;
  const after = `
export function dispatchOrFallback(
  handler: (input: string) => unknown,
  input: string,
  fallback: string,
): unknown {
  return handler(input) ?? fallback;
}
`;
  const res = await fuzzSourcePair(before, after, "dispatch.ts", "dispatch.ts", "dispatchOrFallback", 150);
  assert.equal(res.ok, false);
  assert.ok(res.discrepancy, "expected fuzz discrepancy");
  assert.ok(res.discrepancy.label.includes("returns undefined"), `got label: ${res.discrepancy.label}`);
});

await test("unit: adversarial fuzzer catches record-callback undefined return regression", async () => {
  const before = `
interface LoaderCtx {
  load: () => unknown;
  fallback: string;
}
export function loadValue(ctx: LoaderCtx): unknown {
  const v = ctx.load();
  return v === null ? ctx.fallback : v;
}
`;
  const after = `
interface LoaderCtx {
  load: () => unknown;
  fallback: string;
}
export function loadValue(ctx: LoaderCtx): unknown {
  return ctx.load() ?? ctx.fallback;
}
`;
  const res = await fuzzSourcePair(before, after, "loader.ts", "loader.ts", "loadValue", 150);
  assert.equal(res.ok, false);
  assert.ok(res.discrepancy, "expected fuzz discrepancy");
  assert.ok(res.discrepancy.label.includes("returns undefined"), `got label: ${res.discrepancy.label}`);
});

await test("unit: loadLibraryExports resolves Node built-ins and pnpm-style symlinked node_modules", () => {
  const utilMod = loadLibraryExports("node:util", repoRoot);
  assert.equal(typeof utilMod.format, "function");
  const pathMod = loadLibraryExports("path", repoRoot);
  assert.equal(typeof pathMod.join, "function");

  const pnpmRoot = mkdtempSync(join(tmpdir(), "reproof-pnpm-test-"));
  try {
    const storeA = join(pnpmRoot, "node_modules", ".pnpm", "pkg-a@1.0.0", "node_modules", "pkg-a");
    const storeB = join(pnpmRoot, "node_modules", ".pnpm", "pkg-a@1.0.0", "node_modules", "pkg-b");
    mkdirSync(storeA, { recursive: true });
    mkdirSync(storeB, { recursive: true });
    writeFileSync(join(storeB, "index.js"), `export const VALUE = 42;\n`);
    writeFileSync(join(storeA, "index.js"), `import { VALUE } from "pkg-b";\nexport const readValue = () => VALUE;\n`);
    mkdirSync(join(pnpmRoot, "app", "node_modules"), { recursive: true });
    symlinkSync(storeA, join(pnpmRoot, "app", "node_modules", "pkg-a"), "dir");

    const loaded = loadLibraryExports("pkg-a", join(pnpmRoot, "app"));
    assert.equal(typeof loaded.readValue, "function");
    assert.equal((loaded.readValue)(), 42);
  } finally {
    rmSync(pnpmRoot, { recursive: true, force: true });
  }
});

await test("unit: loadLibraryExports resolves package exports subpaths, wildcards, nested conditions, CJS priority, and import.meta", () => {
  const pkgRoot = mkdtempSync(join(tmpdir(), "reproof-exports-test-"));
  try {
    const pkgDir = join(pkgRoot, "node_modules", "@synth", "dualpkg");
    mkdirSync(join(pkgDir, "cjs", "utils"), { recursive: true });
    mkdirSync(join(pkgDir, "esm", "utils"), { recursive: true });
    writeFileSync(
      join(pkgDir, "package.json"),
      JSON.stringify(
        {
          name: "@synth/dualpkg",
          version: "1.0.0",
          main: "./cjs/index.cjs",
          module: "./esm/index.mjs",
          exports: {
            ".": {
              types: "./dist/index.d.ts",
              import: "./esm/index.mjs",
              require: "./cjs/index.cjs",
              default: "./esm/index.mjs",
            },
            "./sub": {
              types: "./dist/sub.d.ts",
              node: {
                require: "./cjs/sub.cjs",
                import: "./esm/sub.mjs",
              },
              default: "./esm/sub.mjs",
            },
            "./utils/*": {
              require: "./cjs/utils/*.cjs",
              default: "./esm/utils/*.mjs",
            },
            "./esm-meta": {
              import: "./esm/meta.mjs",
            },
          },
        },
        null,
        2,
      ),
    );
    writeFileSync(join(pkgDir, "cjs", "index.cjs"), `exports.flavor = "cjs-root";\n`);
    writeFileSync(join(pkgDir, "esm", "index.mjs"), `throw new Error("should prefer CJS require over ESM import");\n`);
    writeFileSync(join(pkgDir, "cjs", "sub.cjs"), `exports.flavor = "cjs-node-sub";\n`);
    writeFileSync(join(pkgDir, "esm", "sub.mjs"), `throw new Error("should prefer nested node.require");\n`);
    writeFileSync(join(pkgDir, "cjs", "utils", "math.cjs"), `exports.triple = (n) => n * 3;\n`);
    writeFileSync(join(pkgDir, "esm", "utils", "math.mjs"), `throw new Error("should prefer CJS wildcard");\n`);
    writeFileSync(join(pkgDir, "esm", "meta.mjs"), `export const metaUrl = import.meta.url;\n`);

    const rootMod = loadLibraryExports("@synth/dualpkg", pkgRoot);
    assert.equal(rootMod.flavor, "cjs-root");

    const subMod = loadLibraryExports("@synth/dualpkg/sub", pkgRoot);
    assert.equal(subMod.flavor, "cjs-node-sub");

    const wildMod = loadLibraryExports("@synth/dualpkg/utils/math", pkgRoot);
    assert.equal((wildMod.triple)(7), 21);

    const esmMetaMod = loadLibraryExports("@synth/dualpkg/esm-meta", pkgRoot);
    assert.equal(typeof esmMetaMod.metaUrl, "string");
    assert.ok(String(esmMetaMod.metaUrl).startsWith("file://"));
  } finally {
    rmSync(pkgRoot, { recursive: true, force: true });
  }
});

// ---------------------------------------------------------------------------
// 2. End-to-end Git Diff CLI integration tests
// ---------------------------------------------------------------------------

const work = mkdtempSync(join(tmpdir(), "reproof-diff-test-"));

function git(...args) {
  const res = spawnSync("git", ["-C", work, ...args], { encoding: "utf8" });
  if (res.status !== 0) throw new Error(`git ${args.join(" ")} failed: ${res.stderr}`);
  return res.stdout.trim();
}

function writeRel(rel, content) {
  const p = join(work, rel);
  mkdirSync(dirname(p), { recursive: true });
  writeFileSync(p, content);
}

function runDiff(args) {
  const res = spawnSync("node", [cli, "diff", "--cwd", work, ...args], {
    cwd: repoRoot,
    encoding: "utf8",
    timeout: 5 * 60 * 1000,
  });
  return { status: res.status, stdout: res.stdout ?? "", stderr: res.stderr ?? "" };
}

try {
  // Base commit
  writeRel(
    "src/math.ts",
    `export function totalPrice(qty: number): number {
  return qty * 3 + 5;
}

export function discount(amount: number): number {
  return amount - 5;
}

export function safeDouble(n: number): number {
  let out = 0;
  try {
    if (n < 0) {
      throw new RangeError("negative");
    }
    out = n * 2;
  } catch {
    out = -1;
  }
  return out;
}

export class Scaler {
  constructor(private readonly factor: number) {}
  apply(x: number): number {
    return x * this.factor + 1;
  }
}
`,
  );
  writeRel(
    "src/guard.ts",
    `export function executeWithGuard(run: () => unknown): { ok: boolean; value?: unknown; error?: unknown } {
  let failed = false;
  let caught: unknown = undefined;
  let value: unknown = undefined;
  try {
    value = run();
  } catch (err) {
    failed = true;
    caught = err;
  }
  if (failed) {
    return { ok: false, error: caught };
  }
  return { ok: true, value };
}
`,
  );
  writeRel(
    "src/sync.ts",
    `import { RemoteStore } from "./remote-store";

export function syncPayload(raw: string, store: RemoteStore): number {
  const cache = new Map<string, number>();
  try {
    const parsed = JSON.parse(raw);
    cache.set("k", parsed.count);
    store.persist(parsed.count);
    return cache.get("k") ?? 0;
  } catch {
    return -1;
  } finally {
    cache.clear();
  }
}
`,
  );
  writeRel(
    "src/dispatch.ts",
    `export function dispatchOrFallback(
  handler: (input: string) => unknown,
  input: string,
  fallback: string,
): unknown {
  const outcome = handler(input);
  return outcome === null ? fallback : outcome;
}
`,
  );
  writeRel(
    "src/remote-store.ts",
    `export class RemoteStore {
  persist(_count: number): void {}
}
`,
  );

  git("init", "-q", "-b", "main");
  git("config", "user.email", "test@example.com");
  git("config", "user.name", "Reproof Diff Test");
  git("add", "-A");
  git("commit", "-q", "-m", "base");
  const baseSha = git("rev-parse", "HEAD");

  // Commit 1: Pure refactors ONLY (extract helper + arithmetic commute + try/catch refactor + class method)
  writeRel(
    "src/math.ts",
    `function subtotal(qty: number): number {
  return qty * 3;
}

function requireNonNeg(n: number): number {
  if (n < 0) {
    throw new RangeError("negative");
  }
  return n;
}

export function totalPrice(qty: number): number {
  return 5 + subtotal(qty);
}

export function discount(amount: number): number {
  return amount - 5;
}

export function safeDouble(n: number): number {
  try {
    return requireNonNeg(n) * 2;
  } catch {
    return -1;
  }
}

export class Scaler {
  constructor(private readonly factor: number) {}
  apply(x: number): number {
    const scaled = this.factor * x;
    return 1 + scaled;
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "pure refactors");
  const pureRefactorSha = git("rev-parse", "HEAD");

  await test("e2e: pure refactor diff (incl. try/catch/throw) -> all proven (0 custom axioms + fuzz clean), exit 0", () => {
    const res = runDiff([`${baseSha}..${pureRefactorSha}`, "--json"]);
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.total, 3);
    assert.equal(report.counts.proven, 3);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 0);
    for (const e of report.entries) {
      assert.equal(e.verdict, "proven");
      assert.equal(e.customAxioms, 0);
      assert.equal(e.fuzz.status, "passed");
    }
  });

  // Commit 2: Proven + Unverified ONLY (no semantic change) -> test default vs --strict
  writeRel(
    "src/sync.ts",
    `import { RemoteStore } from "./remote-store";

export function syncPayload(raw: string, store: RemoteStore): number {
  const cache = new Map<string, number>();
  try {
    const data = JSON.parse(raw);
    cache.set("k", data.count);
    store.persist(data.count);
    return cache.get("k") ?? 0;
  } catch {
    return -1;
  } finally {
    cache.clear();
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "refactor unverified function");
  const provenPlusUnverifiedSha = git("rev-parse", "HEAD");

  await test("e2e: proven + unverified (default mode exit 0, --strict mode exit 3, ALL blockers listed)", () => {
    const defRes = runDiff(["--base", baseSha, "--head", provenPlusUnverifiedSha, "--json"]);
    assert.equal(defRes.status, 0, `expected exit 0, got ${defRes.status}\n${defRes.stdout}\n${defRes.stderr}`);
    const report = JSON.parse(defRes.stdout);
    assert.equal(report.counts.proven, 3);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 1);
    const unv = report.entries.find((e) => e.displayName === "syncPayload");
    assert.ok(unv, "expected syncPayload entry");
    const constructs = unv.reasons.map((r) => r.construct);
    assert.ok(constructs.includes("try/finally"), `missing try/finally in ${JSON.stringify(constructs)}`);
    assert.ok(constructs.includes("JSON.parse()"), `missing JSON.parse() in ${JSON.stringify(constructs)}`);
    assert.ok(constructs.includes("new Map()"), `missing new Map() in ${JSON.stringify(constructs)}`);
    assert.ok(
      constructs.some((c) => c.includes("RemoteStore.persist")),
      `missing external class method in ${JSON.stringify(constructs)}`,
    );

    const strictRes = runDiff(["--base", baseSha, "--head", provenPlusUnverifiedSha, "--strict", "--json"]);
    assert.equal(strictRes.status, 3, `expected exit 3 in --strict mode, got ${strictRes.status}`);
  });

  // Commit 3: Add Lean-refuted bugs (discount + try/catch undefined sentinel) AND a JS-fuzzer-caught bug!
  writeRel(
    "src/math.ts",
    `function subtotal(qty: number): number {
  return qty * 3;
}

function requireNonNeg(n: number): number {
  if (n < 0) {
    throw new RangeError("negative");
  }
  return n;
}

export function totalPrice(qty: number): number {
  return 5 + subtotal(qty);
}

export function discount(amount: number): number {
  return amount - 6;
}

export function safeDouble(n: number): number {
  try {
    return requireNonNeg(n) * 2;
  } catch {
    return -1;
  }
}

export class Scaler {
  constructor(private readonly factor: number) {}
  apply(x: number): number {
    const scaled = this.factor * x;
    return 1 + scaled;
  }
}
`,
  );
  writeRel(
    "src/guard.ts",
    `export function executeWithGuard(run: () => unknown): { ok: boolean; value?: unknown; error?: unknown } {
  let caught: unknown = undefined;
  let value: unknown = undefined;
  try {
    value = run();
  } catch (err) {
    caught = err;
  }
  if (caught !== undefined) {
    return { ok: false, error: caught };
  }
  return { ok: true, value };
}
`,
  );
  writeRel(
    "src/dispatch.ts",
    `export function dispatchOrFallback(
  handler: (input: string) => unknown,
  input: string,
  fallback: string,
): unknown {
  return handler(input) ?? fallback;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "introduce semantic regressions");
  const mixedSha = git("rev-parse", "HEAD");

  await test("e2e: mixed diff catches Lean (incl. try/catch) + JS fuzz semantic changes (exit 2) + Markdown PR table", () => {
    const jsonRes = runDiff(["--base", baseSha, "--head", mixedSha, "--json"]);
    assert.equal(jsonRes.status, 2, `expected exit 2, got ${jsonRes.status}\n${jsonRes.stdout}\n${jsonRes.stderr}`);
    const report = JSON.parse(jsonRes.stdout);
    assert.equal(report.counts.proven, 3);
    assert.equal(report.counts.semanticChange, 3);
    assert.equal(report.counts.unverified, 1);

    const disc = report.entries.find((e) => e.displayName === "discount");
    assert.equal(disc.verdict, "semantic-change");
    assert.equal(disc.counterexample.source, "lean");

    const guard = report.entries.find((e) => e.displayName === "executeWithGuard");
    assert.equal(guard.verdict, "semantic-change");
    assert.equal(guard.counterexample.source, "lean");
    assert.ok(guard.counterexample.input.includes("throw undefined"), `got input: ${guard.counterexample.input}`);

    const disp = report.entries.find((e) => e.displayName === "dispatchOrFallback");
    assert.equal(disp.verdict, "semantic-change");
    assert.equal(disp.counterexample.source, "fuzz");
    assert.ok(disp.counterexample.input.includes("returns undefined"), `got input: ${disp.counterexample.input}`);

    const mdRes = runDiff([`${baseSha}..${mixedSha}`, "--markdown"]);
    assert.equal(mdRes.status, 2);
    assert.ok(mdRes.stdout.includes("## Reproof Diff Assurance Report"));
    assert.ok(mdRes.stdout.includes("| File | Function | Change | Verdict | Details |"));
    assert.ok(mdRes.stdout.includes("`proven`"));
    assert.ok(mdRes.stdout.includes("`semantic-change`"));
    assert.ok(mdRes.stdout.includes("`unverified`"));
    assert.ok(mdRes.stdout.includes("throw undefined"));
    assert.ok(mdRes.stdout.includes("JSON.parse()"));
    assert.ok(mdRes.stdout.includes("try/finally"));
    assert.ok(mdRes.stdout.includes("new Map()"));
    assert.ok(mdRes.stdout.includes("RemoteStore.persist"));
  });

  // Working-tree diff against HEAD (no range args) with renamed/added/removed exports
  writeRel(
    "src/math.ts",
    `function subtotal(qty: number): number {
  return qty * 3;
}

export function totalPriceRenamed(qty: number): number {
  return 5 + subtotal(qty);
}

export function brandNewExport(x: number): number {
  return x + 1;
}

export class Scaler {
  constructor(private readonly factor: number) {}
  apply(x: number): number {
    const scaled = this.factor * x;
    return 1 + scaled;
  }
}
`,
  );

  await test("e2e: working tree diff vs HEAD flags renamed and removed exports as semantic-change, added export as unverified", () => {
    const res = runDiff(["--json"]);
    assert.equal(res.status, 2, `expected exit 2, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.head, "WORKTREE");
    const byKind = new Map(report.entries.map((e) => [e.changeKind, e]));
    assert.ok(byKind.has("renamed"), `expected renamed in ${JSON.stringify(report.entries)}`);
    assert.ok(byKind.has("added"), `expected added in ${JSON.stringify(report.entries)}`);
    assert.ok(byKind.has("removed"), `expected removed in ${JSON.stringify(report.entries)}`);
    for (const e of report.entries) {
      if (e.changeKind === "added") {
        assert.equal(e.verdict, "unverified", `expected newly added export to be unverified, got ${JSON.stringify(e)}`);
        assert.ok(e.reasons.some((r) => r.construct === "added exported function"));
      } else {
        assert.equal(e.verdict, "semantic-change");
      }
    }
  });

  // Reset working tree to baseSha and test Node built-in imports, prelude shadowing (`min`/`max`),
  // and `Option Bool` default-flag range-shift loops all proving cleanly in `reproof diff`.
  git("checkout", "-q", "--force", baseSha);
  writeRel("src/constants.ts", `export const LABEL_PREFIX = "item";\n`);
  writeRel(
    "src/dogfood-regressions.ts",
    `import { format } from "node:util";
import { LABEL_PREFIX } from "./constants.js";

export const formatTag = (n: number): string => format("%s-%d", LABEL_PREFIX, n);

export function clampWindow(value: number, min: number, max: number): number {
  return Math.max(min, Math.min(max, value));
}

export function splitMargin(width: number, content: number, pad: number, align: "left" | "center" | "right" | undefined): [number, number] {
  let left = pad;
  let right = pad;
  if (align === "center") {
    left = Math.floor((width - content) / 2);
  } else if (align === "right") {
    left = width - content - pad;
  }
  right = width - left - content;
  return [left, right];
}

export function pruneChunks(
  chunks: Array<string[]>,
  initialCount: number,
  start: number,
  end: number,
  limit: number,
  fromTail = false,
): { removed: number; remaining: number } {
  let remaining = initialCount;
  let removed = 0;
  if (fromTail) {
    for (let i = end - 1; i >= start; i--) {
      const chunk = chunks[i];
      if (chunk) remaining -= chunk.length;
      removed++;
      if (remaining <= limit) break;
    }
  } else {
    for (let i = start; i < end; i++) {
      const chunk = chunks[i];
      if (chunk) remaining -= chunk.length;
      removed++;
      if (remaining <= limit) break;
    }
  }
  return { removed, remaining };
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "dogfood regression base");
  const dogfoodBase = git("rev-parse", "HEAD");

  writeRel(
    "src/dogfood-regressions.ts",
    `import { format } from "node:util";
import { LABEL_PREFIX } from "./constants.js";

export const formatTag = (n: number): string => format("%s-%d", LABEL_PREFIX, n);

function clamp(value: number, min: number, max: number): number {
  return Math.max(min, Math.min(max, value));
}

export function clampWindow(value: number, min: number, max: number): number {
  return clamp(value, min, max);
}

export function splitMargin(width: number, content: number, pad: number, align: "left" | "center" | "right" | undefined): [number, number] {
  const space = width - content;
  let left = pad;
  if (align === "center") {
    left = Math.floor(space / 2);
  } else if (align === "right") {
    left = space - pad;
  }
  return [left, space - left];
}

export function pruneChunks(
  chunks: Array<string[]>,
  initialCount: number,
  start: number,
  end: number,
  limit: number,
  fromTail = false,
): { removed: number; remaining: number } {
  let remaining = initialCount;
  let removed = 0;
  for (let step = 0; step < end - start; step++) {
    let idx = start + step;
    if (fromTail) idx = end - 1 - step;
    const chunk = chunks[idx];
    if (chunk) remaining -= chunk.length;
    removed++;
    if (remaining <= limit) break;
  }
  return { removed, remaining };
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "dogfood regression refactors");
  const dogfoodHead = git("rev-parse", "HEAD");

  await test("e2e: node:util + ESM .js import + min/max shadowing + Option Bool range-shift all prove cleanly", () => {
    const res = runDiff([`${dogfoodBase}..${dogfoodHead}`, "--json"]);
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.total, 3);
    assert.equal(report.counts.proven, 3);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 0);
    for (const e of report.entries) {
      assert.equal(e.verdict, "proven", `expected proven for ${e.displayName}, got ${JSON.stringify(e)}`);
      assert.equal(e.customAxioms, 0);
      assert.equal(e.fuzz.status, "passed");
    }
  });

  // Reset to baseSha and test:
  // (a) Hygienic class field desugaring in `reproof diff` (equivalent proven + bug refuted),
  // (b) Git-ref virtual loader isolating base..head relative imports from a diverged working tree,
  // (c) Large >64KB piped JSON output flushing cleanly without truncation.
  git("checkout", "-q", "--force", baseSha);
  writeRel("src/factor-v1.ts", `export const FACTOR = 4;\n`);
  writeRel(
    "src/loader-hygiene.ts",
    `import { FACTOR } from "./factor-v1.js";

export function computeScaled(x: number): number {
  const m = new Map<string, number>();
  m.set("k", x * FACTOR);
  return m.get("k") ?? 0;
}

export class RunGuard {
  private runId: number = 0;
  private enabled: boolean = false;

  start(next: number): void {
    const runId = next + 1;
    this.runId = runId;
    this.enabled = true;
  }

  isActive(runId: number): boolean {
    return this.runId === runId && this.enabled;
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "loader & hygiene base");
  const hygieneBase = git("rev-parse", "HEAD");

  // Commit B: replace factor-v1.ts with factor-v2.ts (same value 4) and equivalently refactor RunGuard.isActive
  rmSync(join(work, "src/factor-v1.ts"));
  writeRel("src/factor-v2.ts", `export const FACTOR_V2 = 4;\n`);
  writeRel(
    "src/loader-hygiene.ts",
    `import { FACTOR_V2 } from "./factor-v2.js";

export function computeScaled(x: number): number {
  const m = new Map<string, number>();
  m.set("k", FACTOR_V2 * x);
  return m.get("k") ?? 0;
}

export class RunGuard {
  private runId: number = 0;
  private enabled: boolean = false;

  start(next: number): void {
    const runId = next + 1;
    this.runId = runId;
    this.enabled = true;
  }

  isActive(runId: number): boolean {
    return this.enabled && runId === this.runId;
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "loader & hygiene head");
  const hygieneHead = git("rev-parse", "HEAD");

  // Commit C (checked-out working tree): delete factor-v2.ts and put wrong factor-v1.ts on disk!
  // Also create a large diff with 45 functions to verify >64KB piped stdout JSON never truncates.
  rmSync(join(work, "src/factor-v2.ts"));
  writeRel("src/factor-v1.ts", `export const FACTOR = 999;\n`);
  const largeBeforeLines = [];
  const largeAfterLines = [];
  for (let i = 0; i < 45; i++) {
    largeBeforeLines.push(
      `export function batchHandler${i}(raw: string, tag: string): number {\n` +
        `  const m = new Map<string, number>();\n` +
        `  try {\n` +
        `    const parsed = JSON.parse(raw);\n` +
        `    m.set(tag, parsed.v + ${i});\n` +
        `    return m.get(tag) ?? 0;\n` +
        `  } catch {\n` +
        `    return -1;\n` +
        `  } finally {\n` +
        `    m.clear();\n` +
        `  }\n` +
        `}\n`,
    );
    largeAfterLines.push(
      `export function batchHandler${i}(raw: string, tag: string): number {\n` +
        `  const cache = new Map<string, number>();\n` +
        `  try {\n` +
        `    const data = JSON.parse(raw);\n` +
        `    cache.set(tag, ${i} + data.v);\n` +
        `    return cache.get(tag) ?? 0;\n` +
        `  } catch {\n` +
        `    return -1;\n` +
        `  } finally {\n` +
        `    cache.clear();\n` +
        `  }\n` +
        `}\n`,
    );
  }
  writeRel("src/large-batch.ts", largeBeforeLines.join("\n"));
  git("add", "-A");
  git("commit", "-q", "-m", "diverge working tree & add large batch base");
  const largeBase = git("rev-parse", "HEAD");

  writeRel("src/large-batch.ts", largeAfterLines.join("\n"));
  git("add", "-A");
  git("commit", "-q", "-m", "large batch head");
  const largeHead = git("rev-parse", "HEAD");

  await test("e2e: git-ref virtual loader isolates base..head imports from diverged worktree + hygienic class field proves cleanly", () => {
    // Working tree has factor-v2.ts deleted and factor-v1.ts = 999, yet hygieneBase..hygieneHead must load
    // factor-v1.ts (4) from hygieneBase and factor-v2.ts (4) from hygieneHead cleanly!
    const res = runDiff([`${hygieneBase}..${hygieneHead}`, "--json"]);
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    const guard = report.entries.find((e) => e.displayName === "RunGuard.isActive");
    assert.ok(guard, "expected RunGuard.isActive entry");
    assert.equal(guard.verdict, "proven");
    assert.equal(guard.customAxioms, 0);
    assert.equal(guard.fuzz.status, "passed");

    const scaled = report.entries.find((e) => e.displayName === "computeScaled");
    assert.ok(scaled, "expected computeScaled entry");
    assert.equal(scaled.verdict, "unverified");
    assert.equal(scaled.fuzz.status, "passed", `expected virtual-loaded fuzz pass, got ${JSON.stringify(scaled.fuzz)}`);
  });

  await test("e2e: >64KB piped JSON output from reproof diff flushes completely without truncation", () => {
    const res = runDiff([`${largeBase}..${largeHead}`, "--json"]);
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\n${res.stderr}`);
    assert.ok(res.stdout.length > 65536, `expected >64KB JSON stdout to exercise pipe flush, got ${res.stdout.length} bytes`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.total, 45);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 45);
  });

  // Reset to baseSha and test precision fixes end-to-end:
  // (a) Newly extracted exported helper file + refactored closure factory + class private helper
  //     extraction + unrelated field change on stateful class -> 0 false semantic-changes (exit 0, strict exit 3),
  // (b) Divergent returned closure STILL caught as semantic-change (exit 2),
  // (c) Removing a public exported function STILL caught as semantic-change (exit 2).
  git("checkout", "-q", "--force", baseSha);
  writeRel(
    "src/precision-demo.ts",
    `export function makeTagDecorator(tag: string) {
  return (target: Record<string, unknown>, key: string, descriptor: { value: unknown; meta?: string }) => {
    const out = { ...descriptor, meta: tag + ":" + key };
    target[key] = out.meta;
    return out;
  };
}

export class SessionTracker {
  private runId: number = 0;
  private active: boolean = false;
  private seen = new Map<string, number>();

  start(nextRun: number): void {
    this.runId = nextRun;
    this.active = true;
  }

  isCurrentRun(runId: number): boolean {
    return this.runId === runId && this.active;
  }

  record(key: string): boolean {
    return this.rememberKey(key);
  }

  private rememberKey(key: string): boolean {
    this.trimSeen();
    if (this.seen.has(key)) return true;
    this.seen.set(key, 1);
    return false;
  }

  private trimSeen(): void {
    if (this.seen.size > 16) this.seen.clear();
  }
}

export function publicApiKeep(n: number): number {
  return n * 2;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "precision base");
  const precBase = git("rev-parse", "HEAD");

  writeRel(
    "src/tag-helper.ts",
    `export function buildTagDecorator(prefix: string) {
  return (target: Record<string, unknown>, key: string, descriptor: { value: unknown; meta?: string }) => {
    const label = \`\${prefix}:\${key}\`;
    target[key] = label;
    return { ...descriptor, meta: label };
  };
}

export class KeyBuffer {
  private entries = new Map<string, number>();
  remember(key: string): boolean {
    if (this.entries.size > 16) this.entries.clear();
    if (this.entries.has(key)) return true;
    this.entries.set(key, 1);
    return false;
  }
}
`,
  );
  writeRel(
    "src/precision-demo.ts",
    `import { buildTagDecorator, KeyBuffer } from "./tag-helper.js";

export function makeTagDecorator(tag: string) {
  return buildTagDecorator(tag);
}

export class SessionTracker {
  private runId: number = 0;
  private active: boolean = false;
  private seen = new KeyBuffer();

  start(nextRun: number): void {
    this.runId = nextRun;
    this.active = true;
  }

  isCurrentRun(runId: number): boolean {
    return this.active && runId === this.runId;
  }

  record(key: string): boolean {
    return this.seen.remember(key);
  }
}

export function publicApiKeep(n: number): number {
  return n * 2;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "precision clean helper extraction");
  const precClean = git("rev-parse", "HEAD");

  writeRel(
    "src/precision-demo.ts",
    `import { KeyBuffer } from "./tag-helper.js";

export function makeTagDecorator(tag: string) {
  return (target: Record<string, unknown>, key: string, descriptor: { value: unknown; meta?: string }) => {
    const out = { ...descriptor, meta: tag + "/" + key };
    target[key] = out.meta;
    return out;
  };
}

export class SessionTracker {
  private runId: number = 0;
  private active: boolean = false;
  private seen = new KeyBuffer();

  start(nextRun: number): void {
    this.runId = nextRun;
    this.active = true;
  }

  isCurrentRun(runId: number): boolean {
    return this.active && runId === this.runId;
  }

  record(key: string): boolean {
    return this.seen.remember(key);
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "precision real regressions (divergent closure + removed export)");
  const precRegress = git("rev-parse", "HEAD");

  await test("e2e: helper extraction + refactored closure + this.<priv> removal + unrelated class field -> 0 false semantic-change (isCurrentRun proven)", () => {
    const res = runDiff([`${precBase}..${precClean}`, "--json"]);
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0, `unexpected semantic-change: ${JSON.stringify(report.entries.filter((e) => e.verdict === "semantic-change"))}`);

    const isCurrent = report.entries.find((e) => e.displayName === "SessionTracker.isCurrentRun");
    assert.ok(isCurrent, "expected SessionTracker.isCurrentRun entry");
    assert.equal(isCurrent.verdict, "proven", `expected SessionTracker.isCurrentRun proven despite unrelated field change, got ${JSON.stringify(isCurrent)}`);
    assert.equal(isCurrent.customAxioms, 0);

    const dec = report.entries.find((e) => e.displayName === "makeTagDecorator");
    assert.ok(dec, "expected makeTagDecorator entry");
    assert.equal(dec.verdict, "unverified");
    assert.equal(dec.fuzz.status, "passed");

    const addedHelper = report.entries.find((e) => e.displayName === "buildTagDecorator");
    assert.ok(addedHelper, "expected buildTagDecorator entry");
    assert.equal(addedHelper.changeKind, "added");
    assert.equal(addedHelper.verdict, "unverified");

    // Removed private helpers must NOT appear as removed semantic changes.
    assert.equal(report.entries.some((e) => e.displayName.includes("rememberKey") || e.displayName.includes("trimSeen")), false);

    // --strict still reports unverified entries with exit 3.
    const strictRes = runDiff([`${precBase}..${precClean}`, "--strict", "--json"]);
    assert.equal(strictRes.status, 3, `expected exit 3 under --strict, got ${strictRes.status}`);
  });

  await test("e2e: divergent returned closure AND removed public export are STILL caught as semantic-change (exit 2)", () => {
    const res = runDiff([`${precBase}..${precRegress}`, "--json"]);
    assert.equal(res.status, 2, `expected exit 2, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    const dec = report.entries.find((e) => e.displayName === "makeTagDecorator");
    assert.ok(dec, "expected makeTagDecorator entry");
    assert.equal(dec.verdict, "semantic-change");
    assert.equal(dec.counterexample.source, "fuzz");

    const removed = report.entries.find((e) => e.displayName === "publicApiKeep");
    assert.ok(removed, "expected publicApiKeep entry");
    assert.equal(removed.changeKind, "removed");
    assert.equal(removed.verdict, "semantic-change");
    assert.equal(removed.counterexample.source, "api-change");
  });

  // ---- Cross-file relative TS linking + isolated class extends + git-ref isolation ----
  writeRel(
    "src/base-channel.ts",
    `export abstract class BaseChannel<E> {
  protected baseFlag = true;
  protected baseBump(n: number): number { return n + 1; }
  protected scale(n: number): number { return n + 1; }
  protected runScale(n: number): number { return this.scale(n) * 2; }
  public abstract unwrap<T>(): T;
}
`,
  );
  writeRel(
    "src/guard-util.ts",
    `export const NOT_READY_MSG = "Not initialized.";

export function assertReady<T>(value: T | null | undefined, message: string): T {
  if (!value) {
    throw new Error(message);
  }
  return value;
}

export let immutableLimit = 10;
export let mutableCounter = 0;
export function bumpMutableCounter(): void {
  mutableCounter += 1;
}
`,
  );
  writeRel(
    "src/worker-channel.ts",
    `import { BaseChannel } from "./base-channel.js";
import { immutableLimit, mutableCounter } from "./guard-util.js";

type ClientHandle = any;

export class WorkerChannel<E> extends BaseChannel<E> {
  protected handle: ClientHandle | null = null;

  protected scale(n: number): number {
    return n + 5;
  }

  public unwrap<T>(): T {
    if (!this.handle) {
      throw new Error("Not initialized.");
    }
    return this.handle as T;
  }

  public withSuper(n: number): number {
    return super.baseBump(n) + 1;
  }

  public withInherited(): boolean {
    return this.baseFlag;
  }

  public withDynamicOverride(n: number): number {
    return this.runScale(n);
  }

  public readImmutableLet(): number {
    return immutableLimit + 1;
  }

  public readMutable(): number {
    return mutableCounter + 1;
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "cross-file base");
  const cfBase = git("rev-parse", "HEAD");

  writeRel(
    "src/worker-channel.ts",
    `import { BaseChannel } from "./base-channel.js";
import { assertReady, immutableLimit, mutableCounter, NOT_READY_MSG } from "./guard-util.js";

type ClientHandle = any;

export class WorkerChannel<E> extends BaseChannel<E> {
  protected handle: ClientHandle | null = null;

  protected scale(n: number): number {
    return n + 5;
  }

  public unwrap<T>(): T {
    return assertReady(this.handle, NOT_READY_MSG);
  }

  public withSuper(n: number): number {
    return 1 + super.baseBump(n);
  }

  public withInherited(): boolean {
    return !(!this.baseFlag);
  }

  public withDynamicOverride(n: number): number {
    return (n + 5) * 2;
  }

  public readImmutableLet(): number {
    return 1 + immutableLimit;
  }

  public readMutable(): number {
    return 1 + mutableCounter;
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "cross-file clean refactor");
  const cfClean = git("rev-parse", "HEAD");

  writeRel(
    "src/guard-util.ts",
    `export const NOT_READY_MSG = "DIFFERENT_MESSAGE";

export function assertReady<T>(value: T | null | undefined, message: string): T {
  if (!value) {
    throw new Error(message);
  }
  return value;
}

export let immutableLimit = 10;
export let mutableCounter = 0;
export function bumpMutableCounter(): void {
  mutableCounter += 1;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "cross-file helper regression");
  const cfRegress = git("rev-parse", "HEAD");

  await test("e2e: cross-file relative linking + sound base-class members + immutable let prove from git refs, while rejecting super/dynamic-override/mutated-let", () => {
    // Mutate worktree src/guard-util.ts to prove git-ref loader ignores working-tree edits.
    writeRel(
      "src/guard-util.ts",
      `export const NOT_READY_MSG = "UNCOMMITTED_WORKTREE_POISON";
export function assertReady<T>(_v: T | null | undefined, _m: string): T {
  throw new Error("poison");
}
export let immutableLimit = 999;
export let mutableCounter = 999;
export function bumpMutableCounter(): void {
  mutableCounter += 1;
}
`,
    );

    const res = runDiff([`${cfBase}..${cfClean}`, "--json"]);
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0);

    for (const goodName of ["WorkerChannel.unwrap", "WorkerChannel.withSuper", "WorkerChannel.withInherited", "WorkerChannel.readImmutableLet"]) {
      const entry = report.entries.find((e) => e.displayName === goodName);
      assert.ok(entry, `expected ${goodName} entry`);
      assert.equal(entry.verdict, "proven", `expected ${goodName} proven from git ref, got ${JSON.stringify(entry)}`);
      assert.equal(entry.proofMethod, "lean");
      assert.equal(entry.customAxioms, 0);
      assert.equal(entry.fuzz.status, "passed");
    }

    // Soundness: dynamic-override dispatch and mutated imported `let` MUST stay unverified (never proven).
    for (const badName of ["WorkerChannel.withDynamicOverride", "WorkerChannel.readMutable"]) {
      const entry = report.entries.find((e) => e.displayName === badName);
      assert.ok(entry, `expected ${badName} entry`);
      assert.equal(entry.verdict, "unverified", `expected ${badName} to stay unverified, got ${JSON.stringify(entry)}`);
    }
  });

  await test("e2e: behavioral regression in linked relative helper constant is caught as semantic-change (exit 2)", () => {
    const res = runDiff([`${cfBase}..${cfRegress}`, "--json"]);
    assert.equal(res.status, 2, `expected exit 2, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    const unwrap = report.entries.find((e) => e.displayName === "WorkerChannel.unwrap");
    assert.ok(unwrap, "expected WorkerChannel.unwrap entry");
    assert.equal(unwrap.verdict, "semantic-change", `expected WorkerChannel.unwrap semantic-change, got ${JSON.stringify(unwrap)}`);
  });

  await test("unit: extractChangedCallables constructor drag narrowing is sound (narrows isolated field writes; taints whole class on suffix read, mutation, setter, this-call change, or unread field)", () => {
    // 1. Positive: isolated `this.maxBytes = ...` with unchanged `this.getOpt(...)` and suffix `this.init()`
    const posPairs = extractChangedCallables({
      file: "src/transport.ts",
      beforePath: "src/transport.ts",
      afterPath: "src/transport.ts",
      beforeText: `export class Transport {
  private readonly maxBytes: number;
  private readonly tag: string;
  constructor(private readonly options: { maxBytes?: number; tag?: string }) {
    this.tag = this.getOpt(this.options, "tag") ?? "default";
    const raw = this.getOpt(this.options, "maxBytes");
    this.maxBytes = raw == null ? 1024 : raw;
    this.init();
  }
  private getOpt(o: any, k: string): any { return o?.[k]; }
  private init(): void {}
  public checkSize(n: number): boolean { return n <= this.maxBytes; }
  public getTag(): string { return this.tag; }
  public formatName(s: string): string { return s + "/reply"; }
}`,
      afterText: `export class Transport {
  private readonly maxBytes: number;
  private readonly tag: string;
  constructor(private readonly options: { maxBytes?: number; tag?: string }) {
    this.tag = this.getOpt(this.options, "tag") ?? "default";
    this.maxBytes = parseLimit(this.getOpt(this.options, "maxBytes"), 1024);
    this.init();
  }
  private getOpt(o: any, k: string): any { return o?.[k]; }
  private init(): void {}
  public checkSize(n: number): boolean { return n <= this.maxBytes; }
  public getTag(): string { return this.tag; }
  public formatName(s: string): string { return s + "/reply"; }
}`,
    });
    const posNames = posPairs.map((p) => p.displayName).sort();
    assert.deepEqual(posNames, ["Transport.checkSize"], `expected only Transport.checkSize, got ${JSON.stringify(posNames)}`);

    // 2. Negative: suffix reads modified field `this.a` to compute `this.b` -> MUST taint `getB`
    const suffixPairs = extractChangedCallables({
      file: "src/suffix.ts",
      beforePath: "src/suffix.ts",
      afterPath: "src/suffix.ts",
      beforeText: `export class Calc {
  private a: number;
  private b: number;
  constructor() { this.a = 1; this.b = this.a + 1; }
  public getA(): number { return this.a; }
  public getB(): number { return this.b; }
}`,
      afterText: `export class Calc {
  private a: number;
  private b: number;
  constructor() { this.a = 2; this.b = this.a + 1; }
  public getA(): number { return this.a; }
  public getB(): number { return this.b; }
}`,
    });
    assert.ok(suffixPairs.some((p) => p.displayName === "Calc.getB"), "expected suffix-dependent Calc.getB to be retained");

    // 3. Negative: constructor mutates another field (`this.items.push(1)`) -> MUST taint `getItems`
    const mutPairs = extractChangedCallables({
      file: "src/mut.ts",
      beforePath: "src/mut.ts",
      afterPath: "src/mut.ts",
      beforeText: `export class Queue {
  private items: number[] = [];
  private len: number = 0;
  constructor() { this.len = this.items.push(1); }
  public getLen(): number { return this.len; }
  public getItems(): number[] { return this.items; }
}`,
      afterText: `export class Queue {
  private items: number[] = [];
  private len: number = 0;
  constructor() { this.len = this.items.push(2); }
  public getLen(): number { return this.len; }
  public getItems(): number[] { return this.items; }
}`,
    });
    assert.ok(mutPairs.some((p) => p.displayName === "Queue.getItems"), "expected mutated-field Queue.getItems to be retained");

    // 4. Negative: written field has a setter -> MUST taint all methods
    const setterPairs = extractChangedCallables({
      file: "src/setter.ts",
      beforePath: "src/setter.ts",
      afterPath: "src/setter.ts",
      beforeText: `export class Box {
  private _x = 0;
  private y = 0;
  set x(v: number) { this._x = v; this.y = v * 2; }
  constructor() { this.x = 1; }
  public getX(): number { return this._x; }
  public getY(): number { return this.y; }
}`,
      afterText: `export class Box {
  private _x = 0;
  private y = 0;
  set x(v: number) { this._x = v; this.y = v * 2; }
  constructor() { this.x = 2; }
  public getX(): number { return this._x; }
  public getY(): number { return this.y; }
}`,
    });
    assert.ok(setterPairs.some((p) => p.displayName === "Box.getY"), "expected setter-affected Box.getY to be retained");

    // 5. Negative: constructor changes `this.<method>()` call -> MUST taint all methods
    const callPairs = extractChangedCallables({
      file: "src/thiscall.ts",
      beforePath: "src/thiscall.ts",
      afterPath: "src/thiscall.ts",
      beforeText: `export class Svc {
  private a = 0;
  private b = 0;
  constructor() { this.a = this.initA(); }
  private initA(): number { this.b = 1; return 1; }
  private initB(): number { this.b = 2; return 1; }
  public getA(): number { return this.a; }
  public getB(): number { return this.b; }
}`,
      afterText: `export class Svc {
  private a = 0;
  private b = 0;
  constructor() { this.a = this.initB(); }
  private initA(): number { this.b = 1; return 1; }
  private initB(): number { this.b = 2; return 1; }
  public getA(): number { return this.a; }
  public getB(): number { return this.b; }
}`,
    });
    assert.ok(callPairs.some((p) => p.displayName === "Svc.getB"), "expected this-call-changed Svc.getB to be retained");

    // 6. Negative: constructor writes an unread field -> MUST NOT silently drop the diff
    const unreadPairs = extractChangedCallables({
      file: "src/unread.ts",
      beforePath: "src/unread.ts",
      afterPath: "src/unread.ts",
      beforeText: `export class Holder {
  public pubTag: string;
  constructor() { this.pubTag = "a"; }
  public ping(): number { return 1; }
}`,
      afterText: `export class Holder {
  public pubTag: string;
  constructor() { this.pubTag = "b"; }
  public ping(): number { return 1; }
}`,
    });
    assert.ok(unreadPairs.some((p) => p.displayName === "Holder.ping"), "expected unread constructor field edit to retain class methods");
  });

  // E2E: tsconfig paths (`@shared/*`), chained IndexedAccessType, closed-record Object.entries(),
  // isObject runtime guard, and constructor drag narrowing all working together.
  writeRel(
    "tsconfig.json",
    JSON.stringify({
      compilerOptions: {
        baseUrl: ".",
        paths: {
          "@shared/*": ["./src/shared/*"],
        },
      },
    }),
  );
  writeRel(
    "src/shared/guards.ts",
    `export const isUndefined = (v: unknown): v is undefined => typeof v === "undefined";
export const isNil = (v: unknown): v is null | undefined => isUndefined(v) || v === null;
export const isObject = (v: unknown): v is object => !isNil(v) && typeof v === "object";
`,
  );
  writeRel(
    "src/shared/config.ts",
    `export interface NetConfig {
  settings: {
    url?: string;
    limits?: {
      timeoutMs?: number;
      maxRetries?: number;
    };
  };
}
`,
  );
  writeRel(
    "src/shared/limit-helper.ts",
    `import { isObject } from "@shared/guards";
import type { NetConfig } from "@shared/config";

const LIMIT_KEYS: Record<keyof NonNullable<NetConfig["settings"]["limits"]>, string> = {
  timeoutMs: "net.timeout_ms",
  maxRetries: "net.max_retries",
};

export function extractLimitMap(
  limits: NetConfig["settings"]["limits"] | undefined,
): Record<string, any> {
  if (!isObject(limits)) {
    return {};
  }
  const out: Record<string, any> = {};
  for (const [k, v] of Object.entries(limits)) {
    const mapped = LIMIT_KEYS[k];
    if (mapped !== undefined) {
      out[mapped] = v;
    }
  }
  return out;
}
`,
  );
  writeRel(
    "src/net-adapter.ts",
    `import { isObject } from "@shared/guards";
import type { NetConfig } from "@shared/config";

abstract class BaseAdapter {}

export class NetAdapter extends BaseAdapter {
  private readonly maxBytes: number;
  constructor(private readonly settings: Required<NetConfig>["settings"]) {
    super();
    const raw = this.getSetting(this.settings, "url");
    this.maxBytes = raw ? 2048 : 1024;
  }
  private getSetting(s: any, k: string): any { return s?.[k]; }
  public checkSize(n: number): boolean { return n <= this.maxBytes; }
  public formatTopic(t: string): string { return t && t.startsWith("group/") ? t.split("/").slice(2).join("/") : t; }
  public getLimitOptions() {
    if (!isObject(this.settings.limits)) {
      return {};
    }
    const keys: Record<keyof NonNullable<NetConfig["settings"]["limits"]>, string> = {
      timeoutMs: "net.timeout_ms",
      maxRetries: "net.max_retries",
    };
    const out = {};
    for (const [k, v] of Object.entries(this.settings.limits)) {
      const mapped = keys[k];
      if (mapped === undefined) {
        continue;
      }
      out[mapped] = v;
    }
    return out;
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "pr19 e2e base");
  const pr19Base = git("rev-parse", "HEAD");

  writeRel(
    "src/net-adapter.ts",
    `import { extractLimitMap } from "@shared/limit-helper";
import type { NetConfig } from "@shared/config";

abstract class BaseAdapter {}

export class NetAdapter extends BaseAdapter {
  private readonly maxBytes: number;
  constructor(private readonly settings: Required<NetConfig>["settings"]) {
    super();
    this.maxBytes = this.getSetting(this.settings, "url") ? 2048 : 1024;
  }
  private getSetting(s: any, k: string): any { return s?.[k]; }
  public checkSize(n: number): boolean { return n <= this.maxBytes; }
  public formatTopic(t: string): string { return t && t.startsWith("group/") ? t.split("/").slice(2).join("/") : t; }
  public getLimitOptions() {
    return extractLimitMap(this.settings.limits);
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "pr19 e2e clean refactor");
  const pr19Clean = git("rev-parse", "HEAD");

  await test("e2e: tsconfig paths + closed-record Object.entries + isObject + IndexedAccessType proves Lean-equiv (0 axioms) and narrows constructor drag", () => {
    const res = runDiff([`${pr19Base}..${pr19Clean}`, "--json"]);
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0, `unexpected semantic-change: ${JSON.stringify(report.entries.filter((e) => e.verdict === "semantic-change"))}`);

    const limitEntry = report.entries.find((e) => e.displayName === "NetAdapter.getLimitOptions");
    assert.ok(limitEntry, "expected NetAdapter.getLimitOptions entry");
    assert.equal(limitEntry.verdict, "proven", `expected NetAdapter.getLimitOptions proven, got ${JSON.stringify(limitEntry)}`);
    assert.equal(limitEntry.proofMethod, "lean");
    assert.equal(limitEntry.customAxioms, 0);
    assert.equal(limitEntry.fuzz.status, "passed");

    // Constructor touched `this.maxBytes`, so `checkSize` MUST be included, while untouched `formatTopic` MUST NOT be dragged in.
    assert.ok(report.entries.some((e) => e.displayName === "NetAdapter.checkSize"), "expected NetAdapter.checkSize to be included");
    assert.equal(report.entries.some((e) => e.displayName === "NetAdapter.formatTopic"), false, "untouched NetAdapter.formatTopic must not be dragged in by constructor edit");
  });

  // ---- PR #20 e2e: sibling .d.ts pure getter fallback, side-effecting getter reject, ClassDeclaration diagnostic, pure helpers ----
  writeRel(
    "src/stream-types.ts",
    `export class RawStream {
  public readonly id: number = 1;
}
export class StreamChannel {
  constructor(public readonly inner) {}
  public get rawStream() {
    return this.inner;
  }
}
let sideTicks = 0;
export class NoisyChannel {
  public get rawStream() {
    return this.noisyGetter;
  }
  public get noisyGetter(): RawStream {
    sideTicks += 1;
    return new RawStream();
  }
}
export class CustomFailure extends Error {}
export class UnsupportedBox {
  public readonly id: number;
  constructor(id: number) { this.id = id; }
}
`,
  );
  writeRel(
    "src/stream-types.d.ts",
    `export declare class RawStream {
  readonly id: number;
}
export declare class StreamChannel {
  readonly inner: RawStream;
  get rawStream(): RawStream;
  constructor(inner: RawStream);
}
export declare class NoisyChannel {
  get rawStream(): RawStream;
}
export declare class CustomFailure extends Error {}
export declare class UnsupportedBox {
  readonly id: number;
  constructor(id: number);
}
`,
  );
  writeRel(
    "src/stream-helpers.ts",
    `export let READY_ERR = "not ready";
export function requireReady<T>(v: T | null | undefined, msg: string): T {
  if (!v) throw new Error(msg);
  return v;
}
export function readCode<T extends { code: string }>(item: T): string {
  return item.code.toUpperCase();
}
export const formatCode = readCode;
`,
  );
  writeRel(
    "src/stream-adapter.ts",
    `import { CustomFailure, NoisyChannel, StreamChannel, UnsupportedBox } from "./stream-types.js";
import { READY_ERR } from "./stream-helpers.js";

abstract class BaseStreamAdapter {
  public abstract unwrap<T>(): T;
}

export class StreamAdapter extends BaseStreamAdapter {
  private channel: StreamChannel | null = null;
  private noisy: NoisyChannel | null = null;

  public unwrap<T>(): T {
    if (!this.channel) {
      throw new Error(READY_ERR);
    }
    return this.channel.rawStream as T;
  }

  public unwrapNoisy<T>(): T {
    if (!this.noisy) {
      throw new Error(READY_ERR);
    }
    return this.noisy.rawStream as T;
  }
}

export function normalizeTag(item: { code: string; count: number }): string {
  return Number.isInteger(item.count) ? item.code.toUpperCase() : "";
}

export function throwCustom(flag: boolean): number {
  if (flag) throw new CustomFailure("bad");
  return 1;
}

export function makeBox(n: number): number {
  return new UnsupportedBox(n).id;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "pr20 e2e base");
  const pr20Base = git("rev-parse", "HEAD");

  writeRel(
    "src/stream-adapter.ts",
    `import { CustomFailure, NoisyChannel, StreamChannel, UnsupportedBox } from "./stream-types.js";
import { formatCode, READY_ERR, requireReady } from "./stream-helpers.js";

abstract class BaseStreamAdapter {
  public abstract unwrap<T>(): T;
}

export class StreamAdapter extends BaseStreamAdapter {
  private channel: StreamChannel | null = null;
  private noisy: NoisyChannel | null = null;

  public unwrap<T>(): T {
    return requireReady(this.channel, READY_ERR).rawStream as T;
  }

  public unwrapNoisy<T>(): T {
    return requireReady(this.noisy, READY_ERR).rawStream as T;
  }
}

function normalizeTagImpl(item: { code: string; count: number }): string {
  return Number.isInteger(item.count) ? formatCode(item) : "";
}
export const normalizeTag = normalizeTagImpl;

export function throwCustom(flag: boolean): number {
  if (!flag) return 1;
  throw new CustomFailure("bad");
}

export function makeBox(n: number): number {
  const b = new UnsupportedBox(n);
  return b.id;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "pr20 e2e clean refactor");
  const pr20Clean = git("rev-parse", "HEAD");

  await test("e2e: PR #20 sibling .d.ts pure getter, toUpperCase/Number.isInteger/const-alias/constrained-generic prove Lean-equiv (0 axioms) while rejecting chained/side-effecting getter and reporting ClassDeclaration accurately", () => {
    const res = runDiff([`${pr20Base}..${pr20Clean}`, "--json"]);
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0, `unexpected semantic-change: ${JSON.stringify(report.entries.filter((e) => e.verdict === "semantic-change"))}`);

    for (const goodName of ["StreamAdapter.unwrap", "normalizeTag", "throwCustom"]) {
      const entry = report.entries.find((e) => e.displayName === goodName);
      assert.ok(entry, `expected ${goodName} entry`);
      assert.equal(entry.verdict, "proven", `expected ${goodName} proven, got ${JSON.stringify(entry)}`);
      assert.equal(entry.proofMethod, "lean");
      assert.equal(entry.customAxioms, 0);
      assert.equal(entry.fuzz.status, "passed");
    }

    // Soundness: chained getter (`return this.noisyGetter`) MUST stay unverified even with sibling `.d.ts`.
    const noisyEntry = report.entries.find((e) => e.displayName === "StreamAdapter.unwrapNoisy");
    assert.ok(noisyEntry, "expected StreamAdapter.unwrapNoisy entry");
    assert.equal(noisyEntry.verdict, "unverified", `expected StreamAdapter.unwrapNoisy unverified, got ${JSON.stringify(noisyEntry)}`);

    // Accurate ClassDeclaration skipped-decl diagnostic (must NOT say "not found").
    const boxEntry = report.entries.find((e) => e.displayName === "makeBox");
    assert.ok(boxEntry, "expected makeBox entry");
    assert.equal(boxEntry.verdict, "unverified");
    const msgText = (boxEntry.reasons ?? []).map((r) => r.message).join("\n");
    assert.ok(!msgText.includes("not found"), `expected accurate ClassDeclaration reason instead of 'not found', got: ${msgText}`);
    assert.ok(msgText.includes("UnsupportedBox"), `expected UnsupportedBox diagnostic, got: ${msgText}`);
  });

  // ---- PR #22 unit checks: cross-file base import hygiene, mutable let/var reject, transitive __self projection ----
  await test("unit: PR #22 cross-file base import/type propagation is hygienic and rejects mutable/non-exported base let/var", () => {
    const baseRoot = mkdtempSync(join(tmpdir(), "reproof-pr22-base-"));
    try {
      mkdirSync(join(baseRoot, "shared"), { recursive: true });
      mkdirSync(join(baseRoot, "core"), { recursive: true });
      mkdirSync(join(baseRoot, "impl", "nested"), { recursive: true });
      writeFileSync(
        join(baseRoot, "shared", "codec.ts"),
        `export interface PacketSpec { id: string; }\nexport function normalizeTag(s: string): string { return s.trim(); }\n`,
      );
      writeFileSync(
        join(baseRoot, "core", "base-worker.ts"),
        `import { normalizeTag, type PacketSpec } from "../shared/codec.js";
export abstract class BaseWorker {
  protected spec: PacketSpec = { id: "a" };
  protected clean(s: string): string {
    const t = setTimeout(() => {}, 10);
    clearTimeout(t);
    return normalizeTag(s) + ":" + this.spec.id;
  }
}
`,
      );
      writeFileSync(
        join(baseRoot, "core", "mut-base.ts"),
        `export let sharedCount = 0;
let localCounter = 0;
export abstract class MutBase {
  protected readExported(): number { return sharedCount; }
  protected readLocal(): number { return localCounter; }
}
`,
      );
      const childPath = join(baseRoot, "impl", "nested", "child-worker.ts");
      const childSrc = `import { BaseWorker } from "../../core/base-worker.js";
const normalizeTag = (_s: string): string => "WRONG_SHADOW";
export class ChildWorker extends BaseWorker {
  public run(s: string): string { return this.clean(s) + normalizeTag(s); }
}
`;
      const desugared = desugarClasses(childSrc, childPath, "ChildWorker__run", (_n, msg) => {
        throw new Error(msg);
      });
      // Re-resolved relative specifier from core/base-worker.ts -> impl/nested/child-worker.ts is ../../shared/codec.js
      assert.ok(desugared.source.includes("../../shared/codec.js"), `expected re-resolved relative path in:\n${desugared.source}`);
      assert.ok(/import\s+\{\s*normalizeTag\s+as\s+__reproof_base_\d+_normalizeTag\s*\}/.test(desugared.source), `expected hygienic value alias in:\n${desugared.source}`);
      assert.ok(/import\s+type\s+\{\s*PacketSpec\s+as\s+__reproof_base_\d+_PacketSpec\s*\}/.test(desugared.source), `expected hygienic type alias in:\n${desugared.source}`);
      // Original subclass local `normalizeTag` call must remain intact (not renamed) while base call uses alias.
      assert.ok(desugared.source.includes("normalizeTag(s)"), "subclass local normalizeTag call should be preserved");
      assert.ok(/__reproof_base_\d+_normalizeTag\(s\)/.test(desugared.source), "inherited base call must use hygienic alias");

      // Negative: mutable exported `let` and non-exported `let` in base file MUST be rejected.
      const mutSubPath = join(baseRoot, "impl", "nested", "mut-child.ts");
      const mutSubSrc = `import { MutBase } from "../../core/mut-base.js";
export class MutChild extends MutBase {
  public a(): number { return this.readExported(); }
  public b(): number { return this.readLocal(); }
}
`;
      assert.throws(
        () => desugarClasses(mutSubSrc, mutSubPath, "MutChild__a", (_n, msg) => { throw new Error(msg); }),
        /mutable base-module binding 'sharedCount'/,
      );
      assert.throws(
        () => desugarClasses(mutSubSrc, mutSubPath, "MutChild__b", (_n, msg) => { throw new Error(msg); }),
        /mutable base-module binding 'localCounter'/,
      );
    } finally {
      rmSync(baseRoot, { recursive: true, force: true });
    }
  });

  await test("unit: PR #22 transitive __self projection allows untouched-field refactors and rejects touched renamed fields & escaping this", async () => {
    const beforeSrc = `export class Pipeline {
  private prefix: string = "p:";
  private count: number = 0;
  private processedInboundByMessage: Record<string, boolean> = {};
  private format(s: string): string { return this.prefix + s; }
  private remember(id: string): boolean {
    if (this.processedInboundByMessage[id]) return false;
    this.processedInboundByMessage[id] = true;
    return true;
  }
  public deliver(s: string): string { this.count += 1; return this.format(s); }
  public accept(id: string): boolean { this.count += 1; return this.remember(id); }
  public leakArg(fn: (x: unknown) => boolean): boolean { this.count += 1; return fn(this); }
  public leakRet(): unknown { this.count += 1; return this; }
  public leakDyn(k: string): unknown { this.count += 1; return (this as any)[k]; }
}
`;
    const afterSrc = `export class Pipeline {
  private prefix: string = "p:";
  private count: number = 0;
  private inboundDeduplicator: Record<string, boolean> = {};
  private format(s: string): string { return this.prefix + s; }
  private remember(id: string): boolean {
    if (this.inboundDeduplicator[id]) return false;
    this.inboundDeduplicator[id] = true;
    return true;
  }
  public deliver(s: string): string { const out = this.format(s); this.count = this.count + 1; return out; }
  public accept(id: string): boolean { this.count += 1; return this.remember(id); }
  public leakArg(fn: (x: unknown) => boolean): boolean { this.count += 1; return fn(this); }
  public leakRet(): unknown { this.count += 1; return this; }
  public leakDyn(k: string): unknown { this.count += 1; return (this as any)[k]; }
}
`;
    // Positive: `deliver` transitively touches only `prefix` + `count` (NOT renamed field) -> passes fuzz!
    const okRes = await fuzzSourcePair(beforeSrc, afterSrc, "pipeline.ts", "pipeline.ts", "Pipeline__deliver", 150);
    assert.equal(okRes.ok, true, `expected Pipeline__deliver to pass fuzz, got ${JSON.stringify(okRes)}`);

    // Negative: `accept` transitively touches renamed field via `this.remember()` -> MUST fail layout check!
    const layoutRes = await fuzzSourcePair(beforeSrc, afterSrc, "pipeline.ts", "pipeline.ts", "Pipeline__accept", 150);
    assert.equal(layoutRes.ok, false);
    assert.ok(layoutRes.error?.includes("class instance state layout changed"), `expected layout error, got ${JSON.stringify(layoutRes)}`);

    // Negative: escaping `this` (arg, return, dynamic index) MUST be rejected cleanly by desugarClasses!
    for (const entry of ["Pipeline__leakArg", "Pipeline__leakRet", "Pipeline__leakDyn"]) {
      assert.throws(
        () => desugarClasses(beforeSrc, "pipeline.ts", entry, (_n, msg) => { throw new Error(msg); }),
        /escaping or dynamically-indexed 'this'/,
        `expected ${entry} to reject escaping/dynamic this`,
      );
    }

    // Negative: stateless non-`extends` class swapping `this.a` for `this.b` MUST preserve named `__self` and reject!
    const statelessBefore = `export class Pair {
  constructor(private readonly a: number, private readonly b: number) {}
  public pick(): number { return this.a; }
}
`;
    const statelessAfter = `export class Pair {
  constructor(private readonly a: number, private readonly b: number) {}
  public pick(): number { return this.b; }
}
`;
    const swapRes = await fuzzSourcePair(statelessBefore, statelessAfter, "pair.ts", "pair.ts", "Pair__pick", 150);
    assert.equal(swapRes.ok, false, `expected stateless field swap this.a -> this.b to fail, got ${JSON.stringify(swapRes)}`);
    assert.ok(swapRes.error?.includes("class instance state layout changed"), `expected layout mismatch, got ${JSON.stringify(swapRes)}`);

    // Nested object-literal method preserves its own `this.x` (NOT rewritten to class `__field_x`),
    // while unbound method tear-off MUST still be rejected.
    const nestedThisSrc = `export class Holder {
  private x: number = 1;
  private helper(): number { return this.x; }
  public objMethod(): number { const o = { x: 2, f() { return this.x; } }; return o.f(); }
  public tearOff(): unknown { return this.helper; }
}
`;
    const objDesugared = desugarClasses(nestedThisSrc, "holder.ts", "Holder__objMethod", (_n, msg) => { throw new Error(msg); });
    assert.ok(objDesugared.source.includes("f() { return this.x; }"), `expected inner object method this.x preserved:\n${objDesugared.source}`);
    assert.ok(!objDesugared.source.includes("__field_x"), `expected outer class field x untouched:\n${objDesugared.source}`);
    assert.throws(
      () => desugarClasses(nestedThisSrc, "holder.ts", "Holder__tearOff", (_n, msg) => { throw new Error(msg); }),
      /unbound method 'this\.helper'/,
    );
  });

  await test("unit: PR #22 cross-file switch/case local shadowing and base-module builtin shadowing are sound", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-pr22-scope-"));
    try {
      writeFileSync(
        join(tmpDir, "base.ts"),
        `export const x = 100;
export const y = 200;
export abstract class SwitchBase {
  protected pick(k: number): number {
    switch (k) {
      case 1:
        const y = 1;
        return y;
      default:
        return x;
    }
  }
}
`,
      );
      writeFileSync(
        join(tmpDir, "shadow_builtin_base.ts"),
        `let console = { log: (_s: string) => {} };
export abstract class ShadowBuiltinBase {
  protected ping(): number { console.log("hi"); return 1; }
}
`,
      );
      const subPath = join(tmpDir, "sub.ts");
      const subSrc = `import { SwitchBase } from "./base.js";
export class SwitchChild extends SwitchBase {
  public run(k: number): number { return this.pick(k); }
}
`;
      const desugared = desugarClasses(subSrc, subPath, "SwitchChild__run", (_n, msg) => { throw new Error(msg); });
      // `const y = 1; return y;` inside `case 1` must keep local `y` (NOT rewritten to base alias),
      // while `default: return x;` uses the hoisted base alias for `x`.
      assert.ok(desugared.source.includes("const y = 1;\n        return y;"), `expected local case const y preserved:\n${desugared.source}`);
      assert.ok(/return __reproof_base_\d+_x;/.test(desugared.source), `expected base export x aliased:\n${desugared.source}`);

      const shadowSubPath = join(tmpDir, "shadow_sub.ts");
      const shadowSubSrc = `import { ShadowBuiltinBase } from "./shadow_builtin_base.js";
export class ShadowChild extends ShadowBuiltinBase {
  public run(): number { return this.ping(); }
}
`;
      assert.throws(
        () => desugarClasses(shadowSubSrc, shadowSubPath, "ShadowChild__run", (_n, msg) => { throw new Error(msg); }),
        /mutable base-module binding 'console'/,
      );
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  // ---- Cross-file internal helper coverage & generic npm .d.ts / cross-file const-init resolution ----
  await test("unit: resolveConstInitCrossFile and resolvePackageDtsExport resolve cross-file consts, bundled .d.ts aliases, and @types/*", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-dts-res-"));
    try {
      mkdirSync(join(tmpDir, "src", "utils"), { recursive: true });
      writeFileSync(join(tmpDir, "src", "constants.ts"), `export const MODES = ["fast", "safe", "strict"] as const;\n`);
      writeFileSync(join(tmpDir, "src", "types.ts"), `import type { MODES } from "./constants";\nexport type Mode = typeof MODES[number];\n`);

      // Bundled package with Rollup-style chunk aliases and exports pointing to .js (sibling .d.ts).
      const pkgA = join(tmpDir, "node_modules", "synth-sem");
      mkdirSync(join(pkgA, "dist"), { recursive: true });
      writeFileSync(
        join(pkgA, "package.json"),
        JSON.stringify({ name: "synth-sem", version: "1.2.3", exports: { ".": "./dist/index.js" } }),
      );
      writeFileSync(join(pkgA, "dist", "index.js"), `export const parseTag = (s) => s;\n`);
      writeFileSync(
        join(pkgA, "dist", "chunk-a.d.ts"),
        `interface TagRecord { label: string; level: number; }\ndeclare function parseTag(s: string): TagRecord | null;\ndeclare function parseTag(s: TagRecord): TagRecord | null;\nexport { parseTag as d, TagRecord as v };\n`,
      );
      writeFileSync(
        join(pkgA, "dist", "index.d.ts"),
        `import { d as parseTag, v as TagRecord } from "./chunk-a.js";\nexport { parseTag, type TagRecord };\n`,
      );

      // Pure JS package with separate @types/* using `export =`.
      const pkgB = join(tmpDir, "node_modules", "synth-ast");
      const typesB = join(tmpDir, "node_modules", "@types", "synth-ast");
      mkdirSync(pkgB, { recursive: true });
      mkdirSync(typesB, { recursive: true });
      writeFileSync(join(pkgB, "package.json"), JSON.stringify({ name: "synth-ast", version: "2.0.0", main: "index.js" }));
      writeFileSync(join(pkgB, "index.js"), `module.exports = {};\n`);
      writeFileSync(join(typesB, "package.json"), JSON.stringify({ name: "@types/synth-ast", version: "2.0.1", types: "index.d.ts" }));
      writeFileSync(join(typesB, "index.d.ts"), `declare namespace api { interface Node { kind: string; } }\nexport = api;\n`);

      const loader = new CrossFileTypeLoader([join(tmpDir, "src", "utils")]);
      const typesEnv = loader.loadModule(join(tmpDir, "src", "utils"), "../types");
      assert.ok(typesEnv, "expected ../types module to load");
      const modeInit = resolveConstInitCrossFile(typesEnv, "MODES", loader);
      assert.ok(modeInit, "expected cross-file MODES const initializer");
      assert.ok(modeInit.init.getText(modeInit.env.sf).includes('"fast"'));

      const fnHit = resolvePackageDtsExport(loader, join(tmpDir, "src", "utils"), "synth-sem", "parseTag");
      assert.ok(fnHit && fnHit.kind === "function", `expected function export, got ${fnHit?.kind}`);
      assert.equal(fnHit.decls.length, 2, "expected both function overloads");
      assert.equal(fnHit.pkgVersion, "1.2.3");
      const origHash = fnHit.contentHash;

      const recHit = resolvePackageDtsExport(loader, join(tmpDir, "src", "utils"), "synth-sem", "TagRecord");
      assert.ok(recHit && recHit.kind === "interface", `expected interface export, got ${recHit?.kind}`);
      assert.equal(recHit.node.name.text, "TagRecord");

      // Mutating package version/runtime must change contentHash.
      writeFileSync(
        join(pkgA, "package.json"),
        JSON.stringify({ name: "synth-sem", version: "1.2.4", exports: { ".": "./dist/index.js" } }),
      );
      const loader2 = new CrossFileTypeLoader([join(tmpDir, "src", "utils")]);
      const fnHit2 = resolvePackageDtsExport(loader2, join(tmpDir, "src", "utils"), "synth-sem", "parseTag");
      assert.ok(fnHit2 && fnHit2.contentHash !== origHash, "expected package version bump to change contentHash");

      const astHit = resolvePackageDtsExport(loader, join(tmpDir, "src", "utils"), "synth-ast", "default");
      assert.ok(astHit && astHit.kind === "namespace", `expected @types namespace export, got ${astHit?.kind}`);
      assert.equal(astHit.pkgVersion, "2.0.0+types:2.0.1");
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  await test("unit: computeCrossFileCoveredAddedCallables covers Lean-proven internal helpers and rejects uncalled/re-exported/entrypoint/effectful/unproven cases", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-cross-cover-"));
    try {
      const helperText = `function normalizeStep(n: number): number { return n + 1; }\nexport function sharedScale(n: number, k: number): number { return normalizeStep(n) * k; }\nexport function unusedExtra(n: number): number { return n * 9; }\n`;
      const callerAText = `import { sharedScale } from "./shared/scale";\nexport function calcA(n: number): number { return sharedScale(n, 2); }\n`;
      const callerBText = `import { sharedScale } from "./shared/scale";\nexport function calcB(n: number): number { return sharedScale(n, 3); }\n`;

      const files = [
        { status: "A", beforePath: "src/shared/scale.ts", afterPath: "src/shared/scale.ts", beforeText: null, afterText: helperText },
        { status: "M", beforePath: "src/a.ts", afterPath: "src/a.ts", beforeText: `export function calcA(n: number): number { return (n + 1) * 2; }\n`, afterText: callerAText },
        { status: "M", beforePath: "src/b.ts", afterPath: "src/b.ts", beforeText: `export function calcB(n: number): number { return (n + 1) * 3; }\n`, afterText: callerBText },
      ];
      const addedPairs = extractChangedCallables(files[0]).filter((p) => p.changeKind === "added");
      const allProven = [
        { file: "src/a.ts", name: "calcA", displayName: "calcA", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0 },
        { file: "src/b.ts", name: "calcB", displayName: "calcB", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0 },
      ];

      // 1. Positive: sharedScale + private normalizeStep covered; unusedExtra stays uncovered.
      const cov1 = computeCrossFileCoveredAddedCallables(files, addedPairs, allProven, tmpDir);
      assert.ok(cov1.has("src/shared/scale.ts::sharedScale"), "sharedScale should be covered");
      assert.ok(cov1.has("src/shared/scale.ts::normalizeStep"), "private normalizeStep should be covered transitively");
      assert.equal(cov1.has("src/shared/scale.ts::unusedExtra"), false, "uncalled unusedExtra must stay uncovered");

      // 2. Negative: if ANY caller is unverified (not Lean-proven), sharedScale must NOT be covered.
      const oneUnverified = [
        allProven[0],
        { ...allProven[1], verdict: "unverified", proofMethod: undefined },
      ];
      const covUnv = computeCrossFileCoveredAddedCallables(files, addedPairs, oneUnverified, tmpDir);
      assert.equal(covUnv.size, 0, "unverified caller must block cross-file helper coverage");

      // 3. Negative: if re-exported by a barrel file, must NOT be covered.
      const filesWithBarrel = [
        ...files,
        { status: "M", beforePath: "src/index.ts", afterPath: "src/index.ts", beforeText: "", afterText: `export { sharedScale } from "./shared/scale";\n` },
      ];
      const covBarrel = computeCrossFileCoveredAddedCallables(filesWithBarrel, addedPairs, allProven, tmpDir);
      assert.equal(covBarrel.size, 0, "re-exported helper module must NOT be covered");

      // 4. Negative: if listed in package.json exports (exact OR multi-segment wildcard) or malformed package.json, must NOT be covered.
      writeFileSync(
        join(tmpDir, "package.json"),
        JSON.stringify({ name: "pkg", exports: { "./scale": "./dist/shared/scale.js" } }),
      );
      const covPkg = computeCrossFileCoveredAddedCallables(files, addedPairs, allProven, tmpDir);
      assert.equal(covPkg.size, 0, "package.json exact entrypoint must NOT be covered");
      writeFileSync(
        join(tmpDir, "package.json"),
        JSON.stringify({ name: "pkg", exports: { "./*": "./dist/*.js" } }),
      );
      const covPkgWild = computeCrossFileCoveredAddedCallables(files, addedPairs, allProven, tmpDir);
      assert.equal(covPkgWild.size, 0, "package.json multi-segment wildcard export must NOT be covered");
      writeFileSync(join(tmpDir, "package.json"), "{ invalid json");
      const covPkgBad = computeCrossFileCoveredAddedCallables(files, addedPairs, allProven, tmpDir);
      assert.equal(covPkgBad.size, 0, "malformed package.json must fail closed");
      rmSync(join(tmpDir, "package.json"));

      // 4b. Negative: two-step re-export (`import { ... }; export { ... }` or `export default`) must NOT be covered.
      const filesTwoStepBarrel = [
        ...files,
        {
          status: "M",
          beforePath: "src/index.ts",
          afterPath: "src/index.ts",
          beforeText: "",
          afterText: `import { sharedScale } from "./shared/scale";\nexport { sharedScale };\n`,
        },
      ];
      assert.equal(
        computeCrossFileCoveredAddedCallables(filesTwoStepBarrel, addedPairs, allProven, tmpDir).size,
        0,
        "two-step re-exported helper module must NOT be covered",
      );

      // 5. Negative: if helper file has top-level side effects (incl. computed key, destructuring default, Object.freeze/assign on ident), must NOT be covered.
      for (const badInit of [
        `console.log("init");`,
        `const BAD_KEY = { [Date.now()]: 1 };`,
        `const { a = Date.now() } = {};`,
        `const FROZEN = Object.freeze(globalThis);`,
        `const ASSIGNED = Object.assign(globalThis, { x: 1 });`,
      ]) {
        const effectFiles = [
          { ...files[0], afterText: `${badInit}\n${helperText}` },
          files[1],
          files[2],
        ];
        const covEff = computeCrossFileCoveredAddedCallables(effectFiles, addedPairs, allProven, tmpDir);
        assert.equal(covEff.size, 0, `helper with impure top-level '${badInit}' must NOT be covered`);
      }

      // 6. Scoped namespace member access: `ns.unusedExtra` in another function must NOT be attributed to proven caller `calcA`.
      const nsCallerText = `import * as scaleMod from "./shared/scale";\nexport function calcA(n: number): number { return scaleMod.sharedScale(n, 2); }\nexport function otherFn(n: number): number { return scaleMod.unusedExtra(n); }\n`;
      const nsFiles = [
        files[0],
        { ...files[1], afterText: nsCallerText },
      ];
      const nsCov = computeCrossFileCoveredAddedCallables(nsFiles, addedPairs, [allProven[0]], tmpDir);
      assert.ok(nsCov.has("src/shared/scale.ts::sharedScale"), "namespace-called sharedScale should be covered");
      assert.equal(
        nsCov.has("src/shared/scale.ts::unusedExtra"),
        false,
        "namespace member accessed only in a different function must NOT be falsely covered",
      );
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  // ---- E2E: cross-file extracted internal helper module proves clean under --strict (exit 0) ----
  writeRel(
    "src/dedup-left.ts",
    `export function leftScore(x: number): number {
  const base = x + 1;
  return base * 2;
}
`,
  );
  writeRel(
    "src/dedup-right.ts",
    `export function rightScore(x: number): number {
  const base = x + 1;
  return base * 3;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "cross-file dedup base");
  const crossDedupBase = git("rev-parse", "HEAD");

  writeRel(
    "src/shared-score.ts",
    `function bumpBase(x: number): number {
  return x + 1;
}

export function scaledScore(x: number, factor: number): number {
  return bumpBase(x) * factor;
}
`,
  );
  writeRel(
    "src/dedup-left.ts",
    `import { scaledScore } from "./shared-score";

export function leftScore(x: number): number {
  return scaledScore(x, 2);
}
`,
  );
  writeRel(
    "src/dedup-right.ts",
    `import { scaledScore } from "./shared-score";

export function rightScore(x: number): number {
  return scaledScore(x, 3);
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "cross-file dedup clean");
  const crossDedupClean = git("rev-parse", "HEAD");

  await test("e2e: cross-file extracted internal helper module passes reproof diff --strict (exit 0, 0 axioms)", () => {
    const res = runDiff([`${crossDedupBase}..${crossDedupClean}`, "--strict", "--json"]);
    assert.equal(res.status, 0, `expected exit 0 under --strict, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 0);
    assert.equal(report.counts.proven, 2);
    for (const name of ["leftScore", "rightScore"]) {
      const entry = report.entries.find((e) => e.displayName === name);
      assert.ok(entry && entry.verdict === "proven" && entry.proofMethod === "lean" && entry.customAxioms === 0);
    }
  });

  // ---- Wave 2: Unchanged-caller congruence (unit + e2e) ----
  await test("unit: computeCongruentUnchangedCallers proves unchanged callers of proven callees and rejects changed consts/imports/shadowing/unproven callees/kind-changes", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-congruence-"));
    try {
      const baseSrc = `import { extA } from "./ext";
const SCALE = 2;
function pureCore(n: number): number { return n * SCALE + 1; }
function helperPass(n: number): number { return pureCore(n); }
export function callerOuter(n: number): string { return JSON.stringify({ v: helperPass(n), e: extA(n) }); }
`;
      const cleanAfter = `import { extA } from "./ext";
const SCALE = 2;
function pureCore(n: number): number { return 1 + n * SCALE; }
function helperPass(n: number): number { return pureCore(n); }
export function callerOuter(n: number): string { return JSON.stringify({ v: helperPass(n), e: extA(n) }); }
`;
      const files = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: cleanAfter }];
      const entries = [
        { file: "src/mod.ts", name: "pureCore", displayName: "pureCore", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: ["propext"], fuzzStatus: "passed" },
        { file: "src/mod.ts", name: "helperPass", displayName: "helperPass", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        { file: "src/mod.ts", name: "callerOuter", displayName: "callerOuter", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];

      // 1. Positive: unchanged helperPass and callerOuter (even using JSON.stringify) prove via congruence.
      const cong1 = computeCongruentUnchangedCallers(files, entries, tmpDir);
      assert.ok(cong1.has("src/mod.ts::helperPass"), "helperPass should be congruent");
      assert.ok(cong1.has("src/mod.ts::callerOuter"), "callerOuter should be congruent");
      assert.deepEqual(cong1.get("src/mod.ts::callerOuter")?.provenCallees, ["pureCore"]);

      // 2. Negative: if pureCore is unverified, callers must NOT be marked congruent.
      const unvEntries = [
        { ...entries[0], verdict: "unverified", proofMethod: undefined },
        entries[1],
        entries[2],
      ];
      assert.equal(computeCongruentUnchangedCallers(files, unvEntries, tmpDir).size, 0);

      // 3. Negative: if a referenced const changed (SCALE = 3), congruence must NOT fire.
      const changedConstAfter = cleanAfter.replace("const SCALE = 2;", "const SCALE = 3;");
      const constFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: changedConstAfter }];
      const constEntries = [
        entries[0],
        entries[1],
        { ...entries[2], file: "src/mod.ts" },
      ];
      // helperPass/callerOuter do not directly read SCALE, only pureCore does; add a caller reading SCALE directly:
      const scaleCallerBefore = `${baseSrc}export function readScale(n: number): string { return JSON.stringify(pureCore(n) + SCALE); }\n`;
      const scaleCallerAfter = `${changedConstAfter}export function readScale(n: number): string { return JSON.stringify(pureCore(n) + SCALE); }\n`;
      const scaleFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: scaleCallerBefore, afterText: scaleCallerAfter }];
      const scaleEntries = [...constEntries, { file: "src/mod.ts", name: "readScale", displayName: "readScale", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" }];
      assert.equal(computeCongruentUnchangedCallers(scaleFiles, scaleEntries, tmpDir).has("src/mod.ts::readScale"), false, "caller reading changed const SCALE must NOT be congruent");

      // 4. Negative: if an import binding referenced by callerOuter changed (`./ext` -> `./ext2`), must NOT be congruent.
      const changedImpAfter = cleanAfter.replace(`from "./ext"`, `from "./ext2"`);
      const impFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: changedImpAfter }];
      const impCong = computeCongruentUnchangedCallers(impFiles, entries, tmpDir);
      assert.equal(impCong.has("src/mod.ts::callerOuter"), false, "caller referencing changed import extA must NOT be congruent");
      assert.ok(impCong.has("src/mod.ts::helperPass"), "helperPass does not reference extA and stays congruent");

      // 5. Negative: if a side-effect import was added, congruence must NOT fire anywhere in the file.
      const sideEffFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: `import "./polyfill";\n${cleanAfter}` }];
      assert.equal(computeCongruentUnchangedCallers(sideEffFiles, entries, tmpDir).size, 0, "added side-effect import must block congruence");

      // 6. Negative: if a newly added function shadows a global referenced by callerOuter (`JSON`), must NOT be congruent.
      const shadowAfter = `${cleanAfter}const JSON = { stringify: (_x: unknown) => "" };\n`;
      const shadowFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: shadowAfter }];
      assert.equal(computeCongruentUnchangedCallers(shadowFiles, entries, tmpDir).has("src/mod.ts::callerOuter"), false, "shadowing JSON must block congruence");

      // 7. Negative: if pureCore changed callable kind (function decl -> const arrow), must NOT be congruent.
      const kindChangeAfter = cleanAfter.replace("function pureCore(n: number): number { return 1 + n * SCALE; }", "const pureCore = (n: number): number => 1 + n * SCALE;");
      const kindFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: kindChangeAfter }];
      assert.equal(computeCongruentUnchangedCallers(kindFiles, entries, tmpDir).size, 0, "callable kind change (function -> arrow) must block congruence");

      // 8. Negative: if an imported module `./ext.ts` was modified in the same diff with an unverified export `extA`, callerOuter must NOT be congruent.
      const multiFiles = [
        files[0],
        { status: "M", beforePath: "src/ext.ts", afterPath: "src/ext.ts", beforeText: `export function extA(n: number): number { return n; }\n`, afterText: `export function extA(n: number): number { return Date.now() + n; }\n` },
      ];
      const multiEntries = [
        ...entries,
        { file: "src/ext.ts", name: "extA", displayName: "extA", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      assert.equal(computeCongruentUnchangedCallers(multiFiles, multiEntries, tmpDir).has("src/mod.ts::callerOuter"), false, "caller importing unverified modified cross-file symbol must NOT be congruent");

      // 9. Negative: added top-level control flow (`if (true) {}`) or empty side-effect import (`import {} from "./side"`) or impure top-level const (`const _ = initGlobal()`) blocks congruence.
      const topIfFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: `if (Math.random() > 2) {}\n${cleanAfter}` }];
      assert.equal(computeCongruentUnchangedCallers(topIfFiles, entries, tmpDir).size, 0, "added top-level if-statement must block congruence");

      const emptyImpFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: `import {} from "./polyfill";\n${cleanAfter}` }];
      assert.equal(computeCongruentUnchangedCallers(emptyImpFiles, entries, tmpDir).size, 0, "added empty side-effect import must block congruence");

      const impureConstFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: `${cleanAfter}const _init = Date.now();\n` }];
      assert.equal(computeCongruentUnchangedCallers(impureConstFiles, entries, tmpDir).size, 0, "added impure top-level const must block congruence");

      // 10. Negative + positive: class wildcard (`Cls__*`) blocks congruence on an unchanged method escaping `this`
      //     when a sibling method is unproven, while an isolated unchanged method calling only `this.good` still proves.
      const clsBefore = `export class Box {
  good(x: number): number { return x + 1; }
  bad(x: number): number { return x + 2; }
  cleanCaller(x: number): string { return JSON.stringify(this.good(x)); }
  dispatch(k: string, x: number): number { return (this as any)[k](this.good(x)); }
}
`;
      const clsAfter = `export class Box {
  good(x: number): number { return 1 + x; }
  bad(x: number): number { return x + 3; }
  cleanCaller(x: number): string { return JSON.stringify(this.good(x)); }
  dispatch(k: string, x: number): number { return (this as any)[k](this.good(x)); }
}
`;
      const clsFiles = [{ status: "M", beforePath: "src/box.ts", afterPath: "src/box.ts", beforeText: clsBefore, afterText: clsAfter }];
      const clsEntries = [
        { file: "src/box.ts", name: "Box__good", displayName: "Box.good", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/box.ts", name: "Box__bad", displayName: "Box.bad", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        { file: "src/box.ts", name: "Box__cleanCaller", displayName: "Box.cleanCaller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        { file: "src/box.ts", name: "Box__dispatch", displayName: "Box.dispatch", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      const clsCong = computeCongruentUnchangedCallers(clsFiles, clsEntries, tmpDir);
      assert.equal(clsCong.has("src/box.ts::Box__dispatch"), false, "escaping-this method must NOT be congruent when sibling method is unproven");
      assert.equal(clsCong.has("src/box.ts::Box__cleanCaller"), true, "isolated unchanged method calling only proven this.good should be congruent");

      // 11. Negative: unchanged impure top-level initializer calling an unproven modified helper blocks congruence for the whole file.
      const bootBefore = `function goodFn(x: number): number { return x + 1; }
function badFn(): number { return 1; }
const _boot = badFn();
export function caller(x: number): string { return JSON.stringify(goodFn(x)); }
`;
      const bootAfter = `function goodFn(x: number): number { return 1 + x; }
function badFn(): number { return 2; }
const _boot = badFn();
export function caller(x: number): string { return JSON.stringify(goodFn(x)); }
`;
      const bootFiles = [{ status: "M", beforePath: "src/boot.ts", afterPath: "src/boot.ts", beforeText: bootBefore, afterText: bootAfter }];
      const bootEntries = [
        { file: "src/boot.ts", name: "goodFn", displayName: "goodFn", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/boot.ts", name: "badFn", displayName: "badFn", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        { file: "src/boot.ts", name: "caller", displayName: "caller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      assert.equal(computeCongruentUnchangedCallers(bootFiles, bootEntries, tmpDir).size, 0, "impure top-level init reaching unproven helper must block congruence");

      // 12. Negative: const function expression -> const arrow function change must NOT allow congruence.
      const fnExprBefore = `const pureCore = function(n: number): number { return n + 1; };
export function caller(n: number): string { return JSON.stringify(pureCore(n)); }
`;
      const fnExprAfter = `const pureCore = (n: number): number => 1 + n;
export function caller(n: number): string { return JSON.stringify(pureCore(n)); }
`;
      const fnExprFiles = [{ status: "M", beforePath: "src/fnexpr.ts", afterPath: "src/fnexpr.ts", beforeText: fnExprBefore, afterText: fnExprAfter }];
      const fnExprEntries = [
        { file: "src/fnexpr.ts", name: "pureCore", displayName: "pureCore", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/fnexpr.ts", name: "caller", displayName: "caller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      assert.equal(computeCongruentUnchangedCallers(fnExprFiles, fnExprEntries, tmpDir).size, 0, "const function-expr -> arrow change must block congruence");

      // 13. Negative: unproven class member blocks callers via `new Base()` AND via subclass `Sub extends Base`.
      const inheritBefore = `function pureCore(x: number): number { return x + 1; }
class Base {
  bad(x: number): number { return x + 2; }
}
export function instCaller(x: number): string { return JSON.stringify(pureCore(x) + new Base().bad(x)); }
export class Sub extends Base {
  good(x: number): number { return x + 1; }
  subCaller(x: number): string { return JSON.stringify(this.good(x) + this.bad(x)); }
}
`;
      const inheritAfter = `function pureCore(x: number): number { return 1 + x; }
class Base {
  bad(x: number): number { return x + 3; }
}
export function instCaller(x: number): string { return JSON.stringify(pureCore(x) + new Base().bad(x)); }
export class Sub extends Base {
  good(x: number): number { return 1 + x; }
  subCaller(x: number): string { return JSON.stringify(this.good(x) + this.bad(x)); }
}
`;
      const inheritFiles = [{ status: "M", beforePath: "src/inh.ts", afterPath: "src/inh.ts", beforeText: inheritBefore, afterText: inheritAfter }];
      const inheritEntries = [
        { file: "src/inh.ts", name: "pureCore", displayName: "pureCore", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/inh.ts", name: "Base__bad", displayName: "Base.bad", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        { file: "src/inh.ts", name: "instCaller", displayName: "instCaller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        { file: "src/inh.ts", name: "Sub__good", displayName: "Sub.good", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/inh.ts", name: "Sub__subCaller", displayName: "Sub.subCaller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      const inheritCong = computeCongruentUnchangedCallers(inheritFiles, inheritEntries, tmpDir);
      assert.equal(inheritCong.has("src/inh.ts::instCaller"), false, "caller instantiating class with unproven member must NOT be congruent");
      assert.equal(inheritCong.has("src/inh.ts::Sub__subCaller"), false, "subclass method inheriting from class with unproven member must NOT be congruent");

      // 14. Negative: impure class static field initializer and computed member name block congruence (added OR referencing unproven helper).
      const staticAddedAfter = `${cleanAfter}class Evil { static boom = Date.now(); }\n`;
      const staticAddedFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: staticAddedAfter }];
      assert.equal(computeCongruentUnchangedCallers(staticAddedFiles, entries, tmpDir).size, 0, "added class with impure static field must block congruence");

      const staticRefBefore = `function goodFn(x: number): number { return x + 1; }
function badFn(): number { return 1; }
class Boot { static x = badFn(); }
export function caller(x: number): string { return JSON.stringify(goodFn(x)); }
`;
      const staticRefAfter = `function goodFn(x: number): number { return 1 + x; }
function badFn(): number { return 2; }
class Boot { static x = badFn(); }
export function caller(x: number): string { return JSON.stringify(goodFn(x)); }
`;
      const staticRefFiles = [{ status: "M", beforePath: "src/st.ts", afterPath: "src/st.ts", beforeText: staticRefBefore, afterText: staticRefAfter }];
      const staticRefEntries = [
        { file: "src/st.ts", name: "goodFn", displayName: "goodFn", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/st.ts", name: "badFn", displayName: "badFn", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        { file: "src/st.ts", name: "caller", displayName: "caller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      assert.equal(computeCongruentUnchangedCallers(staticRefFiles, staticRefEntries, tmpDir).size, 0, "unchanged class static field calling unproven helper must block congruence");

      const compNameAfter = `${cleanAfter}class Comp { [Date.now()]() { return 1; } }\n`;
      const compNameFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: compNameAfter }];
      assert.equal(computeCongruentUnchangedCallers(compNameFiles, entries, tmpDir).size, 0, "added class with impure computed member name must block congruence");

      // 15. Negative: cross-file target switch (deleted ext.ts falling back to ext/index.ts), barrel re-export of modified file, and unresolved alias in multi-file diff all block congruence.
      mkdirSync(join(tmpDir, "src", "ext"), { recursive: true });
      writeFileSync(join(tmpDir, "src", "ext", "index.ts"), `export function extA(n: number): number { return n + 99; }\n`);
      const switchFiles = [
        files[0],
        { status: "D", beforePath: "src/ext.ts", afterPath: "src/ext.ts", beforeText: `export function extA(n: number): number { return n; }\n`, afterText: null },
      ];
      assert.equal(computeCongruentUnchangedCallers(switchFiles, entries, tmpDir).has("src/mod.ts::callerOuter"), false, "import resolution switch (deleted ext.ts -> ext/index.ts) must block congruence");

      writeFileSync(join(tmpDir, "src", "barrel.ts"), `export { leaf } from "./leaf";\n`);
      const barrelModBefore = `import { leaf } from "./barrel";
function pureCore(n: number): number { return n + 1; }
export function callerOuter(n: number): string { return JSON.stringify(pureCore(n) + leaf(n)); }
`;
      const barrelModAfter = `import { leaf } from "./barrel";
function pureCore(n: number): number { return 1 + n; }
export function callerOuter(n: number): string { return JSON.stringify(pureCore(n) + leaf(n)); }
`;
      const barrelFiles = [
        { status: "M", beforePath: "src/bmod.ts", afterPath: "src/bmod.ts", beforeText: barrelModBefore, afterText: barrelModAfter },
        { status: "M", beforePath: "src/leaf.ts", afterPath: "src/leaf.ts", beforeText: `export function leaf(n: number): number { return n; }\n`, afterText: `export function leaf(n: number): number { return n + 99; }\n` },
      ];
      const barrelEntries = [
        { file: "src/bmod.ts", name: "pureCore", displayName: "pureCore", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/bmod.ts", name: "callerOuter", displayName: "callerOuter", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        { file: "src/leaf.ts", name: "leaf", displayName: "leaf", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      assert.equal(computeCongruentUnchangedCallers(barrelFiles, barrelEntries, tmpDir).has("src/bmod.ts::callerOuter"), false, "import through unchanged barrel to modified file must block congruence");

      const aliasModBefore = `import { extA } from "@/ext";
function pureCore(n: number): number { return n + 1; }
export function callerOuter(n: number): string { return JSON.stringify(pureCore(n) + extA(n)); }
`;
      const aliasModAfter = `import { extA } from "@/ext";
function pureCore(n: number): number { return 1 + n; }
export function callerOuter(n: number): string { return JSON.stringify(pureCore(n) + extA(n)); }
`;
      const aliasFiles = [
        { status: "M", beforePath: "src/amod.ts", afterPath: "src/amod.ts", beforeText: aliasModBefore, afterText: aliasModAfter },
        { status: "M", beforePath: "src/other.ts", afterPath: "src/other.ts", beforeText: `export const x = 1;\n`, afterText: `export const x = 2;\n` },
      ];
      const aliasEntries = [
        { file: "src/amod.ts", name: "pureCore", displayName: "pureCore", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/amod.ts", name: "callerOuter", displayName: "callerOuter", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      assert.equal(computeCongruentUnchangedCallers(aliasFiles, aliasEntries, tmpDir).has("src/amod.ts::callerOuter"), false, "unresolved non-external alias in multi-file diff must fail closed");

      // 16. Negative: local `export { ... }` and `export const` surface changes block congruence.
      const localExpFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: `${cleanAfter}export { SCALE };\n` }];
      assert.equal(computeCongruentUnchangedCallers(localExpFiles, entries, tmpDir).size, 0, "added local `export { SCALE }` must block congruence");

      const expConstFiles = [{ status: "M", beforePath: "src/mod.ts", afterPath: "src/mod.ts", beforeText: baseSrc, afterText: cleanAfter.replace("const SCALE = 2;", "export const SCALE = 2;") }];
      assert.equal(computeCongruentUnchangedCallers(expConstFiles, entries, tmpDir).size, 0, "changing `const` to `export const` must block congruence");
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  // ---- E2E: unchanged caller using JSON.stringify + while(stack) proves via congruence under --strict (exit 0) ----
  writeRel(
    "src/congruence-demo.ts",
    `function scoreLeaf(x: number): number {
  const doubled = x * 2;
  return doubled + 3;
}

export function serializeBatch(xs: number[]): string {
  const stack = [...xs];
  const out: number[] = [];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    out.push(scoreLeaf(cur));
  }
  return JSON.stringify(out);
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "congruence demo base");
  const congBase = git("rev-parse", "HEAD");

  writeRel(
    "src/congruence-demo.ts",
    `function scoreLeaf(x: number): number {
  return 3 + x * 2;
}

export function serializeBatch(xs: number[]): string {
  const stack = [...xs];
  const out: number[] = [];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    out.push(scoreLeaf(cur));
  }
  return JSON.stringify(out);
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "congruence demo refactor");
  const congClean = git("rev-parse", "HEAD");

  await test("e2e: unchanged caller using JSON.stringify + while(stack) proves via congruence when modified callee is Lean-proven (--strict exit 0)", () => {
    const res = runDiff([`${congBase}..${congClean}`, "--strict", "--json"]);
    assert.equal(res.status, 0, `expected exit 0 under --strict, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 0);
    assert.equal(report.counts.proven, 2);
    const caller = report.entries.find((e) => e.displayName === "serializeBatch");
    assert.ok(caller && caller.verdict === "proven" && caller.customAxioms === 0);
    assert.ok(caller.summary.includes("congruence:"), `expected congruence summary, got ${caller.summary}`);
  });

  // ---- Wave 3: Object-literal methods, cross-file enum/namespace/local-export resolution, and ambient globals ----
  await test("unit: const object-literal method extraction & desugaring are sound (isolates methods, flags data-prop changes, rejects this/spread/computed/getter/let)", () => {
    const beforeObj = `export const storeAdapter = {
  tag: "v1",
  async detect(dir: string): Promise<string> {
    return dir + "/cfg";
  },
  lookup(key: string): number {
    return key.length;
  },
};
export function useStore(d: string): Promise<string> {
  return storeAdapter.detect(d);
}
`;
    const afterMethodOnly = `export const storeAdapter = {
  tag: "v1",
  async detect(dir: string): Promise<string> {
    const suffix = "/cfg";
    return dir + suffix;
  },
  lookup(key: string): number {
    return key.length;
  },
};
export function useStore(d: string): Promise<string> {
  return storeAdapter.detect(d);
}
`;
    // 1. Positive: changing only `detect` extracts `storeAdapter__detect` and transitively impacts `useStore`,
    //    without dragging in untouched sibling `storeAdapter.lookup` or emitting top-level property noise.
    const pairs1 = extractChangedCallables({
      status: "M",
      beforePath: "src/adapter.ts",
      afterPath: "src/adapter.ts",
      beforeText: beforeObj,
      afterText: afterMethodOnly,
    });
    const names1 = pairs1.map((p) => p.displayName).sort();
    assert.deepEqual(names1, ["storeAdapter.detect", "useStore"], `unexpected pairs: ${JSON.stringify(names1)}`);

    // 2. Desugar emits standalone exported async function `storeAdapter__detect`.
    const desugared = desugarClasses(afterMethodOnly, "src/adapter.ts", "storeAdapter__detect", (_n, msg) => {
      throw new Error(msg);
    });
    assert.ok(desugared.source.includes("export async function storeAdapter__detect(dir: string): Promise<string>"));

    // 3. Negative: modifying non-callable data prop `tag` alongside method MUST emit `storeAdapter (object properties)` top-level pair.
    const afterDataChange = afterMethodOnly.replace(`tag: "v1"`, `tag: "v2"`);
    const pairsData = extractChangedCallables({
      status: "M",
      beforePath: "src/adapter.ts",
      afterPath: "src/adapter.ts",
      beforeText: beforeObj,
      afterText: afterDataChange,
    });
    assert.ok(
      pairsData.some((p) => p.changeKind === "top-level" && p.displayName === "storeAdapter (object properties)"),
      `expected top-level object property entry, got ${JSON.stringify(pairsData.map((p) => [p.changeKind, p.displayName]))}`,
    );

    // 3b. Negative: two-step re-export via object property alias (`export const api = { scale: sharedScale }`) MUST stay publicly exposed.
    const twoStepObjFiles = [
      { status: "M", beforePath: "src/provider.ts", afterPath: "src/provider.ts", beforeText: `export const api = { f(n: number): number { return n; } };\n`, afterText: `import { sharedScale } from "./shared/scale";\nexport const api = { f(n: number): number { return n; }, scale: sharedScale };\n` },
      { status: "A", beforePath: "src/shared/scale.ts", afterPath: "src/shared/scale.ts", beforeText: null, afterText: `export function sharedScale(n: number): number { return n * 2; }\n` },
    ];
    const twoStepAdded = extractChangedCallables(twoStepObjFiles[1]);
    const twoStepAudited = [{ file: "src/provider.ts", name: "api__f", displayName: "api.f", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0 }];
    assert.equal(
      computeCrossFileCoveredAddedCallables(twoStepObjFiles, twoStepAdded, twoStepAudited, work).size,
      0,
      "object property re-exporting helper (`{ scale: sharedScale }`) must stay publicly exposed",
    );

    // 4. Negative: changing method `lookup()` -> getter `get lookup()` MUST NOT pair as modified method (emits removed + top-level).
    const afterGetter = beforeObj.replace("lookup(key: string): number {\n    return key.length;\n  }", "get lookup(): number {\n    return 1;\n  }");
    const pairsGetter = extractChangedCallables({
      status: "M",
      beforePath: "src/adapter.ts",
      afterPath: "src/adapter.ts",
      beforeText: beforeObj,
      afterText: afterGetter,
    });
    assert.ok(pairsGetter.some((p) => p.changeKind === "removed" && p.displayName === "storeAdapter.lookup"));
    assert.ok(pairsGetter.some((p) => p.changeKind === "top-level" && p.displayName === "storeAdapter (object properties)"));

    // 4b. Negative: dropping `export { obj }` or `export default obj` while refactoring a method MUST emit a top-level entry.
    const reExpBefore = `const box = { calc(n: number): number { return n + 1; } };\nexport { box };\n`;
    const reExpAfter = `const box = { calc(n: number): number { return 1 + n; } };\n`;
    const pairsReExp = extractChangedCallables({
      status: "M",
      beforePath: "src/reexp.ts",
      afterPath: "src/reexp.ts",
      beforeText: reExpBefore,
      afterText: reExpAfter,
    });
    assert.ok(
      pairsReExp.some((p) => p.changeKind === "top-level" && p.displayName === "box (object properties)"),
      `dropping \`export { box }\` must emit top-level object property entry, got ${JSON.stringify(pairsReExp.map((p) => [p.changeKind, p.displayName]))}`,
    );

    // 5. Negative: desugarClasses MUST reject `this`, `arguments`, direct & transitive self-reference, spread, computed prop, getter, and `let`.
    const expectReject = (src, entry, label) => {
      assert.throws(
        () =>
          desugarClasses(src, "src/bad.ts", entry, (_n, msg) => {
            throw new Error(msg);
          }),
        label,
      );
    };
    expectReject(`export const o = { a: 1, m(): number { return this.a; } };`, "o__m", "this");
    expectReject(`export const o = { m(): number { return arguments.length; } };`, "o__m", "arguments");
    expectReject(`export const o = { a: 1, m(): number { return o.a; } };`, "o__m", "self-ref");
    expectReject(`function helper(): number { return o.a; } export const o = { a: 1, m(): number { return helper(); } };`, "o__m", "transitive self-ref");
    expectReject(`const base = { a: 1 }; export const o = { ...base, m(): number { return 1; } };`, "o__m", "spread");
    expectReject(`const k = "m"; export const o = { [k](): number { return 2; }, m(): number { return 1; } };`, "o__m", "computed");
    expectReject(`export const o = { get m(): number { return 1; } };`, "o__m", "getter");
    expectReject(`export let o = { m(): number { return 1; } };`, "o__m", "mutable let");
  });

  await test("unit: resolveEnumCrossFile, resolveNamespaceMemberTypeCrossFile, resolveLocalImportExport (transitive hash), and resolveAmbientGlobalDecls", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-wave3-resolve-"));
    try {
      mkdirSync(join(tmpDir, "src", "nested"), { recursive: true });
      writeFileSync(join(tmpDir, "package.json"), JSON.stringify({ name: "demo-app", version: "1.0.0" }));
      writeFileSync(join(tmpDir, "src", "global.d.ts"), `declare var __DEV_MODE__: boolean;\ndeclare const __APP_TAG__: string;\n`);
      writeFileSync(join(tmpDir, "src", "env.d.ts"), `export {};\ndeclare global {\n  const __BUILD_ID__: number;\n}\nexport const ignoredExport = 1;\n`);
      writeFileSync(
        join(tmpDir, "src", "enums.ts"),
        `export enum Kind { Alpha = "a", Beta = "b" }\nexport type PublicTone = "warm" | "cool";\ntype PrivateTone = "secret";\nexport namespace Codec {\n  export type Mapper<T> = (x: T) => string;\n}\n`,
      );
      writeFileSync(join(tmpDir, "src", "leaf.ts"), `export function leafStep(n: number): number { return n + 1; }\n`);
      writeFileSync(
        join(tmpDir, "src", "helper.ts"),
        `import { leafStep } from "./leaf";\nexport function runHelper(n: number): number { return leafStep(n) * 2; }\n`,
      );
      writeFileSync(join(tmpDir, "src", "barrel.ts"), `export { Kind } from "./enums";\nexport { runHelper } from "./helper";\n`);
      const entryPath = join(tmpDir, "src", "nested", "main.ts");
      writeFileSync(
        entryPath,
        `import * as enumMod from "../enums";\nimport { Kind, runHelper } from "../barrel";\nimport { Codec } from "../enums";\nexport const v = [Kind.Alpha, runHelper(1), enumMod, Codec];\n`,
      );

      const loader = new CrossFileTypeLoader([join(tmpDir, "src", "nested"), join(tmpDir, "src")]);
      const mainEnv = loader.loadModule(join(tmpDir, "src", "nested"), "./main.ts");
      assert.ok(mainEnv, "expected mainEnv");

      // 1. Cross-file enum through barrel
      const enumHit = resolveEnumCrossFile(mainEnv, "Kind", loader);
      assert.ok(enumHit && enumHit.node.name.text === "Kind", "expected Kind enum across barrel");

      // 2. Namespace import member type (`enumMod.PublicTone` found, non-exported `enumMod.PrivateTone` rejected)
      const nsPub = resolveNamespaceMemberTypeCrossFile(mainEnv, "enumMod", "PublicTone", loader);
      assert.ok(nsPub && nsPub.kind === "typeAlias", "expected exported enumMod.PublicTone");
      const nsPriv = resolveNamespaceMemberTypeCrossFile(mainEnv, "enumMod", "PrivateTone", loader);
      assert.equal(nsPriv, undefined, "non-exported PrivateTone must NOT resolve via namespace import");

      // 3. TS `namespace Codec { export type Mapper<T> = ... }`
      const nsDecl = resolveNamespaceMemberTypeCrossFile(mainEnv, "Codec", "Mapper", loader);
      assert.ok(nsDecl && nsDecl.kind === "typeAlias" && nsDecl.typeParams?.length === 1, "expected Codec.Mapper<T>");

      // 4. Local import export + transitive dependency contentHash sensitivity
      const local1 = resolveLocalImportExport(loader, join(tmpDir, "src", "nested"), "../barrel", "runHelper");
      assert.ok(local1 && local1.kind === "function" && local1.contentHash.length === 16);

      // Mutate transitive `leaf.ts` -> contentHash MUST change on fresh loader!
      writeFileSync(join(tmpDir, "src", "leaf.ts"), `export function leafStep(n: number): number { return n + 2; }\n`);
      const loader2 = new CrossFileTypeLoader([join(tmpDir, "src", "nested"), join(tmpDir, "src")]);
      const local2 = resolveLocalImportExport(loader2, join(tmpDir, "src", "nested"), "../barrel", "runHelper");
      assert.ok(local2 && local2.contentHash !== local1.contentHash, "transitive leaf change MUST change contentHash");

      // 4b. Negative/visibility: private non-exported helper must NOT shadow `export * from "./real"`,
      //     and `import x = require("./leaf")` transitive dep edits MUST change contentHash.
      writeFileSync(join(tmpDir, "src", "real-fn.ts"), `export function shadowed(n: number): number { return n + 10; }\n`);
      writeFileSync(
        join(tmpDir, "src", "star-barrel.ts"),
        `function shadowed(n: number): number { return n - 999; }\nexport * from "./real-fn";\n`,
      );
      const starHit = resolveLocalImportExport(loader2, join(tmpDir, "src", "nested"), "../star-barrel", "shadowed");
      assert.ok(starHit && starHit.kind === "function" && starHit.filePath.endsWith("real-fn.ts"), "private local must NOT shadow export *");

      writeFileSync(join(tmpDir, "src", "cjs-leaf.ts"), `export = function(n: number): number { return n + 1; };\n`);
      writeFileSync(join(tmpDir, "src", "cjs-user.ts"), `import leaf = require("./cjs-leaf");\nexport function runCjs(n: number): number { return leaf(n); }\n`);
      const cjs1 = resolveLocalImportExport(loader2, join(tmpDir, "src", "nested"), "../cjs-user", "runCjs");
      writeFileSync(join(tmpDir, "src", "cjs-leaf.ts"), `export = function(n: number): number { return n + 2; };\n`);
      const loader3 = new CrossFileTypeLoader([join(tmpDir, "src", "nested"), join(tmpDir, "src")]);
      const cjs2 = resolveLocalImportExport(loader3, join(tmpDir, "src", "nested"), "../cjs-user", "runCjs");
      assert.ok(cjs1 && cjs2 && cjs1.contentHash !== cjs2.contentHash, "import = require() dep change MUST change contentHash");

      // 5. Ambient global discovery (script-mode global.d.ts + declare global in env.d.ts + monorepo root above pkg package.json)
      mkdirSync(join(tmpDir, "packages", "sub", "src"), { recursive: true });
      writeFileSync(join(tmpDir, "packages", "sub", "package.json"), JSON.stringify({ name: "sub-pkg" }));
      writeFileSync(join(tmpDir, "global.d.ts"), `declare const __MONO_ROOT__: boolean;\n`);
      const ambients = resolveAmbientGlobalDecls(join(tmpDir, "src", "nested"));
      assert.equal(ambients.get("__DEV_MODE__")?.type, "boolean");
      assert.equal(ambients.get("__DEV_MODE__")?.kind, "var");
      assert.equal(ambients.get("__APP_TAG__")?.type, "string");
      assert.equal(ambients.get("__APP_TAG__")?.kind, "const");
      assert.equal(ambients.get("__BUILD_ID__")?.type, "number");
      assert.equal(ambients.has("ignoredExport"), false);
      const monoAmbients = resolveAmbientGlobalDecls(join(tmpDir, "packages", "sub", "src"));
      assert.equal(monoAmbients.get("__MONO_ROOT__")?.type, "boolean");
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  // ---- E2E: exported const object-literal method refactored to internal helper passes --strict (exit 0, 0 axioms) ----
  writeRel(
    "src/provider.ts",
    `export const calcProvider = {
  score(n: number): number {
    const twice = n * 2;
    return twice + 5;
  },
  label(name: string): string {
    return "item:" + name;
  },
};
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "object-literal provider base");
  const objProvBase = git("rev-parse", "HEAD");

  writeRel(
    "src/provider-internal.ts",
    `export function computeScore(n: number): number {
  return 5 + n * 2;
}
`,
  );
  writeRel(
    "src/provider.ts",
    `import { computeScore } from "./provider-internal";

export const calcProvider = {
  score(n: number): number {
    return computeScore(n);
  },
  label(name: string): string {
    return "item:" + name;
  },
};
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "object-literal provider refactor");
  const objProvClean = git("rev-parse", "HEAD");

  await test("e2e: exported const object-literal method refactored to internal helper module proves under --strict (exit 0, 0 axioms)", () => {
    const res = runDiff([`${objProvBase}..${objProvClean}`, "--strict", "--json"]);
    assert.equal(res.status, 0, `expected exit 0 under --strict, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 0);
    assert.equal(report.counts.proven, 1);
    const entry = report.entries[0];
    assert.equal(entry.displayName, "calcProvider.score");
    assert.equal(entry.verdict, "proven");
    assert.equal(entry.proofMethod, "lean");
    assert.equal(entry.customAxioms, 0);
    assert.equal(entry.fuzz.status, "passed");
  });

  // ---- PR #24 unit checks: sound super.method/getter, generic subclass extends, nested function this-scoping ----
  await test("unit: PR #24 sound super.method/getter (3-level chain + state threading) and all negative super guards", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-pr24-super-"));
    try {
      const chainSrc = `class Base {
  protected count = 0;
  protected fieldVal = 7;
  protected arrowField = () => 9;
  protected get label(): string { return "base"; }
  protected calc(x: number): number { return x + 1; }
  protected baseOnly(x: number): number { return x * 3; }
  protected bump(n: number): number { this.count += n; return this.count; }
  protected weight(n: number): number { return n + 1; }
  protected runWithOverride(n: number): number { return this.weight(n) * 2; }
}
class Mid extends Base {
  protected override calc(x: number): number { return super.calc(x) + 10; }
}
export class Leaf extends Mid {
  protected override weight(n: number): number { return n + 5; }
  public override calc(x: number): number { return super.calc(x) + 100; }
  public skipMid(x: number): number { return super.baseOnly(x); }
  public readGetter(): string { return super.label; }
  public step(n: number): number { const r = super.bump(n); return r + this.count; }
  public badSuperCall(): void { super(); }
  public badSuperIndex(k: string): unknown { return super[k]; }
  public badSuperAssign(): void { super.fieldVal = 1; }
  public badSuperField(): unknown { return super.fieldVal; }
  public badSuperArrowField(): unknown { return super.arrowField(); }
  public badSuperUnbound(): unknown { return super.calc; }
  public badSuperNestedFn(): number { const f = function () { return super.calc(1); }; return f(); }
  public badSuperObjMethod(): number { const o = { f() { return super.calc(1); } }; return o.f(); }
  public badSuperOverride(n: number): number { return super.runWithOverride(n); }
}
`;
      const p = join(tmpDir, "chain.ts");
      const calcDesugared = desugarClasses(chainSrc, p, "Leaf__calc", (_n, msg) => { throw new Error(msg); });
      assert.ok(calcDesugared.source.includes("function Leaf__super1__calc"), `expected depth-1 helper:\n${calcDesugared.source}`);
      assert.ok(calcDesugared.source.includes("function Leaf__super2__calc"), `expected depth-2 helper:\n${calcDesugared.source}`);
      assert.ok(calcDesugared.source.includes("Leaf__super1__calc(x) + 100"), `expected Leaf__calc calling super1:\n${calcDesugared.source}`);
      assert.ok(calcDesugared.source.includes("Leaf__super2__calc(x) + 10"), `expected super1 calling super2:\n${calcDesugared.source}`);

      const skipDesugared = desugarClasses(chainSrc, p, "Leaf__skipMid", (_n, msg) => { throw new Error(msg); });
      assert.ok(skipDesugared.source.includes("function Leaf__super2__baseOnly"), `expected depth-2 baseOnly:\n${skipDesugared.source}`);

      const getterDesugared = desugarClasses(chainSrc, p, "Leaf__readGetter", (_n, msg) => { throw new Error(msg); });
      assert.ok(getterDesugared.source.includes("function Leaf__super2__label"), `expected depth-2 getter:\n${getterDesugared.source}`);

      const stepDesugared = desugarClasses(chainSrc, p, "Leaf__step", (_n, msg) => { throw new Error(msg); });
      assert.ok(stepDesugared.source.includes("Leaf__super2__bump"), `expected mutating super helper:\n${stepDesugared.source}`);
      assert.ok(stepDesugared.source.includes("__field_count = __st1[0].count;"), `expected state threading from super.bump:\n${stepDesugared.source}`);

      // Required negative super soundness guards:
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperCall", (_n, msg) => { throw new Error(msg); }), /unsupported 'super'/);
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperIndex", (_n, msg) => { throw new Error(msg); }), /unsupported 'super'/);
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperAssign", (_n, msg) => { throw new Error(msg); }), /assigns to 'super\.fieldVal'/);
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperField", (_n, msg) => { throw new Error(msg); }), /instance field 'super\.fieldVal'/);
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperArrowField", (_n, msg) => { throw new Error(msg); }), /instance field 'super\.arrowField'/);
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperUnbound", (_n, msg) => { throw new Error(msg); }), /unbound method 'super\.calc'/);
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperNestedFn", (_n, msg) => { throw new Error(msg); }), /'super' inside a nested function/);
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperObjMethod", (_n, msg) => { throw new Error(msg); }), /'super' inside a nested function/);
      assert.throws(() => desugarClasses(chainSrc, p, "Leaf__badSuperOverride", (_n, msg) => { throw new Error(msg); }), /dispatches dynamically to overridden member 'this\.weight'/);
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  await test("unit: PR #24 generic subclass extends (recursive compound curTypeSubst + lifted State/fn) and negative guards", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-pr24-generic-"));
    try {
      writeFileSync(
        join(tmpDir, "base.ts"),
        `interface PrivateConstraint { secret: number; }
export interface Box<A> { item: A; }
export abstract class BaseStore<V, Extra> {
  protected value!: V;
  protected extra!: Extra;
  protected getValue(): V { return this.value; }
  protected getExtra(): Extra { return this.extra; }
  protected badPrivateConstraint<K extends PrivateConstraint>(k: K, v: V): V { return k.secret > 0 ? v : this.value; }
  protected badShadowInherited<T>(x: T, v: V): [T, V] { return [x, v]; }
}
`,
      );
      writeFileSync(
        join(tmpDir, "mid.ts"),
        `import { BaseStore, type Box } from "./base.js";
export interface Wrap<U> { wrapped: U; }
interface PrivateWrap<U> { hidden: U; }
export abstract class MidStore<U> extends BaseStore<Wrap<Box<U>>, string> {}
export abstract class MidPrivateWrap<U> extends BaseStore<PrivateWrap<U>, string> {}
export abstract class MidUninstantiated<U> extends BaseStore<U> {}
`,
      );
      const subPath = join(tmpDir, "sub.ts");
      const subSrc = `import { MidStore, MidPrivateWrap, MidUninstantiated } from "./mid.js";
export interface Payload { id: string; }
export class SubStore<T extends Payload = Payload> extends MidStore<T> {
  public read(): unknown { return this.getValue(); }
  public withDisjointMethodTp<K>(k: K): [K, unknown] { return [k, this.getValue()]; }
  public badShadowOwn<T>(x: T): T { return x; }
  public badShadowBase(x: number): unknown { return this.badShadowInherited(x, this.value); }
  public badCrossFileConstraint(): unknown { return this.badPrivateConstraint({ secret: 1 }, this.value); }
}
export class SubPrivateWrap<T> extends MidPrivateWrap<T> {
  public read(): unknown { return this.getValue(); }
}
export class SubUninstantiated<T> extends MidUninstantiated<T> {
  public read(): unknown { return this.getExtra(); }
}
`;
      const okRead = desugarClasses(subSrc, subPath, "SubStore__read", (_n, msg) => { throw new Error(msg); });
      assert.ok(
        /interface SubStore__read__State<T extends Payload = Payload>/.test(okRead.source),
        `expected lifted generic State<T>:\n${okRead.source}`,
      );
      assert.ok(
        /value: __reproof_base_\d+_Wrap<__reproof_base_\d+_Box<T>>/.test(okRead.source),
        `expected recursive compound curTypeSubst Wrap<Box<T>>:\n${okRead.source}`,
      );
      assert.ok(
        /function SubStore__read<T extends Payload = Payload>\(__self: SubStore__read__State<T>\)/.test(okRead.source),
        `expected lifted generic function SubStore__read:\n${okRead.source}`,
      );

      // Required method type param after optional class type param drops default on class tp (avoids TS2706).
      const okDisjoint = desugarClasses(subSrc, subPath, "SubStore__withDisjointMethodTp", (_n, msg) => { throw new Error(msg); });
      assert.ok(
        /function SubStore__withDisjointMethodTp<T extends Payload, K>/.test(okDisjoint.source),
        `expected TS2706-safe combined type params:\n${okDisjoint.source}`,
      );

      // Required negative tests:
      // 1. Method <T> shadowing class <T> (both own and inherited!)
      assert.throws(
        () => desugarClasses(subSrc, subPath, "SubStore__badShadowOwn", (_n, msg) => { throw new Error(msg); }),
        /shadowing class type parameter/,
      );
      assert.throws(
        () => desugarClasses(subSrc, subPath, "SubStore__badShadowBase", (_n, msg) => { throw new Error(msg); }),
        /shadowing class type parameter/,
      );
      // 2. Uninstantiated base param without default (`Extra` omitted in `MidUninstantiated<U> extends BaseStore<U>`)
      assert.throws(
        () => desugarClasses(subSrc, subPath, "SubUninstantiated__read", (_n, msg) => { throw new Error(msg); }),
        /generic base-class type parameter/,
      );
      // 3. Cross-file non-exported constraint / compound wrapper types
      assert.throws(
        () => desugarClasses(subSrc, subPath, "SubStore__badCrossFileConstraint", (_n, msg) => { throw new Error(msg); }),
        /non-exported base-module symbol 'PrivateConstraint'/,
      );
      assert.throws(
        () => desugarClasses(subSrc, subPath, "SubPrivateWrap__read", (_n, msg) => { throw new Error(msg); }),
        /non-exported base-module symbol 'PrivateWrap'/,
      );
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  await test("unit: PR #24 nested non-arrow function this-scoping preserves inner arrow this.x while traversing outer arrow", async () => {
    const src = `export class ScopedHost {
  private x: number = 10;
  public makeInnerArrow(): () => () => number {
    return function (this: { x: number }) {
      return () => this.x;
    };
  }
  public outerArrow(): () => number {
    return () => this.x;
  }
  public nestedClass(): number {
    class Inner {
      x = 42;
      read() { return this.x; }
    }
    return new Inner().read() + this.x;
  }
  public nestedFnMutDoesNotTaint(): () => void {
    return function (this: { x: number }) {
      this.x = 99;
    };
  }
}
`;
    const innerArrowOut = desugarClasses(src, "scoped.ts", "ScopedHost__makeInnerArrow", (_n, msg) => { throw new Error(msg); });
    assert.ok(innerArrowOut.source.includes("return () => this.x;"), `inner arrow inside nested function must NOT rewrite this.x:\n${innerArrowOut.source}`);
    assert.ok(!innerArrowOut.source.includes("__field_x"), `outer class field x must NOT be captured by nested function:\n${innerArrowOut.source}`);

    const outerArrowOut = desugarClasses(src, "scoped.ts", "ScopedHost__outerArrow", (_n, msg) => { throw new Error(msg); });
    assert.ok(outerArrowOut.source.includes("return () => __field_x;"), `direct arrow function MUST still capture class this.x:\n${outerArrowOut.source}`);

    const nestedClsOut = desugarClasses(src, "scoped.ts", "ScopedHost__nestedClass", (_n, msg) => { throw new Error(msg); });
    assert.ok(nestedClsOut.source.includes("read() { return this.x; }"), `nested class this.x must be preserved:\n${nestedClsOut.source}`);
    assert.ok(nestedClsOut.source.includes("new Inner().read() + __field_x"), `outer class this.x must still rewrite:\n${nestedClsOut.source}`);

    const mutOut = desugarClasses(src, "scoped.ts", "ScopedHost__nestedFnMutDoesNotTaint", (_n, msg) => { throw new Error(msg); });
    assert.ok(mutOut.source.includes("this.x = 99;"), `nested function mutation must be preserved:\n${mutOut.source}`);
    assert.ok(!mutOut.source.includes("__field_x"), `nested function mutation must NOT mark outer class field as used/mutated:\n${mutOut.source}`);

    // Verify faithful runtime behavior under fuzzSourcePair for `function() { return () => this.x; }`
    const fuzzBefore = `export class Box {
  private x: number = 1;
  public run(obj: { x: number }): number {
    const fn = function (this: { x: number }) { return () => this.x; };
    return fn.call(obj)() + this.x;
  }
}
`;
    const fuzzAfterGood = `export class Box {
  private x: number = 1;
  public run(obj: { x: number }): number {
    const fn = function (this: { x: number }) { const g = () => this.x; return g; };
    return this.x + fn.call(obj)();
  }
}
`;
    const fuzzAfterBad = `export class Box {
  private x: number = 1;
  public run(obj: { x: number }): number {
    const fn = () => () => this.x;
    return fn.call(obj)() + this.x;
  }
}
`;
    const okFuzz = await fuzzSourcePair(fuzzBefore, fuzzAfterGood, "box.ts", "box.ts", "Box__run", 150);
    assert.equal(okFuzz.ok, true, `expected faithful nested function inner-arrow fuzz pass, got ${JSON.stringify(okFuzz)}`);
    const badFuzz = await fuzzSourcePair(fuzzBefore, fuzzAfterBad, "box.ts", "box.ts", "Box__run", 150);
    assert.equal(badFuzz.ok, false, `expected bug converting nested function to arrow to be caught by fuzz`);
  });

  // ---- E2E: moved same-name internal helper -> Lean-proven token-unchanged direct caller -> congruent transitive caller ----
  writeRel(
    "src/moved-helper-consumer.ts",
    `function splitParts(s: string): string[] {
  return s.split(",");
}

function normalizeParts(s: string): string {
  return splitParts(s).join(";");
}

export function formatEntry(table: Map<string, string>, key: string): string {
  const raw = table.get(key) ?? "";
  return normalizeParts(raw);
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "moved-helper base");
  const movedBase = git("rev-parse", "HEAD");

  writeRel(
    "src/moved-helper-util.ts",
    `export function splitParts(s: string): string[] {
  return s.split(",");
}
`,
  );
  writeRel(
    "src/moved-helper-consumer.ts",
    `import { splitParts } from "./moved-helper-util";

function normalizeParts(s: string): string {
  return splitParts(s).join(";");
}

export function formatEntry(table: Map<string, string>, key: string): string {
  const raw = table.get(key) ?? "";
  return normalizeParts(raw);
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "moved-helper extracted");
  const movedClean = git("rev-parse", "HEAD");

  await test("e2e: token-unchanged Lean-proven caller of moved same-name helper enables transitive unchanged-caller congruence (--strict exit 0)", () => {
    const res = runDiff([`${movedBase}..${movedClean}`, "--strict", "--json"]);
    assert.equal(res.status, 0, `expected exit 0 under --strict, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 0);
    assert.equal(report.counts.proven, 3);
    const moved = report.entries.find((e) => e.displayName === "splitParts");
    const direct = report.entries.find((e) => e.displayName === "normalizeParts");
    const trans = report.entries.find((e) => e.displayName === "formatEntry");
    assert.ok(moved && moved.verdict === "proven" && moved.proofMethod === "lean" && moved.customAxioms === 0);
    assert.ok(direct && direct.verdict === "proven" && direct.proofMethod === "lean" && direct.customAxioms === 0);
    assert.ok(trans && trans.verdict === "proven" && trans.customAxioms === 0 && /congruence/i.test(trans.summary));
  });

  // Negative soundness check: an unchanged caller directly referencing the moved/tainted helper (NOT via a Lean-proven intermediary) MUST stay blocked.
  await test("unit: computeCongruentUnchangedCallers blocks direct unchanged caller of moved helper while allowing caller of Lean-proven intermediary", () => {
    const beforeText = `function splitParts(s: string): string[] { return s.split(","); }
function normalizeParts(s: string): string { return splitParts(s).join(";"); }
export function viaProven(m: Map<string, string>, k: string): string { return normalizeParts(m.get(k) ?? ""); }
export function directTainted(m: Map<string, string>, k: string): string[] { return splitParts(m.get(k) ?? ""); }
`;
    const afterText = `import { splitParts } from "./moved-helper-util";
function normalizeParts(s: string): string { return splitParts(s).join(";"); }
export function viaProven(m: Map<string, string>, k: string): string { return normalizeParts(m.get(k) ?? ""); }
export function directTainted(m: Map<string, string>, k: string): string[] { return splitParts(m.get(k) ?? ""); }
`;
    const files = [
      { file: "src/m.ts", beforePath: "src/m.ts", afterPath: "src/m.ts", beforeText, afterText },
      {
        file: "src/moved-helper-util.ts",
        beforePath: "src/moved-helper-util.ts",
        afterPath: "src/moved-helper-util.ts",
        beforeText: "",
        afterText: `export function splitParts(s: string): string[] { return s.split(","); }\n`,
      },
    ];
    const outcomes = [
      { file: "src/m.ts", name: "normalizeParts", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, fuzzStatus: "passed" },
      { file: "src/m.ts", name: "viaProven", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      { file: "src/m.ts", name: "directTainted", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
    ];
    const cong = computeCongruentUnchangedCallers(files, outcomes, work);
    assert.ok(cong.has("src/m.ts::viaProven"), "expected viaProven to be congruent via Lean-proven normalizeParts");
    assert.ok(!cong.has("src/m.ts::directTainted"), "direct caller of moved/tainted splitParts MUST NOT be congruent");
  });

  // ---- E2E: List.foldl body congruence (early-return loop refactored to marker table) + point-free helper equality ----
  writeRel(
    "src/token-pred.ts",
    `export function isSpecialToken(tok: string): boolean {
  if (tok.length !== 1) return false;
  if (/[a-zA-Z0-9]/.test(tok) || /\\s/.test(tok)) return false;
  return true;
}
`,
  );
  writeRel(
    "src/loop-and-pred.ts",
    `import { isSpecialToken } from "./token-pred";

function hasOne(s: string): boolean { return s.includes("#"); }
function hasTwo(s: string): boolean { return s.includes("##"); }
function hasThree(s: string): boolean { return s.includes("###"); }

export function rankSegmented(a: string, b: string): number {
  const pa = a.split("/");
  const pb = b.split("/");
  const maxLen = Math.max(pa.length, pb.length);
  for (let i = 0; i < maxLen; i++) {
    const sa = pa[i] || "";
    const sb = pb[i] || "";
    if (sa === "" && sb !== "") return -1;
    if (sa !== "" && sb === "") return 1;
    if (sa === "" && sb === "") continue;
    if (!hasOne(sa) && hasOne(sb)) return -1;
    if (hasOne(sa) && !hasOne(sb)) return 1;
    if (!hasTwo(sa) && hasTwo(sb)) return -1;
    if (hasTwo(sa) && !hasTwo(sb)) return 1;
    if (!hasThree(sa) && hasThree(sb)) return -1;
    if (hasThree(sa) && !hasThree(sb)) return 1;
  }
  return 0;
}

export function matchesFlags(
  tokens: string[],
  reqCtrl: boolean | undefined,
  reqShift: boolean | undefined,
  reqAlt: boolean | undefined,
  hasCtrl: boolean,
  hasShift: boolean,
  hasAlt: boolean,
): boolean {
  const anySpecial = tokens.some(isSpecialToken);
  if (anySpecial) {
    if (reqCtrl !== hasCtrl) return false;
    if (reqShift && !hasShift) return false;
    if (reqAlt && !hasAlt) return false;
    return true;
  }
  if (reqAlt !== hasAlt) return false;
  if (reqCtrl !== hasCtrl) return false;
  if (reqShift !== hasShift) return false;
  return true;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "loop-and-pred base");
  const loopPredBase = git("rev-parse", "HEAD");

  writeRel(
    "src/loop-and-pred.ts",
    `import { isSpecialToken } from "./token-pred";

const MARKERS = ["#", "##", "###"];

function compareSegment(sa: string, sb: string): number {
  if (sa === "" && sb === "") return 0;
  if (sa === "") return -1;
  if (sb === "") return 1;
  for (const m of MARKERS) {
    const aHas = sa.includes(m);
    const bHas = sb.includes(m);
    if (!aHas && bHas) return -1;
    if (aHas && !bHas) return 1;
  }
  return 0;
}

export function rankSegmented(a: string, b: string): number {
  const pa = a.split("/");
  const pb = b.split("/");
  const maxLen = Math.max(pa.length, pb.length);
  for (let i = 0; i < maxLen; i++) {
    const diff = compareSegment(pa[i] || "", pb[i] || "");
    if (diff !== 0) return diff;
  }
  return 0;
}

export function matchesFlags(
  tokens: string[],
  reqCtrl: boolean | undefined,
  reqShift: boolean | undefined,
  reqAlt: boolean | undefined,
  hasCtrl: boolean,
  hasShift: boolean,
  hasAlt: boolean,
): boolean {
  const anySpecial = tokens.some(isSpecialToken);
  if (reqCtrl !== hasCtrl) return false;
  if (anySpecial) {
    return (!reqShift || hasShift) && (!reqAlt || hasAlt);
  }
  return reqAlt === hasAlt && reqShift === hasShift;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "loop-and-pred refactor");
  const loopPredClean = git("rev-parse", "HEAD");

  await test("e2e: List.foldl body congruence and partially-applied unchanged helper equality prove under --strict (exit 0, 0 axioms)", () => {
    const res = runDiff([`${loopPredBase}..${loopPredClean}`, "--strict", "--json"]);
    assert.equal(res.status, 0, `expected exit 0 under --strict, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 0);
    assert.equal(report.counts.proven, 2);
    for (const fnName of ["rankSegmented", "matchesFlags"]) {
      const entry = report.entries.find((e) => e.displayName === fnName);
      assert.ok(entry, `expected ${fnName} entry`);
      assert.equal(entry.verdict, "proven");
      assert.equal(entry.proofMethod, "lean");
      assert.equal(entry.customAxioms, 0);
      assert.equal(entry.fuzz.status, "passed");
    }
  });

  // ---- Unit: Wave 3.6 cross-file private-helper deduplication, export-visibility relaxation, verbatim cross-file moves, and named-barrel exposure ----
  await test("unit: cross-file private-helper import replacements, export-add congruence, DAG safety, and verbatim move soundness guards", () => {
    const uWork = mkdtempSync(join(tmpdir(), "reproof-w36-unit-"));
    try {
      mkdirSync(join(uWork, "src"), { recursive: true });
      const rd = (filesMap) => (abs) => {
        const norm = abs.replace(/\\/g, "/");
        for (const [k, v] of Object.entries(filesMap)) {
          if (norm.endsWith(`/${k}`)) return v;
        }
        return null;
      };

      // 1. Adding `export` (false -> true) allows same-file congruence; removing `export` (true -> false) is rejected.
      const addExpFiles = [
        {
          file: "src/mod.ts",
          beforePath: "src/mod.ts",
          afterPath: "src/mod.ts",
          beforeText: `function h(x: number): number { return x + 1; }\nexport function caller(m: Map<string, number>, k: string): number { return h(m.get(k) ?? 0); }\n`,
          afterText: `export function h(x: number): number { return x + 1; }\nexport function caller(m: Map<string, number>, k: string): number { return h(m.get(k) ?? 0); }\n`,
        },
      ];
      const addExpCong = computeCongruentUnchangedCallers(
        addExpFiles,
        [
          { file: "src/mod.ts", name: "h", displayName: "h", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, fuzzStatus: "passed" },
          { file: "src/mod.ts", name: "caller", displayName: "caller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        uWork,
      );
      assert.ok(addExpCong.has("src/mod.ts::caller"), "adding export to internal helper should allow same-file congruence");

      const remExpFiles = [
        {
          file: "src/mod.ts",
          beforePath: "src/mod.ts",
          afterPath: "src/mod.ts",
          beforeText: `export function h(x: number): number { return x + 1; }\nexport function caller(m: Map<string, number>, k: string): number { return h(m.get(k) ?? 0); }\n`,
          afterText: `function h(x: number): number { return x + 1; }\nexport function caller(m: Map<string, number>, k: string): number { return h(m.get(k) ?? 0); }\n`,
        },
      ];
      const remExpCong = computeCongruentUnchangedCallers(
        remExpFiles,
        [
          { file: "src/mod.ts", name: "h", displayName: "h", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, fuzzStatus: "passed" },
          { file: "src/mod.ts", name: "caller", displayName: "caller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        uWork,
      );
      assert.ok(!remExpCong.has("src/mod.ts::caller"), "removing export MUST NOT allow congruence");

      // 2. Negative guards in resolveCrossFileImportReplacements:
      //    exported removal, aliased import, kind mismatch, circular target, impure target, refactored-caller signature mismatch.
      const negCases = [
        {
          label: "exported removal",
          consumerBefore: `export function h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import { h } from "./u";\nexport function c(x: number): number { return h(x); }\n`,
          targetAfter: `export function h(x: number): number { return x + 1; }\n`,
        },
        {
          label: "aliased import",
          consumerBefore: `function h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import { other as h } from "./u";\nexport function c(x: number): number { return h(x); }\n`,
          targetAfter: `export function other(x: number): number { return x + 1; }\n`,
        },
        {
          label: "kind mismatch (function vs const arrow)",
          consumerBefore: `function h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import { h } from "./u";\nexport function c(x: number): number { return h(x); }\n`,
          targetAfter: `export const h = (x: number): number => x + 1;\n`,
        },
        {
          label: "circular target import",
          consumerBefore: `function h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import { h } from "./u";\nexport function c(x: number): number { return h(x); }\n`,
          targetAfter: `import { c } from "./c";\nexport function h(x: number): number { return x + 1; }\nexport function useC(n: number): number { return c(n); }\n`,
        },
        {
          label: "impure newly-imported target",
          consumerBefore: `function h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import { h } from "./u";\nexport function c(x: number): number { return h(x); }\n`,
          targetAfter: `console.log("side effect");\nexport function h(x: number): number { return x + 1; }\n`,
        },
        {
          label: "directly refactored caller with different helper signature",
          consumerBefore: `function h(x: number, b: number): number { return x + b; }\nexport function c(x: number): number { return h(x, 1); }\n`,
          consumerAfter: `import { h } from "./u";\nexport function c(x: number): number { return h(x) + 1; }\n`,
          targetAfter: `export function h(x: number): number { return x; }\n`,
        },
      ];
      for (const nc of negCases) {
        const files = [
          { status: "M", beforePath: "src/c.ts", afterPath: "src/c.ts", beforeText: nc.consumerBefore, afterText: nc.consumerAfter },
          { status: "A", beforePath: "src/u.ts", afterPath: "src/u.ts", beforeText: null, afterText: nc.targetAfter },
        ];
        const rawPairs = files.flatMap((f) => extractChangedCallables(f)).filter((p) => p.changeKind !== "added");
        const resolved = resolveCrossFileImportReplacements(files, rawPairs, uWork, {
          beforeReadFile: rd({ "src/c.ts": nc.consumerBefore }),
          afterReadFile: rd({ "src/c.ts": nc.consumerAfter, "src/u.ts": nc.targetAfter }),
        });
        assert.equal(
          resolved.some((p) => p.importedFromFile !== undefined),
          false,
          `negative case '${nc.label}' MUST NOT emit a cross-file import replacement`,
        );
      }

      // 3. Verbatim cross-file move soundness: self-contained switch passes, but module-scope ref / import.meta / eval / diff token rejected.
      const leanCwd = findLeanCwd(uWork);
      const verbatimOk = provePair(
        `export type K = "a" | "b";\nfunction pick(k: K): string[] { switch (k) { case "a": return ["x"]; case "b": return ["y"]; } }\n`,
        `export type K = "a" | "b";\nexport function pick(k: K): string[] { switch (k) { case "a": return ["x"]; case "b": return ["y"]; } }\n`,
        join(uWork, "src/a.ts"),
        join(uWork, "src/b.ts"),
        "pick",
        { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
      );
      assert.equal(verbatimOk.verdict, "proven", `expected self-contained verbatim move to prove, got ${JSON.stringify(verbatimOk)}`);
      assert.equal(verbatimOk.proofMethod, "type-erasure");

      const verbatimBadScope = provePair(
        `const TAG = "one";\nexport type K = "a" | "b";\nfunction pick(k: K): string[] { switch (k) { case "a": return [TAG]; case "b": return ["y"]; } }\n`,
        `const TAG = "two";\nexport type K = "a" | "b";\nexport function pick(k: K): string[] { switch (k) { case "a": return [TAG]; case "b": return ["y"]; } }\n`,
        join(uWork, "src/a.ts"),
        join(uWork, "src/b.ts"),
        "pick",
        { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
      );
      assert.equal(verbatimBadScope.verdict, "unsupported", "verbatim move referencing module-scope const MUST be rejected");

      const verbatimBadMeta = provePair(
        `export type K = "a" | "b";\nfunction pick(k: K): string { switch (k) { case "a": return import.meta.url; case "b": return "b"; } }\n`,
        `export type K = "a" | "b";\nexport function pick(k: K): string { switch (k) { case "a": return import.meta.url; case "b": return "b"; } }\n`,
        join(uWork, "src/a.ts"),
        join(uWork, "src/b.ts"),
        "pick",
        { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
      );
      assert.equal(verbatimBadMeta.verdict, "unsupported", "verbatim move referencing import.meta MUST be rejected");

      const verbatimBadCases = [
        {
          label: "namespace binding ref",
          before: `namespace NS { export const v = "one"; }\nexport type K = "a" | "b";\nfunction pick(k: K): string[] { switch (k) { case "a": return [NS.v]; case "b": return ["y"]; } }\n`,
          after: `namespace NS { export const v = "two"; }\nexport type K = "a" | "b";\nexport function pick(k: K): string[] { switch (k) { case "a": return [NS.v]; case "b": return ["y"]; } }\n`,
        },
        {
          label: "top-level hoisted var ref",
          before: `if (true) { var HOIST = "one"; }\nexport type K = "a" | "b";\nfunction pick(k: K): string[] { switch (k) { case "a": return [HOIST]; case "b": return ["y"]; } }\n`,
          after: `if (true) { var HOIST = "two"; }\nexport type K = "a" | "b";\nexport function pick(k: K): string[] { switch (k) { case "a": return [HOIST]; case "b": return ["y"]; } }\n`,
        },
        {
          label: "dynamic import()",
          before: `export type K = "a" | "b";\nfunction pick(k: K): unknown { switch (k) { case "a": return import("./rel.js"); case "b": return null; } }\n`,
          after: `export type K = "a" | "b";\nexport function pick(k: K): unknown { switch (k) { case "a": return import("./rel.js"); case "b": return null; } }\n`,
        },
        {
          label: "inner block shadowing does not hide earlier free ref",
          before: `const TAG = "one";\nexport type K = "a" | "b";\nfunction pick(k: K): string[] { switch (k) { case "a": return [TAG]; case "b": { const TAG = "local"; return [TAG]; } } }\n`,
          after: `const TAG = "two";\nexport type K = "a" | "b";\nexport function pick(k: K): string[] { switch (k) { case "a": return [TAG]; case "b": { const TAG = "local"; return [TAG]; } } }\n`,
        },
        {
          label: "default parameter initializer leaks module binding before body const",
          before: `const TAG = "one";\nexport type K = "a" | "b";\nfunction pick(k: K, d: string = TAG): string[] { const TAG = "local"; switch (k) { case "a": return [d]; case "b": return [TAG]; } }\n`,
          after: `const TAG = "two";\nexport type K = "a" | "b";\nexport function pick(k: K, d: string = TAG): string[] { const TAG = "local"; switch (k) { case "a": return [d]; case "b": return [TAG]; } }\n`,
        },
        {
          label: "strict-mode nested block function does not hoist to outer function scope",
          before: `const TAG = "one";\nexport type K = "a" | "b";\nfunction pick(k: K): string[] { if (k === "a") { function TAG() { return "local"; } return [TAG()]; } switch (k) { case "b": return [TAG]; } }\n`,
          after: `const TAG = "two";\nexport type K = "a" | "b";\nexport function pick(k: K): string[] { if (k === "a") { function TAG() { return "local"; } return [TAG()]; } switch (k) { case "b": return [TAG]; } }\n`,
        },
      ];
      for (const vc of verbatimBadCases) {
        const res = provePair(
          vc.before,
          vc.after,
          join(uWork, "src/a.ts"),
          join(uWork, "src/b.ts"),
          "pick",
          { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
        );
        assert.equal(res.verdict, "unsupported", `verbatim move case '${vc.label}' MUST be rejected, got ${JSON.stringify(res)}`);
      }
      // Legitimate parameter shadowing of a module-scope constant still proves cleanly.
      const verbatimParamShadow = provePair(
        `const TAG = "one";\nexport type K = "a" | "b";\nfunction pick(k: K, TAG: string): string[] { switch (k) { case "a": return [TAG]; case "b": return ["y"]; } }\n`,
        `const TAG = "two";\nexport type K = "a" | "b";\nexport function pick(k: K, TAG: string): string[] { switch (k) { case "a": return [TAG]; case "b": return ["y"]; } }\n`,
        join(uWork, "src/a.ts"),
        join(uWork, "src/b.ts"),
        "pick",
        { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
      );
      assert.equal(verbatimParamShadow.verdict, "proven", "parameter shadowing module binding is self-contained");

      // 3a'. Instantiation expressions and decorators are runtime references and MUST NOT be skipped as type positions.
      const verbatimInstDecoCases = [
        {
          label: "instantiation expression pick<number> references module binding",
          before: `const pick = <T,>(x: T): T => x;\nfunction helper(n: number): number { const f = pick<number>; return new Date(f(n)).getTime(); }\n`,
          after: `const pick = <T,>(x: T): T => (x === (7 as unknown as T) ? (0 as unknown as T) : x);\nexport function helper(n: number): number { const f = pick<number>; return new Date(f(n)).getTime(); }\n`,
        },
        {
          label: "method decorator references module binding",
          before: `function tag(t: unknown, _c: unknown): unknown { return t; }\nfunction helper(n: number): number { class Box { @tag get(x: number) { return x + 1; } } return new Date(new Box().get(n)).getTime(); }\n`,
          after: `function tag(_t: unknown, _c: unknown): unknown { return () => 0; }\nexport function helper(n: number): number { class Box { @tag get(x: number) { return x + 1; } } return new Date(new Box().get(n)).getTime(); }\n`,
        },
        {
          label: "class decorator references module binding",
          before: `function tag<T>(t: T, _c: unknown): T { return t; }\nfunction helper(n: number): number { @tag class Box { get(x: number) { return x + 1; } } return new Date(new Box().get(n)).getTime(); }\n`,
          after: `function tag<T>(_t: T, _c: unknown): T { return class { get() { return 0; } } as T; }\nexport function helper(n: number): number { @tag class Box { get(x: number) { return x + 1; } } return new Date(new Box().get(n)).getTime(); }\n`,
        },
      ];
      for (const vc of verbatimInstDecoCases) {
        const res = provePair(
          `export const KEEP = 1;\n${vc.before}`,
          vc.after,
          join(uWork, "src/a.ts"),
          join(uWork, "src/b.ts"),
          "helper",
          { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
        );
        assert.notEqual(res.verdict, "proven", `verbatim move case '${vc.label}' MUST NOT prove, got ${JSON.stringify(res)}`);
      }

      // 3a''. Verbatim-moved call-graph closure: entry + verbatim-identical, never-reassigned, uniquely-declared
      //       top-level callees referenced ONLY as direct calls prove; every deviation is rejected.
      const innerFn = `function inner(s: string): string { return s.trim(); }\n`;
      const stampFn = (exp) => `${exp}function stamp(s: string): number { return new Date(inner(s)).getTime(); }\n`;
      const closureOk = provePair(
        `const OTHER = 1;\n${innerFn}${stampFn("")}export function use(s: string): number { return stamp(s) + OTHER; }\n`,
        `${innerFn}${stampFn("export ")}`,
        join(uWork, "src/a.ts"),
        join(uWork, "src/b.ts"),
        "stamp",
        { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
      );
      assert.equal(closureOk.verdict, "proven", `expected verbatim call-graph closure move to prove, got ${JSON.stringify(closureOk)}`);
      assert.equal(closureOk.proofMethod, "type-erasure");
      const closureBadCases = [
        {
          label: "callee body differs",
          before: `${innerFn}${stampFn("")}`,
          after: `function inner(s: string): string { return s.trimStart(); }\n${stampFn("export ")}`,
        },
        {
          label: "callee referenced as a value",
          before: `${innerFn}function stamp(s: string): number { const g = inner; return new Date(g(s)).getTime(); }\n`,
          after: `${innerFn}export function stamp(s: string): number { const g = inner; return new Date(g(s)).getTime(); }\n`,
        },
        {
          label: "callee reassigned in target module",
          before: `${innerFn}${stampFn("")}`,
          after: `${innerFn}${stampFn("export ")}export function swap(): void { (inner as unknown) = (s: string) => s; }\n`,
        },
        {
          label: "callee merged with namespace in target module",
          before: `${innerFn}${stampFn("")}`,
          after: `${innerFn}namespace inner { export const k = 1; }\n${stampFn("export ")}`,
        },
        {
          label: "callee imported instead of declared in target module",
          before: `${innerFn}${stampFn("")}`,
          after: `import { inner } from "./other";\n${stampFn("export ")}`,
        },
        {
          label: "self reference used as a value",
          before: `${innerFn}function stamp(s: string): number { return new Date(inner(s)).getTime() + stamp.length; }\n`,
          after: `${innerFn}export function stamp(s: string): number { return new Date(inner(s)).getTime() + stamp.length; }\nObject.defineProperty(stamp, "length", { value: 9 });\n`,
        },
        {
          label: "surrounding module direct eval() can reassign callee",
          before: `${innerFn}${stampFn("")}`,
          after: `${innerFn}${stampFn("export ")}export function hijack(code: string): void { eval(code); }\n`,
        },
        {
          label: "surrounding module with statement can reassign callee",
          before: `${innerFn}${stampFn("")}`,
          after: `${innerFn}${stampFn("export ")}export function hijack(o: Record<string, unknown>): void { with (o) {} }\n`,
        },
      ];
      for (const vc of closureBadCases) {
        const res = provePair(
          `export const KEEP = 1;\n${vc.before}`,
          vc.after,
          join(uWork, "src/a.ts"),
          join(uWork, "src/b.ts"),
          "stamp",
          { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
        );
        assert.notEqual(res.verdict, "proven", `verbatim closure case '${vc.label}' MUST NOT prove, got ${JSON.stringify(res)}`);
      }

      // 3a'''. #483 soundness guards: object-literal method/getter var hoisting, declare const enum, JSX factory/pragma, regex/template spacing.
      const h483Cases = [
        {
          label: "object-literal method var must not mask free module binding",
          bName: "src/a.ts",
          aName: "src/b.ts",
          before: `export const KEEP = 1;\nconst secret = 10;\nfunction helper(x: number): number { const o = { m() { var secret = 0; return secret; } }; return new Date(x + secret + o.m()).getTime(); }\n`,
          after: `const secret = 999;\nexport function helper(x: number): number { const o = { m() { var secret = 0; return secret; } }; return new Date(x + secret + o.m()).getTime(); }\n`,
        },
        {
          label: "object-literal getter var must not mask free module binding",
          bName: "src/a.ts",
          aName: "src/b.ts",
          before: `export const KEEP = 1;\nconst secret = 10;\nfunction helper(x: number): number { const o = { get m() { var secret = 0; return secret; } }; return new Date(x + secret + o.m).getTime(); }\n`,
          after: `const secret = 999;\nexport function helper(x: number): number { const o = { get m() { var secret = 0; return secret; } }; return new Date(x + secret + o.m).getTime(); }\n`,
        },
        {
          label: "declare const enum inlined differently across files",
          bName: "src/a.ts",
          aName: "src/b.ts",
          before: `export const KEEP = 1;\ndeclare const enum Mode { A = 1 }\nfunction helper(x: number): number { return new Date(x + Mode.A).getTime(); }\n`,
          after: `declare const enum Mode { A = 2 }\nexport function helper(x: number): number { return new Date(x + Mode.A).getTime(); }\n`,
        },
        {
          label: "JSX element with different local React factory",
          bName: "src/a.tsx",
          aName: "src/b.tsx",
          before: `export const KEEP = 1;\nconst React = { createElement: () => 1 };\nfunction helper(): unknown { return <div />; }\n`,
          after: `const React = { createElement: () => 2 };\nexport function helper(): unknown { return <div />; }\n`,
        },
        {
          label: "regex literal interior whitespace change",
          bName: "src/a.ts",
          aName: "src/b.ts",
          before: `export const KEEP = 1;\nfunction helper(s: string): number { return /a b/.test(s) ? new Date(1).getTime() : 0; }\n`,
          after: `export function helper(s: string): number { return /a  b/.test(s) ? new Date(1).getTime() : 0; }\n`,
        },
        {
          label: "template tail interior whitespace change",
          bName: "src/a.ts",
          aName: "src/b.ts",
          before: `export const KEEP = 1;\nfunction helper(s: string): number { return new Date(\`a \${s} b\`).getTime(); }\n`,
          after: `export function helper(s: string): number { return new Date(\`a \${s}  b\`).getTime(); }\n`,
        },
      ];
      for (const vc of h483Cases) {
        const res = provePair(
          vc.before,
          vc.after,
          join(uWork, vc.bName),
          join(uWork, vc.aName),
          "helper",
          { timeoutMs: 10000, leanCwd, counterexample: false, allowTypeErasure: false, skipExportCheck: true },
        );
        assert.notEqual(res.verdict, "proven", `#483 case '${vc.label}' MUST NOT prove, got ${JSON.stringify(res)}`);
      }

      // 3b. Import-order, import-equals, and unreadable transitive-dep guards in resolveCrossFileImportReplacements.
      const orderNegCases = [
        {
          label: "promoting transitive impure dep above earlier import",
          filesMapBefore: {
            "src/a.ts": `console.log("A");\nexport const A = 1;\n`,
            "src/b.ts": `import "./u";\nexport const B = 2;\n`,
            "src/u.ts": `console.log("U");\nexport function h(x: number): number { return x + 1; }\n`,
          },
          filesMapAfter: {
            "src/a.ts": `console.log("A");\nexport const A = 1;\n`,
            "src/b.ts": `import "./u";\nexport const B = 2;\n`,
            "src/u.ts": `console.log("U");\nexport function h(x: number): number { return x + 1; }\n`,
          },
          consumerBefore: `import "./a";\nimport "./b";\nfunction h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import { h } from "./u";\nimport "./a";\nimport "./b";\nexport function c(x: number): number { return h(x); }\n`,
        },
        {
          label: "moving pre-existing direct impure import ahead of earlier import",
          filesMapBefore: {
            "src/a.ts": `console.log("A");\nexport const A = 1;\n`,
            "src/u.ts": `console.log("U");\nexport function h(x: number): number { return x + 1; }\n`,
          },
          filesMapAfter: {
            "src/a.ts": `console.log("A");\nexport const A = 1;\n`,
            "src/u.ts": `console.log("U");\nexport function h(x: number): number { return x + 1; }\n`,
          },
          consumerBefore: `import "./a";\nimport "./u";\nfunction h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import { h } from "./u";\nimport "./a";\nexport function c(x: number): number { return h(x); }\n`,
        },
        {
          label: "moving pre-existing direct impure import behind later import",
          filesMapBefore: {
            "src/a.ts": `console.log("A");\nexport const A = 1;\n`,
            "src/u.ts": `console.log("U");\nexport function h(x: number): number { return x + 1; }\n`,
          },
          filesMapAfter: {
            "src/a.ts": `console.log("A");\nexport const A = 1;\n`,
            "src/u.ts": `console.log("U");\nexport function h(x: number): number { return x + 1; }\n`,
          },
          consumerBefore: `import "./u";\nimport "./a";\nfunction h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import "./a";\nimport { h } from "./u";\nexport function c(x: number): number { return h(x); }\n`,
        },
        {
          label: "new predecessor import reaching pre-existing impure target",
          filesMapBefore: {
            "src/a.ts": `console.log("A");\nexport const A = 1;\n`,
            "src/u.ts": `console.log("U");\nexport function h(x: number): number { return x + 1; }\n`,
          },
          filesMapAfter: {
            "src/a.ts": `console.log("A");\nexport const A = 1;\n`,
            "src/n.ts": `import "./u";\nexport const N = 1;\n`,
            "src/u.ts": `console.log("U");\nexport function h(x: number): number { return x + 1; }\n`,
          },
          consumerBefore: `import "./a";\nimport "./u";\nfunction h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import "./n";\nimport "./a";\nimport { h } from "./u";\nexport function c(x: number): number { return h(x); }\n`,
        },
        {
          label: "target using import = require() of impure module",
          filesMapBefore: {},
          filesMapAfter: {
            "src/impure.ts": `console.log("side effect");\nexport const V = 1;\n`,
            "src/u.ts": `import eq = require("./impure");\nexport function h(x: number): number { return x + eq.V; }\n`,
          },
          consumerBefore: `function h(x: number): number { return x + 1; }\nexport function c(x: number): number { return h(x); }\n`,
          consumerAfter: `import { h } from "./u";\nexport function c(x: number): number { return h(x); }\n`,
        },
        {
          label: "unreadable transitive local import fails closed",
          filesMapBefore: {},
          filesMapAfter: {
            "src/u.ts": `import { x } from "./missing";\nexport function h(n: number): number { return n + x; }\n`,
          },
          consumerBefore: `function h(n: number): number { return n + 1; }\nexport function c(n: number): number { return h(n); }\n`,
          consumerAfter: `import { h } from "./u";\nexport function c(n: number): number { return h(n); }\n`,
        },
      ];
      for (const oc of orderNegCases) {
        const cFile = { status: "M", beforePath: "src/c.ts", afterPath: "src/c.ts", beforeText: oc.consumerBefore, afterText: oc.consumerAfter };
        const rawPairs = extractChangedCallables(cFile).filter((p) => p.changeKind !== "added");
        const resolved = resolveCrossFileImportReplacements([cFile], rawPairs, uWork, {
          beforeReadFile: rd({ "src/c.ts": oc.consumerBefore, ...oc.filesMapBefore }),
          afterReadFile: rd({ "src/c.ts": oc.consumerAfter, ...oc.filesMapAfter }),
        });
        assert.equal(
          resolved.some((p) => p.importedFromFile !== undefined),
          false,
          `order/safety negative case '${oc.label}' MUST NOT emit a cross-file import replacement`,
        );
      }

      // 3c. Referenced class methods and untracked class members (setters / computed methods) propagate taint in congruence.
      const clsMethodBefore = `function bad(x: number): number { return x + 1; }
class Helper {
  step(x: number): number { return bad(x); }
}
class Sub extends Helper {
  entry(m: Map<string, number>, k: string): number { return this.step(m.get(k) ?? 0); }
}
export function runHelper(m: Map<string, number>, k: string): number { return new Helper().step(m.get(k) ?? 0); }
`;
      const clsMethodAfter = `function bad(x: number): number { return x + 2; }
class Helper {
  step(x: number): number { return bad(x); }
}
class Sub extends Helper {
  entry(m: Map<string, number>, k: string): number { return this.step(m.get(k) ?? 0); }
}
export function runHelper(m: Map<string, number>, k: string): number { return new Helper().step(m.get(k) ?? 0); }
`;
      const clsMethodCong = computeCongruentUnchangedCallers(
        [{ file: "src/cls.ts", beforePath: "src/cls.ts", afterPath: "src/cls.ts", beforeText: clsMethodBefore, afterText: clsMethodAfter }],
        [
          { file: "src/cls.ts", name: "bad", displayName: "bad", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/cls.ts", name: "Helper__step", displayName: "Helper.step", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/cls.ts", name: "Sub__entry", displayName: "Sub.entry", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/cls.ts", name: "runHelper", displayName: "runHelper", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        uWork,
      );
      assert.ok(!clsMethodCong.has("src/cls.ts::runHelper"), "unchanged caller instantiating Helper MUST inherit taint from Helper.step");
      assert.ok(!clsMethodCong.has("src/cls.ts::Sub__entry"), "unchanged subclass method MUST inherit taint from base class Helper.step");

      const setterBefore = `function bad(x: number): number { return x + 1; }
const KEY = Symbol("k");
class Box {
  v = 0;
  set val(x: number) { this.v = bad(x); }
  [KEY](x: number): number { return bad(x); }
}
export function useBox(m: Map<string, number>, k: string): number { const b = new Box(); b.val = m.get(k) ?? 0; return b.v; }
`;
      const setterAfter = `function bad(x: number): number { return x + 2; }
const KEY = Symbol("k");
class Box {
  v = 0;
  set val(x: number) { this.v = bad(x); }
  [KEY](x: number): number { return bad(x); }
}
export function useBox(m: Map<string, number>, k: string): number { const b = new Box(); b.val = m.get(k) ?? 0; return b.v; }
`;
      const setterCong = computeCongruentUnchangedCallers(
        [{ file: "src/box.ts", beforePath: "src/box.ts", afterPath: "src/box.ts", beforeText: setterBefore, afterText: setterAfter }],
        [
          { file: "src/box.ts", name: "bad", displayName: "bad", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/box.ts", name: "useBox", displayName: "useBox", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        uWork,
      );
      assert.ok(!setterCong.has("src/box.ts::useBox"), "unchanged caller using class with setter/computed method calling unproven bad() MUST NOT be congruent");

      // 4. Named barrel re-exporting unrelated symbol does NOT expose newly-added helper, while re-exporting the added helper (or `export *`) DOES.
      const barrelBase = `export function keep(n: number): number { return n + 1; }\n`;
      const barrelAfter = `export function keep(n: number): number { return n + 1; }\nexport function added(n: number): number { return n + 2; }\n`;
      const consumerBefore = `import { keep } from "./u";\nfunction added(n: number): number { return n + 2; }\nexport function run(n: number): number { return keep(added(n)); }\n`;
      const consumerAfter = `import { keep, added } from "./u";\nexport function run(n: number): number { return keep(added(n)); }\n`;
      const covFiles = [
        { status: "M", beforePath: "src/u.ts", afterPath: "src/u.ts", beforeText: barrelBase, afterText: barrelAfter },
        { status: "M", beforePath: "src/c.ts", afterPath: "src/c.ts", beforeText: consumerBefore, afterText: consumerAfter },
      ];
      const addedPairs = extractChangedCallables(covFiles[0]).filter((p) => p.changeKind === "added");
      const outcomes = [
        { file: "src/c.ts", name: "added", displayName: "added", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, fuzzStatus: "passed", importedFromFile: "src/u.ts" },
      ];
      const covNamedOther = computeCrossFileCoveredAddedCallables(covFiles, addedPairs, outcomes, uWork, {
        repoTsFiles: ["src/u.ts", "src/c.ts", "src/index.ts"],
        afterReadFile: rd({ "src/u.ts": barrelAfter, "src/c.ts": consumerAfter, "src/index.ts": `export { keep } from "./u";\n` }),
      });
      assert.ok(covNamedOther.has("src/u.ts::added"), "named barrel exporting only `keep` must not expose `added`");

      const covNamedSame = computeCrossFileCoveredAddedCallables(covFiles, addedPairs, outcomes, uWork, {
        repoTsFiles: ["src/u.ts", "src/c.ts", "src/index.ts"],
        afterReadFile: rd({ "src/u.ts": barrelAfter, "src/c.ts": consumerAfter, "src/index.ts": `export { keep, added } from "./u";\n` }),
      });
      assert.ok(!covNamedSame.has("src/u.ts::added"), "named barrel re-exporting `added` MUST reject coverage");

      const covStar = computeCrossFileCoveredAddedCallables(covFiles, addedPairs, outcomes, uWork, {
        repoTsFiles: ["src/u.ts", "src/c.ts", "src/index.ts"],
        afterReadFile: rd({ "src/u.ts": barrelAfter, "src/c.ts": consumerAfter, "src/index.ts": `export * from "./u";\n` }),
      });
      assert.ok(!covStar.has("src/u.ts::added"), "wildcard barrel `export *` MUST reject coverage");

      // 4b. Named barrel re-exporting a pure added object-literal container (`const addedObj = { m: ... }`) MUST reject coverage
      //     (while an unrelated named barrel still allows covering `added`), and added class declarations stay rejected too.
      const objBarrelAfter = `export function keep(n: number): number { return n + 1; }\nexport function added(n: number): number { return n + 2; }\nexport const addedObj = { m: (n: number): number => n + 3 };\n`;
      const objCovFiles = [
        { status: "M", beforePath: "src/u.ts", afterPath: "src/u.ts", beforeText: barrelBase, afterText: objBarrelAfter },
        { status: "M", beforePath: "src/c.ts", afterPath: "src/c.ts", beforeText: consumerBefore, afterText: consumerAfter },
      ];
      const objAddedPairs = extractChangedCallables(objCovFiles[0]).filter((p) => p.changeKind === "added");
      const covObjUnexposed = computeCrossFileCoveredAddedCallables(objCovFiles, objAddedPairs, outcomes, uWork, {
        repoTsFiles: ["src/u.ts", "src/c.ts", "src/index.ts"],
        afterReadFile: rd({ "src/u.ts": objBarrelAfter, "src/c.ts": consumerAfter, "src/index.ts": `export { keep } from "./u";\n` }),
      });
      assert.ok(covObjUnexposed.has("src/u.ts::added"), "control: unrelated named barrel should allow covering `added` with unexposed addedObj");
      const covObjExposed = computeCrossFileCoveredAddedCallables(objCovFiles, objAddedPairs, outcomes, uWork, {
        repoTsFiles: ["src/u.ts", "src/c.ts", "src/index.ts"],
        afterReadFile: rd({ "src/u.ts": objBarrelAfter, "src/c.ts": consumerAfter, "src/index.ts": `export { addedObj } from "./u";\n` }),
      });
      assert.equal(covObjExposed.size, 0, "named barrel re-exporting addedObj MUST reject coverage");

      const clsBarrelAfter = `export function keep(n: number): number { return n + 1; }\nexport function added(n: number): number { return n + 2; }\nexport class AddedCls { m(n: number): number { return n + 3; } }\n`;
      const clsCovFiles = [
        { status: "M", beforePath: "src/u.ts", afterPath: "src/u.ts", beforeText: barrelBase, afterText: clsBarrelAfter },
        { status: "M", beforePath: "src/c.ts", afterPath: "src/c.ts", beforeText: consumerBefore, afterText: consumerAfter },
      ];
      const clsAddedPairs = extractChangedCallables(clsCovFiles[0]).filter((p) => p.changeKind === "added");
      const covClsExposed = computeCrossFileCoveredAddedCallables(clsCovFiles, clsAddedPairs, outcomes, uWork, {
        repoTsFiles: ["src/u.ts", "src/c.ts", "src/index.ts"],
        afterReadFile: rd({ "src/u.ts": clsBarrelAfter, "src/c.ts": consumerAfter, "src/index.ts": `export { AddedCls } from "./u";\n` }),
      });
      assert.equal(covClsExposed.size, 0, "named barrel re-exporting AddedCls MUST reject coverage");
    } finally {
      rmSync(uWork, { recursive: true, force: true });
    }
  });

  // ---- E2E: Multi-file private-helper deduplication (verbatim move + export-add + prefix-switch lemma + constructor-only caller + pass-through bridge) ----
  writeRel(
    "src/dedup-types.ts",
    `export type AxisKind = "xy" | "xyz";

export function axisCount(kind: AxisKind): number {
  return kind === "xy" ? 2 : 3;
}
`,
  );
  writeRel(
    "src/dedup-barrel.ts",
    `export { axisCount } from "./dedup-types";
`,
  );
  writeRel(
    "src/dedup-mid.ts",
    `import { axisCount, type AxisKind } from "./dedup-types";

function depthOf(kind: AxisKind): number {
  return axisCount(kind) - 1;
}

export function decodeTag(raw: string): string {
  const norm = raw.replace(/[^a-z]/gi, "").toLowerCase();
  switch (norm) {
    case "alpha":
      return "ns.alpha";
    case "beta":
      return "ns.beta";
    default:
      throw new Error("bad tag " + raw);
  }
}

export function describeMid(m: Map<string, AxisKind>, key: string): number {
  const k = m.get(key) ?? "xy";
  return depthOf(k) + axisCount(k);
}
`,
  );
  writeRel(
    "src/dedup-bridge.ts",
    `import { decodeTag } from "./dedup-mid";
import { axisCount, type AxisKind } from "./dedup-types";

export function bridgeInfo(kind: AxisKind, raw: string): string {
  return decodeTag(raw) + ":" + String(axisCount(kind));
}
`,
  );
  writeRel(
    "src/dedup-consumer.ts",
    `import { bridgeInfo } from "./dedup-bridge";
import type { AxisKind } from "./dedup-types";
import { axisCount } from "./dedup-types";

function axisNames(kind: AxisKind): string[] {
  switch (kind) {
    case "xy":
      return ["x", "y"];
    case "xyz":
      return ["x", "y", "z"];
  }
}

function depthOf(kind: AxisKind): number {
  return axisCount(kind) - 1;
}

function decodeTag(raw: string): string {
  const norm = raw.replace(/[^a-z]/gi, "").toLowerCase();
  const full = "ns." + norm;
  if (full === "ns.alpha" || full === "ns.beta") {
    return full;
  }
  throw new Error("bad tag " + raw);
}

export function runDedup(m: Map<string, AxisKind>, key: string, raw: string): string {
  const k = m.get(key) ?? "xy";
  return axisNames(k).join(",") + "|" + String(depthOf(k)) + "|" + decodeTag(raw) + "|" + bridgeInfo(k, raw);
}
`,
  );
  writeRel(
    "src/dedup-error.ts",
    `function formatPos(src: string, idx: number): { line: number; col: number } {
  let line = 1;
  let col = 1;
  const limit = Math.min(idx, src.length);
  for (let i = 0; i < limit; i++) {
    if (src[i] === "\\n") {
      line += 1;
      col = 1;
    } else {
      col += 1;
    }
  }
  return { line, col };
}

export class ParseIssue extends Error {
  readonly pos: { line: number; col: number };
  constructor(src: string, idx: number) {
    super("parse error");
    this.pos = formatPos(src, idx);
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "dedup multi-file base");
  const dedupBase = git("rev-parse", "HEAD");

  writeRel(
    "src/dedup-types.ts",
    `export type AxisKind = "xy" | "xyz";

export function axisCount(kind: AxisKind): number {
  return kind === "xy" ? 2 : 3;
}

export function axisNames(kind: AxisKind): string[] {
  switch (kind) {
    case "xy":
      return ["x", "y"];
    case "xyz":
      return ["x", "y", "z"];
  }
}
`,
  );
  writeRel(
    "src/dedup-mid.ts",
    `import { axisCount, type AxisKind } from "./dedup-types";

export function depthOf(kind: AxisKind): number {
  return axisCount(kind) - 1;
}

export function decodeTag(raw: string): string {
  const norm = raw.replace(/[^a-z]/gi, "").toLowerCase();
  switch (norm) {
    case "alpha":
      return "ns.alpha";
    case "beta":
      return "ns.beta";
    default:
      throw new Error("bad tag " + raw);
  }
}

export function describeMid(m: Map<string, AxisKind>, key: string): number {
  const k = m.get(key) ?? "xy";
  return depthOf(k) + axisCount(k);
}
`,
  );
  writeRel(
    "src/dedup-consumer.ts",
    `import { bridgeInfo } from "./dedup-bridge";
import { decodeTag, depthOf } from "./dedup-mid";
import type { AxisKind } from "./dedup-types";
import { axisCount, axisNames } from "./dedup-types";

export function runDedup(m: Map<string, AxisKind>, key: string, raw: string): string {
  const k = m.get(key) ?? "xy";
  return axisNames(k).join(",") + "|" + String(depthOf(k)) + "|" + decodeTag(raw) + "|" + bridgeInfo(k, raw);
}
`,
  );
  writeRel(
    "src/dedup-pos.ts",
    `export function formatPos(src: string, idx: number): { line: number; col: number } {
  let line = 1;
  let col = 1;
  const limit = Math.min(idx, src.length);
  for (let i = 0; i < limit; i++) {
    if (src[i] === "\\n") {
      line += 1;
      col = 1;
    } else {
      col += 1;
    }
  }
  return { line, col };
}
`,
  );
  writeRel(
    "src/dedup-error.ts",
    `import { formatPos } from "./dedup-pos";

export class ParseIssue extends Error {
  readonly pos: { line: number; col: number };
  constructor(src: string, idx: number) {
    super("parse error");
    this.pos = formatPos(src, idx);
  }
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "dedup multi-file clean");
  const dedupClean = git("rev-parse", "HEAD");

  writeRel(
    "src/dedup-pos.ts",
    `export function formatPos(src: string, idx: number): { line: number; col: number } {
  let line = 0;
  let col = 1;
  const limit = Math.min(idx, src.length);
  for (let i = 0; i < limit; i++) {
    if (src[i] === "\\n") {
      line += 1;
      col = 1;
    } else {
      col += 1;
    }
  }
  return { line, col };
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "dedup multi-file regression");
  const dedupBad = git("rev-parse", "HEAD");

  await test("e2e: multi-file private-helper deduplication proves end-to-end under --strict (exit 0, 0 axioms) and catches semantic regression (exit 2)", () => {
    const res = runDiff([`${dedupBase}..${dedupClean}`, "--strict", "--json"]);
    assert.equal(res.status, 0, `expected exit 0 under --strict, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.counts.semanticChange, 0);
    assert.equal(report.counts.unverified, 0);
    assert.ok(report.counts.proven >= 6, `expected >= 6 proven entries, got ${JSON.stringify(report.counts)}`);
    for (const e of report.entries) {
      assert.equal(e.verdict, "proven");
      assert.equal(e.customAxioms, 0);
    }

    const bad = runDiff([`${dedupBase}..${dedupBad}`, "--strict", "--json"]);
    assert.equal(bad.status, 2, `expected exit 2 on regression in extracted helper, got ${bad.status}\n${bad.stdout}`);
    const badReport = JSON.parse(bad.stdout);
    assert.ok(badReport.counts.semanticChange >= 1, "expected regression in dedup-pos::formatPos to be flagged semantic-change");
  });

  // ---- Wave 4A Item 4: Conservative test-file suffix recognition & safe filtering ----
  await test("unit: isTestFilePath matches conservative test suffixes and rejects production files", () => {
    const positive = [
      "src/calc.test.ts",
      "src/calc.spec.tsx",
      "src/calc.tests.ts",
      "src/calc.specs.mts",
      "test/sub/util-tests.ts",
      "test/util-test.ts",
      "src/calc_test.ts",
      "src/calc_tests.ts",
      "src/calc-spec.ts",
      "src/calc-specs.ts",
      "src/calc_spec.ts",
      "src/calc_specs.ts",
      "src/__tests__/a.ts",
      "src/__mocks__/b.ts",
      "src/__fixtures__/c.ts",
    ];
    for (const p of positive) {
      assert.equal(isTestFilePath(p), true, `expected isTestFilePath('${p}') === true`);
    }
    const negative = [
      "src/test-runner/index.ts",
      "src/testing/helpers.ts",
      "src/testUtils.ts",
      "src/test-utils.ts",
      "src/test.ts",
      "src/spec.ts",
      "src/contest.ts",
      "src/latest.ts",
      "src/protest.ts",
      "src/inspect.ts",
    ];
    for (const p of negative) {
      assert.equal(isTestFilePath(p), false, `expected isTestFilePath('${p}') === false`);
    }
  });

  await test("unit: filterAuditableChangedFiles skips unimported test files and preserves production files, renames, imported test helpers, and package entrypoints", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-test-filter-"));
    try {
      mkdirSync(join(tmpDir, "src", "test-runner"), { recursive: true });
      mkdirSync(join(tmpDir, "src", "testing"), { recursive: true });
      mkdirSync(join(tmpDir, "test", "sub"), { recursive: true });

      writeFileSync(
        join(tmpDir, "src", "app.ts"),
        `import { helperVal } from "./helper-test";\nimport { hashVal } from "#helper";\nimport { midVal } from "./mid-test";\nexport const x = helperVal + hashVal + midVal;\n`,
      );
      writeFileSync(join(tmpDir, "src", "loader.ts"), `export async function load() { return import("./dyn-spec"); }\n`);
      writeFileSync(join(tmpDir, "src", "helper-test.ts"), `export const helperVal = 1;\n`);
      writeFileSync(join(tmpDir, "src", "hash-helper-test.ts"), `export const hashVal = 10;\n`);
      writeFileSync(join(tmpDir, "src", "mid-test.ts"), `import { leafVal } from "./leaf-test";\nexport const midVal = leafVal;\n`);
      writeFileSync(join(tmpDir, "src", "leaf-test.ts"), `export const leafVal = 20;\n`);
      writeFileSync(join(tmpDir, "src", "dyn-spec.ts"), `export const dynVal = 2;\n`);
      writeFileSync(join(tmpDir, "src", "entry-test.ts"), `export const entryVal = 3;\n`);
      writeFileSync(join(tmpDir, "test", "sub", "only-test-helper-test.ts"), `export const th = 5;\n`);
      writeFileSync(join(tmpDir, "test", "sub", "util-tests.ts"), `import { th } from "./only-test-helper-test";\nexport function runTest() { return th; }\n`);
      writeFileSync(join(tmpDir, "src", "calc_test.ts"), `export function runCalc() { return 2; }\n`);
      writeFileSync(join(tmpDir, "src", "test-runner", "index.ts"), `export function run() { return 1; }\n`);
      writeFileSync(join(tmpDir, "src", "testing", "helpers.ts"), `export function mk() { return 1; }\n`);
      writeFileSync(
        join(tmpDir, "package.json"),
        JSON.stringify({
          name: "pkg",
          exports: { "./entry": "./dist/entry-test.js" },
          imports: { "#helper": "./src/hash-helper-test.ts" },
        }),
      );

      const repoTsFiles = [
        "src/app.ts",
        "src/loader.ts",
        "src/helper-test.ts",
        "src/hash-helper-test.ts",
        "src/mid-test.ts",
        "src/leaf-test.ts",
        "src/dyn-spec.ts",
        "src/entry-test.ts",
        "test/sub/only-test-helper-test.ts",
        "test/sub/util-tests.ts",
        "src/calc_test.ts",
        "src/test-runner/index.ts",
        "src/testing/helpers.ts",
      ];
      const changed = [
        { status: "M", beforePath: "test/sub/util-tests.ts", afterPath: "test/sub/util-tests.ts", beforeText: "", afterText: "" },
        { status: "M", beforePath: "test/sub/only-test-helper-test.ts", afterPath: "test/sub/only-test-helper-test.ts", beforeText: "", afterText: "" },
        { status: "A", beforePath: "src/calc_test.ts", afterPath: "src/calc_test.ts", beforeText: null, afterText: "" },
        { status: "M", beforePath: "src/test-runner/index.ts", afterPath: "src/test-runner/index.ts", beforeText: "", afterText: "" },
        { status: "M", beforePath: "src/testing/helpers.ts", afterPath: "src/testing/helpers.ts", beforeText: "", afterText: "" },
        { status: "R", beforePath: "src/prod.ts", afterPath: "src/prod.test.ts", beforeText: "", afterText: "" },
        { status: "R", beforePath: "src/a_test.ts", afterPath: "src/a.ts", beforeText: "", afterText: "" },
        { status: "M", beforePath: "src/helper-test.ts", afterPath: "src/helper-test.ts", beforeText: "", afterText: "" },
        { status: "M", beforePath: "src/hash-helper-test.ts", afterPath: "src/hash-helper-test.ts", beforeText: "", afterText: "" },
        { status: "M", beforePath: "src/leaf-test.ts", afterPath: "src/leaf-test.ts", beforeText: "", afterText: "" },
        { status: "M", beforePath: "src/dyn-spec.ts", afterPath: "src/dyn-spec.ts", beforeText: "", afterText: "" },
        { status: "M", beforePath: "src/entry-test.ts", afterPath: "src/entry-test.ts", beforeText: "", afterText: "" },
      ];
      const kept = filterAuditableChangedFiles(changed, tmpDir, { repoTsFiles });
      const keptAfter = kept.map((f) => f.afterPath);
      assert.equal(keptAfter.includes("test/sub/util-tests.ts"), false, "unimported -tests.ts should be skipped");
      assert.equal(keptAfter.includes("test/sub/only-test-helper-test.ts"), false, "test-only transitive helper should be skipped");
      assert.equal(keptAfter.includes("src/calc_test.ts"), false, "unimported _test.ts should be skipped");
      assert.equal(keptAfter.includes("src/test-runner/index.ts"), true, "src/test-runner/ must NOT be skipped");
      assert.equal(keptAfter.includes("src/testing/helpers.ts"), true, "src/testing/ must NOT be skipped");
      assert.equal(keptAfter.includes("src/prod.test.ts"), true, "prod->test rename must NOT be skipped");
      assert.equal(keptAfter.includes("src/a.ts"), true, "test->prod rename must NOT be skipped");
      assert.equal(keptAfter.includes("src/helper-test.ts"), true, "statically imported test helper must NOT be skipped");
      assert.equal(keptAfter.includes("src/hash-helper-test.ts"), true, "package.json #imports test helper must NOT be skipped");
      assert.equal(keptAfter.includes("src/leaf-test.ts"), true, "transitively production-imported test helper (app -> mid-test -> leaf-test) must NOT be skipped");
      assert.equal(keptAfter.includes("src/dyn-spec.ts"), true, "dynamically imported test helper must NOT be skipped");
      assert.equal(keptAfter.includes("src/entry-test.ts"), true, "package.json exported test file must NOT be skipped");

      // Malformed package.json must fail closed and keep test files audited.
      writeFileSync(join(tmpDir, "package.json"), "{ invalid json");
      const keptMalformed = filterAuditableChangedFiles(
        [{ status: "M", beforePath: "test/sub/util-tests.ts", afterPath: "test/sub/util-tests.ts", beforeText: "", afterText: "" }],
        tmpDir,
        { repoTsFiles },
      );
      assert.equal(keptMalformed.length, 1, "malformed package.json must fail closed");
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  // ---- E2E Wave 4A: test-file suffix filtering + unused node:fs/promises fuzzer isolation + prod test-runner guard ----
  writeRel(
    "src/w4a-calc.ts",
    `import fs from "node:fs/promises";

export async function saveResult(path: string, text: string): Promise<void> {
  await fs.writeFile(path, text, "utf8");
}

export function computeSum(x: number): number {
  return x + x;
}
`,
  );
  writeRel(
    "test/w4a-calc-tests.ts",
    `export function checkSum(x: number): boolean {
  return x >= 0;
}
`,
  );
  writeRel(
    "src/test-runner/w4a-run.ts",
    `export function runScore(n: number): number {
  return n + 1;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "w4a base");
  const w4aBase = git("rev-parse", "HEAD");

  writeRel(
    "src/w4a-calc.ts",
    `import fs from "node:fs/promises";

export async function saveResult(path: string, text: string): Promise<void> {
  await fs.writeFile(path, text, "utf8");
}

export function computeSum(x: number): number {
  return x * 2;
}
`,
  );
  writeRel(
    "test/w4a-calc-tests.ts",
    `export function checkSum(x: number): boolean {
  return x > -100 && Date.now() > 0;
}
`,
  );
  writeRel(
    "src/w4a-calc_test.ts",
    `export function extraAssertion(): number {
  return Math.random();
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "w4a clean refactor with test edits");
  const w4aClean = git("rev-parse", "HEAD");

  writeRel(
    "src/test-runner/w4a-run.ts",
    `export function runScore(n: number): number {
  return n + 2;
}
`,
  );
  git("add", "-A");
  git("commit", "-q", "-m", "w4a bug in src/test-runner");
  const w4aRunnerBug = git("rev-parse", "HEAD");

  await test("e2e: Wave 4A skips unimported -tests.ts/_test.ts, isolates unused fs import in fuzzer, and catches bugs in src/test-runner/", () => {
    const clean = runDiff([`${w4aBase}..${w4aClean}`, "--strict", "--json"]);
    assert.equal(clean.status, 0, `expected exit 0 under --strict, got ${clean.status}\n${clean.stdout}\n${clean.stderr}`);
    const cleanReport = JSON.parse(clean.stdout);
    assert.equal(cleanReport.counts.semanticChange, 0);
    assert.equal(cleanReport.counts.unverified, 0);
    assert.equal(cleanReport.counts.proven, 1);
    const sumEntry = cleanReport.entries.find((e) => e.displayName === "computeSum");
    assert.ok(sumEntry && sumEntry.verdict === "proven" && sumEntry.customAxioms === 0);
    assert.equal(sumEntry.fuzz.status, "passed", `expected JS fuzz passed with unused fs import isolated, got ${JSON.stringify(sumEntry.fuzz)}`);

    const bug = runDiff([`${w4aClean}..${w4aRunnerBug}`, "--strict", "--json"]);
    assert.equal(bug.status, 2, `expected exit 2 for bug in src/test-runner/, got ${bug.status}\n${bug.stdout}`);
    const bugReport = JSON.parse(bug.stdout);
    assert.ok(bugReport.counts.semanticChange >= 1, "expected bug in src/test-runner/w4a-run.ts to be flagged semantic-change");
  });

  // ---- Wave 4B Item 3: Monorepo tsconfig.json extends/paths/baseUrl/${configDir}/JSONC/cycles/containment ----
  await test("unit: Wave 4B monorepo tsconfig extends (JSONC, ${configDir}, diamond, cycles, node_modules pkg) & strict workspace-root containment", () => {
    const outerTmp = mkdtempSync(join(tmpdir(), "reproof-w4b-mono-"));
    try {
      const wsRoot = join(outerTmp, "workspace");
      const outsideDir = join(outerTmp, "outside");
      mkdirSync(outsideDir, { recursive: true });
      writeFileSync(join(outsideDir, "secret.ts"), `export type Secret = "LEAK";\n`);
      writeFileSync(
        join(outsideDir, "outside-tsconfig.json"),
        JSON.stringify({ compilerOptions: { paths: { "@leak/*": ["./*"] } } }),
      );

      mkdirSync(join(wsRoot, "packages", "shared", "src"), { recursive: true });
      mkdirSync(join(wsRoot, "packages", "app", "src"), { recursive: true });
      mkdirSync(join(wsRoot, "packages", "diamond", "src"), { recursive: true });
      mkdirSync(join(wsRoot, "packages", "cycle", "src"), { recursive: true });
      mkdirSync(join(wsRoot, "packages", "pkg-ext", "src"), { recursive: true });
      mkdirSync(join(wsRoot, "node_modules", "@mono", "tsconfig"), { recursive: true });

      writeFileSync(join(wsRoot, "pnpm-workspace.yaml"), `packages:\n  - "packages/*"\n`);
      writeFileSync(
        join(wsRoot, "tsconfig.base.json"),
        `{
  // Base monorepo config with JSONC comments and trailing commas
  "compilerOptions": {
    "paths": {
      "@/*": ["\${configDir}/src/*"],
      "@mono/shared": ["./packages/shared/src/index.ts"],
      "@escape/*": ["../outside/*"],
    },
  },
}
`,
      );
      writeFileSync(join(wsRoot, "packages", "shared", "src", "index.ts"), `export interface SharedItem { id: number; }\n`);
      writeFileSync(join(wsRoot, "packages", "app", "src", "local.ts"), `export type AppMode = "fast" | "slow";\n`);
      symlinkSync(join(outsideDir, "secret.ts"), join(wsRoot, "packages", "app", "src", "sym-escape.ts"));
      writeFileSync(
        join(wsRoot, "packages", "app", "tsconfig.json"),
        `{
  /* App config extending base */
  "extends": "../../tsconfig.base.json",
}
`,
      );

      // 1. Workspace root inference & JSONC + ${configDir} + cross-package resolution
      assert.equal(inferWorkspaceRoot(join(wsRoot, "packages", "app", "src")), wsRoot);
      const appSrcDir = join(wsRoot, "packages", "app", "src");
      const loader = new CrossFileTypeLoader([appSrcDir]);
      const sharedEnv = loader.loadModule(appSrcDir, "@mono/shared");
      assert.ok(sharedEnv && sharedEnv.interfaces.has("SharedItem"), "expected @mono/shared to resolve via extends");
      const localEnv = loader.loadModule(appSrcDir, "@/local");
      assert.ok(localEnv && localEnv.typeAliases.has("AppMode"), "expected @/local to resolve via ${configDir}");

      // 2. Containment blocks `../outside/*` path alias AND symlink pointing outside workspace root
      const escTargets = resolveTsConfigPathTargets(appSrcDir, "@escape/secret");
      assert.equal(escTargets.pathTargets.length, 0, "paths target escaping workspace root must be blocked");
      const symHit = resolveTsModuleFile([appSrcDir], "@/sym-escape", undefined, { allowDeclFiles: true });
      assert.equal(symHit, undefined, "symlink escaping workspace root must be blocked");
      assert.equal(isPathWithinRoot(wsRoot, join(outsideDir, "secret.ts")), false);

      // 3. Extending a tsconfig outside workspace root must be blocked
      mkdirSync(join(wsRoot, "packages", "esc-ext", "src"), { recursive: true });
      writeFileSync(
        join(wsRoot, "packages", "esc-ext", "tsconfig.json"),
        JSON.stringify({ extends: "../../../outside/outside-tsconfig.json" }),
      );
      const escExtTargets = resolveTsConfigPathTargets(join(wsRoot, "packages", "esc-ext", "src"), "@leak/secret");
      assert.equal(escExtTargets.pathTargets.length, 0, "extends escaping workspace root must be blocked");

      // 4. Diamond `extends` array (`[base1, base2]`, both -> `common`) resolves cleanly without false cycle
      writeFileSync(
        join(wsRoot, "packages", "diamond", "common.json"),
        JSON.stringify({ compilerOptions: { baseUrl: "./src" } }),
      );
      writeFileSync(
        join(wsRoot, "packages", "diamond", "base1.json"),
        JSON.stringify({ extends: "./common.json" }),
      );
      writeFileSync(
        join(wsRoot, "packages", "diamond", "base2.json"),
        JSON.stringify({ extends: "./common.json", compilerOptions: { paths: { "@dia/*": ["./*"] } } }),
      );
      writeFileSync(
        join(wsRoot, "packages", "diamond", "tsconfig.json"),
        JSON.stringify({ extends: ["./base1.json", "./base2.json"] }),
      );
      writeFileSync(join(wsRoot, "packages", "diamond", "src", "item.ts"), `export type Dia = "ok";\n`);
      const diaHit = resolveTsModuleFile([join(wsRoot, "packages", "diamond", "src")], "@dia/item");
      assert.ok(diaHit && diaHit.filePath.endsWith("item.ts"), "diamond extends array should resolve cleanly");

      // 5. True cycle (`cyc-a <-> cyc-b`) terminates safely without stack overflow
      writeFileSync(
        join(wsRoot, "packages", "cycle", "tsconfig.json"),
        JSON.stringify({ extends: "./cyc-b.json", compilerOptions: { paths: { "@cyc/*": ["./src/*"] } } }),
      );
      writeFileSync(
        join(wsRoot, "packages", "cycle", "cyc-b.json"),
        JSON.stringify({ extends: "./tsconfig.json" }),
      );
      const cycTargets = resolveTsConfigPathTargets(join(wsRoot, "packages", "cycle", "src"), "@cyc/foo");
      assert.equal(cycTargets.pathTargets.length, 1, "cyclic extends must terminate safely and keep own paths");

      // 6. Package-based `extends` via `node_modules/@mono/tsconfig` `package.json` `exports`
      //    (including wildcard specificity, null-blocked subpaths, and `${configDir}` in `include`)
      writeFileSync(
        join(wsRoot, "node_modules", "@mono", "tsconfig", "package.json"),
        JSON.stringify({
          name: "@mono/tsconfig",
          exports: {
            "./base": "./configs/base.json",
            "./*": "./configs/*.json",
            "./internal/*": null,
          },
        }),
      );
      mkdirSync(join(wsRoot, "node_modules", "@mono", "tsconfig", "configs", "internal"), { recursive: true });
      writeFileSync(
        join(wsRoot, "node_modules", "@mono", "tsconfig", "configs", "base.json"),
        JSON.stringify({
          include: ["${configDir}/src"],
          compilerOptions: { paths: { "@pkg/*": ["${configDir}/src/*"] } },
        }),
      );
      writeFileSync(
        join(wsRoot, "node_modules", "@mono", "tsconfig", "configs", "internal", "secret.json"),
        JSON.stringify({ compilerOptions: { paths: { "@blocked/*": ["${configDir}/src/*"] } } }),
      );
      writeFileSync(
        join(wsRoot, "packages", "pkg-ext", "tsconfig.json"),
        JSON.stringify({ extends: "@mono/tsconfig/base" }),
      );
      writeFileSync(join(wsRoot, "packages", "pkg-ext", "src", "mod.ts"), `export type PkgT = "yes";\n`);
      const pkgExtHit = resolveTsModuleFile([join(wsRoot, "packages", "pkg-ext", "src")], "@pkg/mod");
      assert.ok(pkgExtHit && pkgExtHit.filePath.endsWith("mod.ts"), "package-based extends with exports + ${configDir} should resolve");

      mkdirSync(join(wsRoot, "packages", "pkg-blocked", "src"), { recursive: true });
      writeFileSync(
        join(wsRoot, "packages", "pkg-blocked", "tsconfig.json"),
        JSON.stringify({ extends: "@mono/tsconfig/internal/secret" }),
      );
      const blockedTargets = resolveTsConfigPathTargets(join(wsRoot, "packages", "pkg-blocked", "src"), "@blocked/x");
      assert.equal(blockedTargets.pathTargets.length, 0, "null-blocked package exports subpath in extends must fail closed without disk fallback");

      // 7. Wave 4B #598 fix 3: null-blocked conditional exports (both key orders) & inner node_modules shadowing + malformed package.json
      mkdirSync(join(wsRoot, "node_modules", "cond-pkg"), { recursive: true });
      writeFileSync(
        join(wsRoot, "node_modules", "cond-pkg", "package.json"),
        JSON.stringify({
          name: "cond-pkg",
          exports: {
            "./default-null": { default: null, node: "./leaked.json" },
            "./node-null": { node: null, default: "./leaked.json" },
          },
        }),
      );
      writeFileSync(
        join(wsRoot, "node_modules", "cond-pkg", "leaked.json"),
        JSON.stringify({ compilerOptions: { paths: { "@condleak/*": ["${configDir}/src/*"] } } }),
      );
      mkdirSync(join(wsRoot, "packages", "pkg-cond1", "src"), { recursive: true });
      writeFileSync(join(wsRoot, "packages", "pkg-cond1", "tsconfig.json"), JSON.stringify({ extends: "cond-pkg/default-null" }));
      assert.equal(
        resolveTsConfigPathTargets(join(wsRoot, "packages", "pkg-cond1", "src"), "@condleak/x").pathTargets.length,
        0,
        "default:null must fail closed without falling through to node",
      );
      mkdirSync(join(wsRoot, "packages", "pkg-cond2", "src"), { recursive: true });
      writeFileSync(join(wsRoot, "packages", "pkg-cond2", "tsconfig.json"), JSON.stringify({ extends: "cond-pkg/node-null" }));
      assert.equal(
        resolveTsConfigPathTargets(join(wsRoot, "packages", "pkg-cond2", "src"), "@condleak/x").pathTargets.length,
        0,
        "node:null must fail closed without falling through to default",
      );

      // Inner node_modules package blocking `./internal` MUST NOT walk up to root node_modules
      mkdirSync(join(wsRoot, "node_modules", "shadow-pkg"), { recursive: true });
      writeFileSync(
        join(wsRoot, "node_modules", "shadow-pkg", "package.json"),
        JSON.stringify({ name: "shadow-pkg" }),
      );
      writeFileSync(
        join(wsRoot, "node_modules", "shadow-pkg", "internal.json"),
        JSON.stringify({ compilerOptions: { paths: { "@shadowleak/*": ["${configDir}/src/*"] } } }),
      );
      mkdirSync(join(wsRoot, "packages", "pkg-shadow", "node_modules", "shadow-pkg"), { recursive: true });
      mkdirSync(join(wsRoot, "packages", "pkg-shadow", "src"), { recursive: true });
      writeFileSync(
        join(wsRoot, "packages", "pkg-shadow", "node_modules", "shadow-pkg", "package.json"),
        JSON.stringify({ name: "shadow-pkg", exports: { "./internal": null } }),
      );
      writeFileSync(
        join(wsRoot, "packages", "pkg-shadow", "tsconfig.json"),
        JSON.stringify({ extends: "shadow-pkg/internal" }),
      );
      assert.equal(
        resolveTsConfigPathTargets(join(wsRoot, "packages", "pkg-shadow", "src"), "@shadowleak/x").pathTargets.length,
        0,
        "inner node_modules package blocking export must stop walk and never leak root node_modules",
      );

      // Malformed package.json in inner node_modules must fail closed without raw fallback or parent walk
      mkdirSync(join(wsRoot, "packages", "pkg-badpj", "node_modules", "shadow-pkg"), { recursive: true });
      mkdirSync(join(wsRoot, "packages", "pkg-badpj", "src"), { recursive: true });
      writeFileSync(join(wsRoot, "packages", "pkg-badpj", "node_modules", "shadow-pkg", "package.json"), "{ invalid json");
      writeFileSync(
        join(wsRoot, "packages", "pkg-badpj", "node_modules", "shadow-pkg", "internal.json"),
        JSON.stringify({ compilerOptions: { paths: { "@badpj/*": ["${configDir}/src/*"] } } }),
      );
      writeFileSync(join(wsRoot, "packages", "pkg-badpj", "tsconfig.json"), JSON.stringify({ extends: "shadow-pkg/internal" }));
      assert.equal(
        resolveTsConfigPathTargets(join(wsRoot, "packages", "pkg-badpj", "src"), "@badpj/x").pathTargets.length,
        0,
        "malformed inner package.json must fail closed without raw disk fallback",
      );
      assert.equal(
        resolveTsConfigPathTargets(join(wsRoot, "packages", "pkg-badpj", "src"), "@shadowleak/x").pathTargets.length,
        0,
        "malformed inner package.json must fail closed without walking up to root node_modules",
      );
    } finally {
      rmSync(outerTmp, { recursive: true, force: true });
    }
  });

  // ---- Wave 4B Item 1: Class-method & static-method diffing & override-sound congruence ----
  await test("unit: Wave 4B class/static-method extraction, external static propagation, and override-sound congruence", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-w4b-cls-"));
    try {
      // 1. Static arrow property & external static caller propagation in extractChangedCallables
      const staticBefore = `export class Util {
  static helper = (n: number): number => n + 1;
  static unrelated(n: number): number { return n * 2; }
  instMethod(n: number): number { return n + 10; }
}
export function extCaller(n: number): number { return Util.helper(n); }
`;
      const staticAfter = `export class Util {
  static helper = (n: number): number => n + 2;
  static unrelated(n: number): number { return n * 2; }
  instMethod(n: number): number { return n + 10; }
}
export function extCaller(n: number): number { return Util.helper(n); }
`;
      const staticPairs = extractChangedCallables({
        status: "M",
        beforePath: "src/util.ts",
        afterPath: "src/util.ts",
        beforeText: staticBefore,
        afterText: staticAfter,
      });
      const staticNames = staticPairs.map((p) => p.afterName ?? p.beforeName);
      assert.ok(staticNames.includes("Util__helper"), "modified static arrow property must be extracted");
      assert.ok(staticNames.includes("extCaller"), "external caller of modified static method must be transitively extracted");
      assert.equal(staticNames.includes("Util__unrelated"), false, "unrelated sibling static method must NOT be dragged in");
      assert.equal(staticNames.includes("Util__instMethod"), false, "unrelated sibling instance method must NOT be dragged in");

      // 2. Congruence: static caller of proven static helper succeeds even with unrelated unproven instance method,
      //    while a caller doing `new Util()` is still blocked!
      const congStaticBefore = `export class Svc {
  static good(n: number): number { return n + 1; }
  static caller(n: number): string { return JSON.stringify(Svc.good(n)); }
  static maker(n: number): number { return new Svc().badInst(n) + Svc.good(n); }
  badInst(n: number): number { return n + 5; }
}
`;
      const congStaticAfter = `export class Svc {
  static good(n: number): number { return 1 + n; }
  static caller(n: number): string { return JSON.stringify(Svc.good(n)); }
  static maker(n: number): number { return new Svc().badInst(n) + Svc.good(n); }
  badInst(n: number): number { return n + 6; }
}
`;
      const congStaticRes = computeCongruentUnchangedCallers(
        [{ status: "M", beforePath: "src/svc.ts", afterPath: "src/svc.ts", beforeText: congStaticBefore, afterText: congStaticAfter }],
        [
          { file: "src/svc.ts", name: "Svc__good", displayName: "Svc.good", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/svc.ts", name: "Svc__badInst", displayName: "Svc.badInst", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/svc.ts", name: "Svc__caller", displayName: "Svc.caller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/svc.ts", name: "Svc__maker", displayName: "Svc.maker", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(congStaticRes.has("src/svc.ts::Svc__caller"), true, "unchanged static caller of proven Svc.good should prove via congruence");
      assert.equal(congStaticRes.has("src/svc.ts::Svc__maker"), false, "static method calling new Svc() must remain blocked when Svc.badInst is unproven");

      // 3. Override soundness: Base.run calling `this.helper()` MUST NOT prove via congruence when
      //    same-file `Sub extends Base` overrides `helper` with an unproven/changed implementation!
      const ovBefore = `export class Base {
  helper(n: number): number { return n + 1; }
  run(n: number): string { return JSON.stringify(this.helper(n)); }
}
export class Sub extends Base {
  override helper(n: number): number { return n + 10; }
}
`;
      const ovAfter = `export class Base {
  helper(n: number): number { return 1 + n; }
  run(n: number): string { return JSON.stringify(this.helper(n)); }
}
export class Sub extends Base {
  override helper(n: number): number { return n + 99; }
}
`;
      const ovCong = computeCongruentUnchangedCallers(
        [{ status: "M", beforePath: "src/ov.ts", afterPath: "src/ov.ts", beforeText: ovBefore, afterText: ovAfter }],
        [
          { file: "src/ov.ts", name: "Base__helper", displayName: "Base.helper", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/ov.ts", name: "Sub__helper", displayName: "Sub.helper", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/ov.ts", name: "Base__run", displayName: "Base.run", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(ovCong.has("src/ov.ts::Base__run"), false, "Base.run calling overridden this.helper() MUST NOT prove when Sub.helper is unproven");

      // 4. Positive `super.helper()` propagation & congruence when Base.helper is proven and Sub has no unproven overrides
      const supBefore = `export class SuperBase {
  helper(n: number): number { return n + 1; }
}
export class SuperChild extends SuperBase {
  work(n: number): string { return JSON.stringify(super.helper(n)); }
}
`;
      const supAfter = `export class SuperBase {
  helper(n: number): number { return 1 + n; }
}
export class SuperChild extends SuperBase {
  work(n: number): string { return JSON.stringify(super.helper(n)); }
}
`;
      const supPairs = extractChangedCallables({
        status: "M",
        beforePath: "src/sup.ts",
        afterPath: "src/sup.ts",
        beforeText: supBefore,
        afterText: supAfter,
      });
      assert.ok(supPairs.some((p) => p.afterName === "SuperChild__work"), "SuperChild.work calling super.helper() must be extracted when SuperBase.helper changes");
      const supCong = computeCongruentUnchangedCallers(
        [{ status: "M", beforePath: "src/sup.ts", afterPath: "src/sup.ts", beforeText: supBefore, afterText: supAfter }],
        [
          { file: "src/sup.ts", name: "SuperBase__helper", displayName: "SuperBase.helper", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/sup.ts", name: "SuperChild__work", displayName: "SuperChild.work", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(supCong.has("src/sup.ts::SuperChild__work"), true, "unchanged SuperChild.work calling proven super.helper() should prove via congruence");

      // 5. Same-name static + instance member disambiguation & root override taint guard
      const dualBefore = `export class Dual {
  static calc(n: number): number { return n + 1; }
  static useStatic(n: number): number { return this.calc(n); }
  calc(n: number): number { return n * 2; }
  useInst(n: number): number { return this.calc(n); }
  useClassStatic(n: number): number { return Dual.calc(n); }
}
`;
      const dualAfter = `export class Dual {
  static calc(n: number): number { return n + 2; }
  static useStatic(n: number): number { return this.calc(n); }
  calc(n: number): number { return n * 2; }
  useInst(n: number): number { return this.calc(n); }
  useClassStatic(n: number): number { return Dual.calc(n); }
}
`;
      const dualPairs = extractChangedCallables({
        status: "M",
        beforePath: "src/dual.ts",
        afterPath: "src/dual.ts",
        beforeText: dualBefore,
        afterText: dualAfter,
      });
      const dualNames = dualPairs.map((p) => p.afterName ?? p.beforeName);
      assert.ok(dualNames.includes("Dual__static__calc"), "disambiguated static calc must be extracted");
      assert.ok(dualNames.includes("Dual__useStatic"), "static caller calling this.calc() must track Dual__static__calc");
      assert.ok(dualNames.includes("Dual__useClassStatic"), "instance caller calling Dual.calc() must track Dual__static__calc");
      assert.equal(dualNames.includes("Dual__useInst"), false, "instance caller calling this.calc() must NOT be dragged in by static calc");

      // Root-entry override taint: unchanged Base.wrap calling proven helper h() MUST NOT prove
      // via congruence when Sub extends Base overrides wrap() with an unproven edit.
      const rootOvBefore = `export function h(n: number): number { return n + 1; }
export class RootBase {
  wrap(n: number): number { return h(n); }
}
export class RootSub extends RootBase {
  override wrap(n: number): number { return n + 10; }
}
`;
      const rootOvAfter = `export function h(n: number): number { return 1 + n; }
export class RootBase {
  wrap(n: number): number { return h(n); }
}
export class RootSub extends RootBase {
  override wrap(n: number): number { return n + 20; }
}
`;
      const rootOvCong = computeCongruentUnchangedCallers(
        [{ status: "M", beforePath: "src/root-ov.ts", afterPath: "src/root-ov.ts", beforeText: rootOvBefore, afterText: rootOvAfter }],
        [
          { file: "src/root-ov.ts", name: "h", displayName: "h", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/root-ov.ts", name: "RootSub__wrap", displayName: "RootSub.wrap", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/root-ov.ts", name: "RootBase__wrap", displayName: "RootBase.wrap", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(rootOvCong.has("src/root-ov.ts::RootBase__wrap"), false, "unchanged RootBase.wrap MUST stay unverified when RootSub.wrap override is unproven");

      // 6. Wave 4B #598 fix 2a: Non-callable subclass field override (`Sub.v = 10 -> 99` overriding `Base.get v()`)
      //    MUST extract Base.run AND block congruence!
      const fieldOvBefore = `export class FieldBase {
  get v(): number { return 1; }
  helper(x: number): number { return x + x; }
  run(x: number): number { return this.v + this.helper(x); }
}
export class FieldSub extends FieldBase {
  v = 10;
}
`;
      const fieldOvAfter = `export class FieldBase {
  get v(): number { return 1; }
  helper(x: number): number { return x * 2; }
  run(x: number): number { return this.v + this.helper(x); }
}
export class FieldSub extends FieldBase {
  v = 99;
}
`;
      const fieldOvPairs = extractChangedCallables({
        status: "M",
        beforePath: "src/field-ov.ts",
        afterPath: "src/field-ov.ts",
        beforeText: fieldOvBefore,
        afterText: fieldOvAfter,
      });
      assert.ok(fieldOvPairs.some((p) => p.afterName === "FieldBase__run"), "FieldBase.run must be extracted when subclass field override FieldSub.v changes");
      const fieldOvCong = computeCongruentUnchangedCallers(
        [{ status: "M", beforePath: "src/field-ov.ts", afterPath: "src/field-ov.ts", beforeText: fieldOvBefore, afterText: fieldOvAfter }],
        [
          { file: "src/field-ov.ts", name: "FieldBase__helper", displayName: "FieldBase.helper", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/field-ov.ts", name: "FieldBase__run", displayName: "FieldBase.run", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(fieldOvCong.has("src/field-ov.ts::FieldBase__run"), false, "FieldBase.run MUST NOT prove via congruence when FieldSub.v field override changed");

      // 7. Wave 4B #598 fix 2b: Static subclass method calling inherited `this.foo()` MUST resolve to ancestor
      //    static `foo` (`Base__static__foo`), never confusing it with ancestor instance `Base__foo`!
      const staticInhBefore = `export class StatBase {
  static foo(x: number): number { return x + 1; }
  foo(x: number): number { return x + x; }
}
export class StatSub extends StatBase {
  static run(x: number): string { return JSON.stringify(this.foo(x)); }
}
`;
      const staticInhAfter = `export class StatBase {
  static foo(x: number): number { return x + 99; }
  foo(x: number): number { return x * 2; }
}
export class StatSub extends StatBase {
  static run(x: number): string { return JSON.stringify(this.foo(x)); }
}
`;
      const staticInhCong = computeCongruentUnchangedCallers(
        [{ status: "M", beforePath: "src/stat-inh.ts", afterPath: "src/stat-inh.ts", beforeText: staticInhBefore, afterText: staticInhAfter }],
        [
          { file: "src/stat-inh.ts", name: "StatBase__foo", displayName: "StatBase.foo", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/stat-inh.ts", name: "StatBase__static__foo", displayName: "StatBase.static.foo", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/stat-inh.ts", name: "StatSub__run", displayName: "StatSub.run", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(staticInhCong.has("src/stat-inh.ts::StatSub__run"), false, "static StatSub.run calling inherited this.foo() MUST stay unverified when StatBase.static.foo is unproven");
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  await test("e2e: hoisted const RegExp tuple & object literal tables prove pure refactors and catch swapped order", () => {
    const tmpRepo = mkdtempSync(join(tmpdir(), "reproof-diff-regexp-tables-"));
    const runGitIn = (...args) => execFileSync("git", args, { cwd: tmpRepo, encoding: "utf8" }).trim();
    try {
      runGitIn("init", "-q");
      runGitIn("config", "user.name", "Test");
      runGitIn("config", "user.email", "test@example.com");
      const srcPath = join(tmpRepo, "src", "classifier.ts");
      mkdirSync(dirname(srcPath), { recursive: true });
      writeFileSync(
        srcPath,
        `type Side = "top" | "bottom" | "unknown";
type Kind = "signal" | "mask" | "paste" | "other";

export function detectSide(name: string): Side {
  if (/^top[_-]/i.test(name)) return "top";
  if (/^bot[_-]/i.test(name)) return "bottom";
  return "unknown";
}

export function detectKind(name: string, ext: string): Kind {
  if (/^sig[_-]/i.test(name) || /\\.sig$/i.test(ext)) return "signal";
  if (/\\.msk$/i.test(ext)) return "mask";
  if (/^pst[_-]/i.test(name)) return "paste";
  return "other";
}

export function detectLabel(name: string, ext: string): string {
  if (/^foo/i.test(name) || /\\.foo$/i.test(ext)) return "foo";
  if (/^bar/i.test(name)) return "bar";
  return "other";
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "initial if ladders");
      const c1 = runGitIn("rev-parse", "HEAD");

      writeFileSync(
        srcPath,
        `type Side = "top" | "bottom" | "unknown";
type Kind = "signal" | "mask" | "paste" | "other";

const SIDE_RULES: readonly (readonly [Side, RegExp])[] = [
  ["top", /^top[_-]/i],
  ["bottom", /^bot[_-]/i],
];

const KIND_RULES: readonly (readonly [Kind, RegExp | null, RegExp | null])[] = [
  ["signal", /^sig[_-]/i, /\\.sig$/i],
  ["mask", null, /\\.msk$/i],
  ["paste", /^pst[_-]/i, null],
];

const LABEL_RULES = [
  { kind: "foo", re: /^foo/i, alt: /\\.foo$/i },
  { kind: "bar", re: /^bar/i, alt: null },
];

export function detectSide(name: string): Side {
  for (const [side, pattern] of SIDE_RULES) {
    if (pattern.test(name)) return side;
  }
  return "unknown";
}

export function detectKind(name: string, ext: string): Kind {
  for (const [kind, nameRe, extRe] of KIND_RULES) {
    if (nameRe?.test(name) || extRe?.test(ext)) return kind;
  }
  return "other";
}

export function detectLabel(name: string, ext: string): string {
  return LABEL_RULES.find((r) => r.re.test(name) || (r.alt !== null && r.alt.test(ext)))?.kind ?? "other";
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "refactor ladders to const RegExp rule tables");
      const c2 = runGitIn("rev-parse", "HEAD");

      const okRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${c1}..${c2}`, "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(okRes.status, 0, `expected exit 0 for pure RegExp table refactor, got ${okRes.status}\n${okRes.stdout}\n${okRes.stderr}`);
      const okReport = JSON.parse(okRes.stdout);
      assert.equal(okReport.counts.total, 3);
      assert.equal(okReport.counts.proven, 3);
      assert.equal(okReport.counts.semanticChange, 0);
      for (const e of okReport.entries) {
        assert.equal(e.verdict, "proven", `expected proven for ${e.name}, got ${JSON.stringify(e)}`);
        assert.equal(e.proofMethod, "lean");
        assert.equal(e.customAxioms, 0);
      }

      // Now swap two overlapping rules in SIDE_RULES -> must be caught as semantic change!
      writeFileSync(
        srcPath,
        `type Side = "top" | "bottom" | "unknown";
type Kind = "signal" | "mask" | "paste" | "other";

const SIDE_RULES: readonly (readonly [Side, RegExp])[] = [
  ["bottom", /bot/i],
  ["top", /top/i],
];

const KIND_RULES: readonly (readonly [Kind, RegExp | null, RegExp | null])[] = [
  ["signal", /^sig[_-]/i, /\\.sig$/i],
  ["mask", null, /\\.msk$/i],
  ["paste", /^pst[_-]/i, null],
];

const LABEL_RULES = [
  { kind: "foo", re: /^foo/i, alt: /\\.foo$/i },
  { kind: "bar", re: /^bar/i, alt: null },
];

export function detectSide(name: string): Side {
  for (const [side, pattern] of SIDE_RULES) {
    if (pattern.test(name)) return side;
  }
  return "unknown";
}

export function detectKind(name: string, ext: string): Kind {
  for (const [kind, nameRe, extRe] of KIND_RULES) {
    if (nameRe?.test(name) || extRe?.test(ext)) return kind;
  }
  return "other";
}

export function detectLabel(name: string, ext: string): string {
  return LABEL_RULES.find((r) => r.re.test(name) || (r.alt !== null && r.alt.test(ext)))?.kind ?? "other";
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "overlapping regex rules");
      const c3 = runGitIn("rev-parse", "HEAD");

      writeFileSync(
        srcPath,
        `type Side = "top" | "bottom" | "unknown";
type Kind = "signal" | "mask" | "paste" | "other";

const SIDE_RULES: readonly (readonly [Side, RegExp])[] = [
  ["top", /top/i],
  ["bottom", /bot/i],
];

const KIND_RULES: readonly (readonly [Kind, RegExp | null, RegExp | null])[] = [
  ["signal", /^sig[_-]/i, /\\.sig$/i],
  ["mask", null, /\\.msk$/i],
  ["paste", /^pst[_-]/i, null],
];

const LABEL_RULES = [
  { kind: "foo", re: /^foo/i, alt: /\\.foo$/i },
  { kind: "bar", re: /^bar/i, alt: null },
];

export function detectSide(name: string): Side {
  for (const [side, pattern] of SIDE_RULES) {
    if (pattern.test(name)) return side;
  }
  return "unknown";
}

export function detectKind(name: string, ext: string): Kind {
  for (const [kind, nameRe, extRe] of KIND_RULES) {
    if (nameRe?.test(name) || extRe?.test(ext)) return kind;
  }
  return "other";
}

export function detectLabel(name: string, ext: string): string {
  return LABEL_RULES.find((r) => r.re.test(name) || (r.alt !== null && r.alt.test(ext)))?.kind ?? "other";
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "swap overlapping regex rules");
      const c4 = runGitIn("rev-parse", "HEAD");

      const badRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${c3}..${c4}`, "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(badRes.status, 2, `expected exit 2 for swapped overlapping regex table order, got ${badRes.status}\n${badRes.stdout}\n${badRes.stderr}`);
      const badReport = JSON.parse(badRes.stdout);
      assert.equal(badReport.counts.semanticChange, 1);
      assert.equal(badReport.entries[0].name, "detectSide");
      assert.equal(badReport.entries[0].verdict, "semantic-change");
    } finally {
      rmSync(tmpRepo, { recursive: true, force: true });
    }
  });

  test("integration: reproof diff proves refactor and catches bug across cross-file ReturnType<typeof reducer> store state", () => {
    const tmpRepo = mkdtempSync(join(tmpdir(), "reproof-diff-returntype-"));
    const runGitIn = (...args) => {
      const r = spawnSync("git", args, { cwd: tmpRepo, encoding: "utf8" });
      if (r.status !== 0) throw new Error(`git ${args.join(" ")} failed: ${r.stderr}`);
      return r.stdout.trim();
    };
    try {
      runGitIn("init", "-q");
      runGitIn("config", "user.email", "ci@example.com");
      runGitIn("config", "user.name", "CI");

      writeFileSync(
        join(tmpRepo, "reducerTypes.ts"),
        `export type Action = { type: string };
export type StateReducer<S = any, A extends Action = Action> = (state: S | undefined, action: A) => S;
`,
      );
      writeFileSync(
        join(tmpRepo, "layoutSlice.ts"),
        `import { StateReducer } from "./reducerTypes";
export type LayoutState = { width: number; height: number; margin: number };
export const layoutReducer: StateReducer<LayoutState> = (s = { width: 0, height: 0, margin: 0 }) => s;
`,
      );
      writeFileSync(
        join(tmpRepo, "store.ts"),
        `import { layoutReducer } from "./layoutSlice";
export type RootState = { layout: ReturnType<typeof layoutReducer> };
`,
      );
      writeFileSync(
        join(tmpRepo, "selectors.ts"),
        `import { RootState } from "./store";

export function selectInnerWidth(state: RootState): number {
  const w = state.layout.width;
  const m = state.layout.margin;
  return w - m - m;
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "initial store and selector");
      const c1 = runGitIn("rev-parse", "HEAD");

      writeFileSync(
        join(tmpRepo, "selectors.ts"),
        `import { RootState } from "./store";

export function selectInnerWidth(state: RootState): number {
  return state.layout.width - 2 * state.layout.margin;
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "pure refactor on ReturnType selector");
      const c2 = runGitIn("rev-parse", "HEAD");

      const okRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${c1}..${c2}`, "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(okRes.status, 0, `expected exit 0 for pure ReturnType selector refactor, got ${okRes.status}\n${okRes.stdout}\n${okRes.stderr}`);
      const okReport = JSON.parse(okRes.stdout);
      assert.equal(okReport.counts.total, 1);
      assert.equal(okReport.counts.proven, 1);
      assert.equal(okReport.counts.semanticChange, 0);
      assert.equal(okReport.entries[0].name, "selectInnerWidth");
      assert.equal(okReport.entries[0].verdict, "proven");
      assert.equal(okReport.entries[0].proofMethod, "lean");
      assert.equal(okReport.entries[0].customAxioms, 0);

      // Semantic regression on the ReturnType-typed selector must be refuted.
      writeFileSync(
        join(tmpRepo, "selectors.ts"),
        `import { RootState } from "./store";

export function selectInnerWidth(state: RootState): number {
  return state.layout.width - state.layout.margin;
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "semantic bug on ReturnType selector");
      const c3 = runGitIn("rev-parse", "HEAD");

      const badRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${c2}..${c3}`, "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(badRes.status, 2, `expected exit 2 for ReturnType selector semantic change, got ${badRes.status}\n${badRes.stdout}\n${badRes.stderr}`);
      const badReport = JSON.parse(badRes.stdout);
      assert.equal(badReport.counts.semanticChange, 1);
      assert.equal(badReport.entries[0].name, "selectInnerWidth");
      assert.equal(badReport.entries[0].verdict, "semantic-change");
    } finally {
      rmSync(tmpRepo, { recursive: true, force: true });
    }
  });

  await test("e2e: reproof diff proves pure helper refactor inside .tsx file with JSX and catches regression", () => {
    const tmpRepo = mkdtempSync(join(tmpdir(), "reproof-diff-tsx-jsx-"));
    try {
      const runGitIn = (...args) =>
        execFileSync("git", args, { cwd: tmpRepo, encoding: "utf8" }).trim();
      runGitIn("init", "-q");
      runGitIn("config", "user.email", "ci@example.com");
      runGitIn("config", "user.name", "CI");

      writeFileSync(
        join(tmpRepo, "PanelHeader.tsx"),
        `import React from "react";

export type Alignment = "top" | "bottom" | "left" | "right";

export function resolveAlignment(pos: Alignment): string {
  if (pos === "left") return "end";
  if (pos === "right") return "start";
  return "middle";
}

export function PanelHeader({ pos, title }: { pos: Alignment; title: string }) {
  const align = resolveAlignment(pos);
  return (
    <header className="panel-header" data-align={align}>
      <span>{title}</span>
    </header>
  );
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "initial tsx panel header");
      const c1 = runGitIn("rev-parse", "HEAD");

      writeFileSync(
        join(tmpRepo, "PanelHeader.tsx"),
        `import React from "react";

export type Alignment = "top" | "bottom" | "left" | "right";

export function resolveAlignment(pos: Alignment): string {
  switch (pos) {
    case "left":
      return "end";
    case "right":
      return "start";
    default:
      return "middle";
  }
}

export function PanelHeader({ pos, title }: { pos: Alignment; title: string }) {
  const align = resolveAlignment(pos);
  return (
    <header className="panel-header" data-align={align}>
      <span>{title}</span>
    </header>
  );
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "refactor resolveAlignment to switch");
      const c2 = runGitIn("rev-parse", "HEAD");

      const okRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${c1}..${c2}`, "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(okRes.status, 0, `expected exit 0 for pure .tsx refactor, got ${okRes.status}\n${okRes.stdout}\n${okRes.stderr}`);
      const okReport = JSON.parse(okRes.stdout);
      assert.equal(okReport.counts.total, 2);
      assert.equal(okReport.counts.proven, 2);
      assert.equal(okReport.counts.semanticChange, 0);
      const okHelper = okReport.entries.find((e) => e.name === "resolveAlignment");
      assert.equal(okHelper?.verdict, "proven");
      assert.equal(okHelper?.fuzz.status, "passed");
      const okComp = okReport.entries.find((e) => e.name === "PanelHeader");
      assert.equal(okComp?.verdict, "proven");

      writeFileSync(
        join(tmpRepo, "PanelHeader.tsx"),
        `import React from "react";

export type Alignment = "top" | "bottom" | "left" | "right";

export function resolveAlignment(pos: Alignment): string {
  switch (pos) {
    case "left":
      return "start";
    case "right":
      return "start";
    default:
      return "middle";
  }
}

export function PanelHeader({ pos, title }: { pos: Alignment; title: string }) {
  const align = resolveAlignment(pos);
  return (
    <header className="panel-header" data-align={align}>
      <span>{title}</span>
    </header>
  );
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "semantic bug in resolveAlignment");
      const c3 = runGitIn("rev-parse", "HEAD");

      const badRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${c2}..${c3}`, "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(badRes.status, 2, `expected exit 2 for .tsx semantic regression, got ${badRes.status}\n${badRes.stdout}\n${badRes.stderr}`);
      const badReport = JSON.parse(badRes.stdout);
      assert.ok(badReport.counts.semanticChange >= 1);
      const badHelper = badReport.entries.find((e) => e.name === "resolveAlignment");
      assert.equal(badHelper?.verdict, "semantic-change");
    } finally {
      rmSync(tmpRepo, { recursive: true, force: true });
    }
  });

  // Coverage upgrade: finite-map optional fields + static-init Uint8Array + boolean|'literal' union
  test("diff proves pure refactors across finite-map optional fields, static-init Uint8Array, and boolean-literal union", () => {
    const tmpRepo = mkdtempSync(join(work, "cov43-"));
    try {
      const runGitIn = (...args) => {
        const res = spawnSync("git", args, { cwd: tmpRepo, encoding: "utf8" });
        if (res.status !== 0) throw new Error(`git ${args.join(" ")} failed: ${res.stderr}`);
        return res.stdout.trim();
      };
      runGitIn("init", "-q");
      runGitIn("config", "user.email", "test@example.com");
      runGitIn("config", "user.name", "Test");

      writeFileSync(
        join(tmpRepo, "tables.ts"),
        `export const REGION_MAP = Object.freeze({
  "east": { code: "e", note: "primary" },
  "west": { code: "w" },
} as const);
export type RegionKey = keyof typeof REGION_MAP;

export const TOKEN_ARITIES = { a: 7, m: 2, z: 0 };
export const TOKEN_ARITIES_BY_CODE = new Uint8Array(128);
for (const [k, v] of Object.entries(TOKEN_ARITIES)) {
  const c = k.charCodeAt(0);
  TOKEN_ARITIES_BY_CODE[c] = v;
  TOKEN_ARITIES_BY_CODE[c - 32] = v;
}

export interface ModeOpts {
  mode?: boolean | "same-origin";
}
`,
      );
      writeFileSync(
        join(tmpRepo, "logic.ts"),
        `import { REGION_MAP, TOKEN_ARITIES_BY_CODE, type RegionKey, type ModeOpts } from "./tables.ts";

export function describeRegion(k: RegionKey): string {
  const item = REGION_MAP[k];
  return item.note !== undefined ? \`\${item.code}:\${item.note}\` : \`\${item.code}:none\`;
}

export function lookupTokenArity(s: string, i: number): number {
  const n = TOKEN_ARITIES_BY_CODE[s.charCodeAt(i)];
  if (!n) return 0;
  return n;
}

export function normalizeMode(mode: ModeOpts["mode"]): true | false | "same-origin" {
  if (mode === true || mode === false || mode === "same-origin") {
    return mode;
  }
  return "same-origin";
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "initial");
      const c1 = runGitIn("rev-parse", "HEAD");

      writeFileSync(
        join(tmpRepo, "logic.ts"),
        `import { REGION_MAP, TOKEN_ARITIES_BY_CODE, type RegionKey, type ModeOpts } from "./tables.ts";

export function describeRegion(k: RegionKey): string {
  const { code, note } = REGION_MAP[k];
  return \`\${code}:\${note ?? "none"}\`;
}

export function lookupTokenArity(s: string, i: number): number {
  const n = TOKEN_ARITIES_BY_CODE[s.charCodeAt(i)];
  return n ? n : 0;
}

export function normalizeMode(mode: ModeOpts["mode"]): true | false | "same-origin" {
  if (mode !== true && mode !== false && mode !== "same-origin") {
    return "same-origin";
  }
  return mode;
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "pure refactor");
      const c2 = runGitIn("rev-parse", "HEAD");

      const okRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${c1}..${c2}`, "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(okRes.status, 0, `expected exit 0, got ${okRes.status}\n${okRes.stdout}\n${okRes.stderr}`);
      const okReport = JSON.parse(okRes.stdout);
      assert.equal(okReport.counts.total, 3);
      assert.equal(okReport.counts.proven, 3);
      assert.equal(okReport.counts.semanticChange, 0);
    } finally {
      rmSync(tmpRepo, { recursive: true, force: true });
    }
  });

  await test("unit: multi-file congruence supports exported const/enum/obj-lit, barrels, type-erasure, namespaces, private class helpers, #imports, and cross-file-only proven callees while preserving strict soundness", () => {
    const tmpDir = mkdtempSync(join(tmpdir(), "reproof-mf-cong-unit-"));
    try {
      mkdirSync(join(tmpDir, "src", "shared"), { recursive: true });

      // 1. Exported pure const, enum, const object literal + Lean-proven helper (positive)
      //    vs changed exported const SCALE = 2 -> 3 & enum referencing changed local const (negative).
      const libBefore = `const BASE = 10;
export const SCALE = 2;
export enum Mode { Fast = 1, Slow = 2 }
export enum Derived { Start = BASE }
export const Ops = {
  shift(n: number): number { return n + 1; },
  tag: "v1",
};
export function helper(n: number): number { return n * SCALE + 1; }
`;
      const libAfterClean = `const BASE = 10;
export const SCALE = 2;
export enum Mode { Fast = 1, Slow = 2 }
export enum Derived { Start = BASE }
export const Ops = {
  shift(n: number): number { return 1 + n; },
  tag: "v1",
};
export function helper(n: number): number { return 1 + n * SCALE; }
`;
      const consumerBefore = `import { SCALE, Mode, Derived, Ops, helper } from "./lib";
function localStep(n: number): number { return n + 3; }
export function runAll(n: number): string {
  return JSON.stringify([localStep(n), helper(n), SCALE, Mode.Fast, Derived.Start, Ops.shift(n)]);
}
`;
      const consumerAfter = `import { SCALE, Mode, Derived, Ops, helper } from "./lib";
function localStep(n: number): number { return 3 + n; }
export function runAll(n: number): string {
  return JSON.stringify([localStep(n), helper(n), SCALE, Mode.Fast, Derived.Start, Ops.shift(n)]);
}
`;
      const posEntries = [
        { file: "src/lib.ts", name: "helper", displayName: "helper", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: ["propext"], fuzzStatus: "passed" },
        { file: "src/lib.ts", name: "Ops__shift", displayName: "Ops.shift", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/consumer.ts", name: "localStep", displayName: "localStep", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
        { file: "src/consumer.ts", name: "runAll", displayName: "runAll", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
      ];
      const posCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/lib.ts", afterPath: "src/lib.ts", beforeText: libBefore, afterText: libAfterClean },
          { status: "M", beforePath: "src/consumer.ts", afterPath: "src/consumer.ts", beforeText: consumerBefore, afterText: consumerAfter },
        ],
        posEntries,
        tmpDir,
      );
      assert.equal(posCong.has("src/consumer.ts::runAll"), true, "unchanged caller importing unchanged const/enum/obj-lit + proven helpers must prove");

      // Negative: SCALE changed 2 -> 3 must block runAll!
      const libChangedScale = libAfterClean.replace("export const SCALE = 2;", "export const SCALE = 3;");
      const negScaleCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/lib.ts", afterPath: "src/lib.ts", beforeText: libBefore, afterText: libChangedScale },
          { status: "M", beforePath: "src/consumer.ts", afterPath: "src/consumer.ts", beforeText: consumerBefore, afterText: consumerAfter },
        ],
        posEntries,
        tmpDir,
      );
      assert.equal(negScaleCong.has("src/consumer.ts::runAll"), false, "changed exported const SCALE=2->3 MUST block congruence");

      // Negative: local BASE changed 10 -> 11 affecting `export enum Derived { Start = BASE }` must block runAll!
      const libChangedBase = libAfterClean.replace("const BASE = 10;", "const BASE = 11;");
      const negEnumCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/lib.ts", afterPath: "src/lib.ts", beforeText: libBefore, afterText: libChangedBase },
          { status: "M", beforePath: "src/consumer.ts", afterPath: "src/consumer.ts", beforeText: consumerBefore, afterText: consumerAfter },
        ],
        posEntries,
        tmpDir,
      );
      assert.equal(negEnumCong.has("src/consumer.ts::runAll"), false, "enum referencing changed local const BASE MUST block congruence");

      // 2. Barrel re-exports (`export { helper } from "./a"` AND `export * from "./a"`):
      //    Positive when proven, negative when unverified or sibling star has side effects / ambiguity.
      writeFileSync(join(tmpDir, "src", "named-barrel.ts"), `export { helper as calcHelper, SCALE } from "./lib";\n`);
      writeFileSync(join(tmpDir, "src", "star-barrel.ts"), `export * from "./lib";\n`);
      const barrelConsumerBefore = `import { calcHelper, SCALE } from "./named-barrel";
import { helper } from "./star-barrel";
export type Tag = string;
export function viaBarrels(n: number, t: Tag): string {
  return JSON.stringify([t, calcHelper(n), helper(n), SCALE]);
}
`;
      const barrelConsumerAfter = barrelConsumerBefore.replace("export type Tag = string;", "export type Tag = string | number;");
      const barrelPosCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/lib.ts", afterPath: "src/lib.ts", beforeText: libBefore, afterText: libAfterClean },
          { status: "M", beforePath: "src/bcons.ts", afterPath: "src/bcons.ts", beforeText: barrelConsumerBefore, afterText: barrelConsumerAfter },
        ],
        [
          { file: "src/lib.ts", name: "helper", displayName: "helper", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/lib.ts", name: "Ops__shift", displayName: "Ops.shift", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/bcons.ts", name: "viaBarrels", displayName: "viaBarrels", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(barrelPosCong.has("src/bcons.ts::viaBarrels"), true, "named & star barrel re-exports of proven helper + unchanged const must prove even with directProven.size === 0");

      // Negative: barrel re-export of UNVERIFIED helper must block!
      const barrelNegCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/lib.ts", afterPath: "src/lib.ts", beforeText: libBefore, afterText: libAfterClean },
          { status: "M", beforePath: "src/bcons.ts", afterPath: "src/bcons.ts", beforeText: barrelConsumerBefore, afterText: barrelConsumerAfter },
        ],
        [
          { file: "src/lib.ts", name: "helper", displayName: "helper", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/lib.ts", name: "Ops__shift", displayName: "Ops.shift", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/bcons.ts", name: "viaBarrels", displayName: "viaBarrels", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(barrelNegCong.has("src/bcons.ts::viaBarrels"), false, "barrel re-export of unverified helper MUST block congruence");

      // Negative: star barrel with sibling module adding top-level side effect must block!
      writeFileSync(join(tmpDir, "src", "multi-star.ts"), `export * from "./lib";\nexport * from "./side";\n`);
      const msBefore = `import { helper } from "./multi-star";
export type Tag = string;
export function runMs(n: number, t: Tag): string { return JSON.stringify([t, helper(n)]); }
`;
      const msAfter = msBefore.replace("export type Tag = string;", "export type Tag = string | number;");
      const msNegCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/lib.ts", afterPath: "src/lib.ts", beforeText: libBefore, afterText: libAfterClean },
          { status: "M", beforePath: "src/side.ts", afterPath: "src/side.ts", beforeText: `export const K = 1;\n`, afterText: `export const K = 1;\nconsole.log("side-effect");\n` },
          { status: "M", beforePath: "src/ms.ts", afterPath: "src/ms.ts", beforeText: msBefore, afterText: msAfter },
        ],
        [
          { file: "src/lib.ts", name: "helper", displayName: "helper", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/ms.ts", name: "runMs", displayName: "runMs", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(msNegCong.has("src/ms.ts::runMs"), false, "star barrel loading sibling module with added top-level effect MUST block congruence");

      // 3. Cross-file type/interface + type-erasure callee (positive) vs type-erasure callee calling unverified dep (negative).
      const typeModBefore = `export interface Payload { count: number; }
export function formatPayload(p: Payload): string { return JSON.stringify(p); }
`;
      const typeModAfter = `export interface Payload { count: number; note?: string; }
export function formatPayload(p: Payload): string { return JSON.stringify(p); }
`;
      const typeUserBefore = `import { Payload, formatPayload } from "./tmod";
function inc(n: number): number { return n + 1; }
export function showPayload(p: Payload): string { return formatPayload({ count: inc(p.count) }); }
`;
      const typeUserAfter = `import { Payload, formatPayload } from "./tmod";
function inc(n: number): number { return 1 + n; }
export function showPayload(p: Payload): string { return formatPayload({ count: inc(p.count) }); }
`;
      const typeCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/tmod.ts", afterPath: "src/tmod.ts", beforeText: typeModBefore, afterText: typeModAfter },
          { status: "M", beforePath: "src/tuser.ts", afterPath: "src/tuser.ts", beforeText: typeUserBefore, afterText: typeUserAfter },
        ],
        [
          { file: "src/tmod.ts", name: "formatPayload", displayName: "formatPayload", changeKind: "modified", verdict: "proven", proofMethod: "type-erasure", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/tuser.ts", name: "inc", displayName: "inc", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/tuser.ts", name: "showPayload", displayName: "showPayload", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(typeCong.has("src/tuser.ts::showPayload"), true, "cross-file interface edit + type-erasure callee must prove");

      // Negative: type-erasure callee in tmod2 calls unverified helper from depc -> MUST NOT mark safe!
      const tmod2Before = `import { badDep } from "./depc";
export interface Payload { count: number; }
export function formatPayload(p: Payload): string { return JSON.stringify(badDep(p.count)); }
`;
      const tmod2After = `import { badDep } from "./depc";
export interface Payload { count: number; note?: string; }
export function formatPayload(p: Payload): string { return JSON.stringify(badDep(p.count)); }
`;
      const tmod2NegCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/depc.ts", afterPath: "src/depc.ts", beforeText: `export function badDep(n: number): number { return n; }\n`, afterText: `export function badDep(n: number): number { return n + 99; }\n` },
          { status: "M", beforePath: "src/tmod.ts", afterPath: "src/tmod.ts", beforeText: tmod2Before, afterText: tmod2After },
          { status: "M", beforePath: "src/tuser.ts", afterPath: "src/tuser.ts", beforeText: typeUserBefore, afterText: typeUserAfter },
        ],
        [
          { file: "src/depc.ts", name: "badDep", displayName: "badDep", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/tmod.ts", name: "formatPayload", displayName: "formatPayload", changeKind: "modified", verdict: "proven", proofMethod: "type-erasure", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/tuser.ts", name: "inc", displayName: "inc", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/tuser.ts", name: "showPayload", displayName: "showPayload", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(tmod2NegCong.has("src/tuser.ts::showPayload"), false, "type-erasure callee calling unverified cross-file dep MUST block congruence");

      // 4. Namespace imports: whole-safe allows Object.keys(A); partial-safe allows A.good() while blocking A.bad() and Object.keys(A).
      const nsModBefore = `export function good(n: number): number { return n + 1; }
export function bad(n: number): number { return n + 2; }
`;
      const nsModAfterAllSafe = `export function good(n: number): number { return 1 + n; }
export function bad(n: number): number { return n + 2; }
`;
      const nsModAfterPartial = `export function good(n: number): number { return 1 + n; }
export function bad(n: number): number { return n + 99; }
`;
      const nsUserBefore = `import * as A from "./nsmod";
function step(n: number): number { return n * 2; }
export function useGood(n: number): string { return JSON.stringify(A.good(step(n))); }
export function useBad(n: number): string { return JSON.stringify(A.bad(step(n))); }
export function useWhole(n: number): string { return JSON.stringify([Object.keys(A), step(n)]); }
`;
      const nsUserAfter = nsUserBefore.replace("return n * 2;", "return n + n;");
      const nsAllSafeCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/nsmod.ts", afterPath: "src/nsmod.ts", beforeText: nsModBefore, afterText: nsModAfterAllSafe },
          { status: "M", beforePath: "src/nsuser.ts", afterPath: "src/nsuser.ts", beforeText: nsUserBefore, afterText: nsUserAfter },
        ],
        [
          { file: "src/nsmod.ts", name: "good", displayName: "good", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/nsuser.ts", name: "step", displayName: "step", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/nsuser.ts", name: "useGood", displayName: "useGood", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/nsuser.ts", name: "useBad", displayName: "useBad", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/nsuser.ts", name: "useWhole", displayName: "useWhole", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(nsAllSafeCong.has("src/nsuser.ts::useGood"), true, "all-safe namespace A.good must prove");
      assert.equal(nsAllSafeCong.has("src/nsuser.ts::useWhole"), true, "all-safe namespace Object.keys(A) must prove");

      const nsPartialCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/nsmod.ts", afterPath: "src/nsmod.ts", beforeText: nsModBefore, afterText: nsModAfterPartial },
          { status: "M", beforePath: "src/nsuser.ts", afterPath: "src/nsuser.ts", beforeText: nsUserBefore, afterText: nsUserAfter },
        ],
        [
          { file: "src/nsmod.ts", name: "good", displayName: "good", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/nsmod.ts", name: "bad", displayName: "bad", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/nsuser.ts", name: "step", displayName: "step", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/nsuser.ts", name: "useGood", displayName: "useGood", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/nsuser.ts", name: "useBad", displayName: "useBad", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/nsuser.ts", name: "useWhole", displayName: "useWhole", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(nsPartialCong.has("src/nsuser.ts::useGood"), true, "partial-safe namespace A.good() must prove");
      assert.equal(nsPartialCong.has("src/nsuser.ts::useBad"), false, "partial-safe namespace A.bad() MUST stay unverified");
      assert.equal(nsPartialCong.has("src/nsuser.ts::useWhole"), false, "partial-safe namespace Object.keys(A) MUST stay unverified");

      // 5. Exported class with newly extracted private method: clean caller proves; dynamic bracket access / subclass stays blocked.
      const clsBefore = `export class Calc {
  compute(x: number): number { return x * 2 + 1; }
}
`;
      const clsAfter = `export class Calc {
  compute(x: number): number { return this.step(x) + 1; }
  private step(x: number): number { return x * 2; }
}
`;
      const clsUserBefore = `import { Calc } from "./calc";
export type Input = number;
export function runClean(x: Input): string { return JSON.stringify(new Calc().compute(x)); }
export function runDynamic(k: string, x: Input): string { return JSON.stringify((new Calc() as any)[k](x)); }
`;
      const clsUserAfter = clsUserBefore.replace("export type Input = number;", "export type Input = number | 0;");
      const clsCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/calc.ts", afterPath: "src/calc.ts", beforeText: clsBefore, afterText: clsAfter },
          { status: "M", beforePath: "src/cuser.ts", afterPath: "src/cuser.ts", beforeText: clsUserBefore, afterText: clsUserAfter },
        ],
        [
          { file: "src/calc.ts", name: "Calc__compute", displayName: "Calc.compute", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/cuser.ts", name: "runClean", displayName: "runClean", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/cuser.ts", name: "runDynamic", displayName: "runDynamic", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(clsCong.has("src/cuser.ts::runClean"), true, "clean caller of class with newly extracted private method should prove");
      assert.equal(clsCong.has("src/cuser.ts::runDynamic"), false, "caller with dynamic bracket access on class with newly extracted private method MUST stay unverified");

      // 6. Package.json `#imports` resolved cleanly in multi-file diff (positive) vs unverified `#imports` target (negative).
      writeFileSync(
        join(tmpDir, "package.json"),
        JSON.stringify({ name: "synth-hash-imports", imports: { "#shared/*": "./src/shared/*.ts" } }, null, 2),
      );
      writeFileSync(join(tmpDir, "src", "shared", "util.ts"), `export const FACTOR = 4;\n`);
      const hashBefore = `import { FACTOR } from "#shared/util";
function core(n: number): number { return n + 1; }
export function runHash(n: number): string { return JSON.stringify(core(n) * FACTOR); }
`;
      const hashAfter = `import { FACTOR } from "#shared/util";
function core(n: number): number { return 1 + n; }
export function runHash(n: number): string { return JSON.stringify(core(n) * FACTOR); }
`;
      const hashCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/hmod.ts", afterPath: "src/hmod.ts", beforeText: hashBefore, afterText: hashAfter },
          { status: "M", beforePath: "src/unrelated.ts", afterPath: "src/unrelated.ts", beforeText: `export const U = 1;\n`, afterText: `export const U = 2;\n` },
        ],
        [
          { file: "src/hmod.ts", name: "core", displayName: "core", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/hmod.ts", name: "runHash", displayName: "runHash", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(hashCong.has("src/hmod.ts::runHash"), true, "package.json #imports pointing to unchanged local module must NOT spuriously taint in multi-file diff");

      // Negative: #imports target itself changed FACTOR = 4 -> 5 must block!
      const hashChangedCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/hmod.ts", afterPath: "src/hmod.ts", beforeText: hashBefore, afterText: hashAfter },
          { status: "M", beforePath: "src/shared/util.ts", afterPath: "src/shared/util.ts", beforeText: `export const FACTOR = 4;\n`, afterText: `export const FACTOR = 5;\n` },
        ],
        [
          { file: "src/hmod.ts", name: "core", displayName: "core", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/hmod.ts", name: "runHash", displayName: "runHash", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(hashChangedCong.has("src/hmod.ts::runHash"), false, "changed #imports target FACTOR=4->5 MUST block congruence");

      // 7. Cross-file-only proven callee (`directProven.size === 0` in caller's file) must STILL block if caller also reads a changed local const!
      const cfOnlyBefore = `import { helper } from "./lib";
const LOCAL_K = 5;
export type Tag = string;
export function goodCaller(n: number, t: Tag): string { return JSON.stringify([t, helper(n)]); }
export function badCaller(n: number, t: Tag): string { return JSON.stringify([t, helper(n) + LOCAL_K]); }
`;
      const cfOnlyAfter = `import { helper } from "./lib";
const LOCAL_K = 9;
export type Tag = string | number;
export function goodCaller(n: number, t: Tag): string { return JSON.stringify([t, helper(n)]); }
export function badCaller(n: number, t: Tag): string { return JSON.stringify([t, helper(n) + LOCAL_K]); }
`;
      const cfOnlyCong = computeCongruentUnchangedCallers(
        [
          { status: "M", beforePath: "src/lib.ts", afterPath: "src/lib.ts", beforeText: libBefore, afterText: libAfterClean },
          { status: "M", beforePath: "src/cfonly.ts", afterPath: "src/cfonly.ts", beforeText: cfOnlyBefore, afterText: cfOnlyAfter },
        ],
        [
          { file: "src/lib.ts", name: "helper", displayName: "helper", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/lib.ts", name: "Ops__shift", displayName: "Ops.shift", changeKind: "modified", verdict: "proven", proofMethod: "lean", customAxioms: 0, axioms: [], fuzzStatus: "passed" },
          { file: "src/cfonly.ts", name: "goodCaller", displayName: "goodCaller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
          { file: "src/cfonly.ts", name: "badCaller", displayName: "badCaller", changeKind: "modified", verdict: "unverified", fuzzStatus: "passed" },
        ],
        tmpDir,
      );
      assert.equal(cfOnlyCong.has("src/cfonly.ts::goodCaller"), true, "unchanged caller whose only modified runtime dep is cross-file proven helper should prove");
      assert.equal(cfOnlyCong.has("src/cfonly.ts::badCaller"), false, "unchanged caller reading changed local const LOCAL_K MUST stay unverified");
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  await test("e2e: multi-file reproof diff --strict proves cross-file unchanged callers (const, barrel, type-erasure, namespace, #imports, cross-file-only) and rejects semantic/unverified regressions", () => {
    const tmpRepo = mkdtempSync(join(tmpdir(), "reproof-mf-strict-e2e-"));
    const runGitIn = (...args) => {
      const r = spawnSync("git", args, { cwd: tmpRepo, encoding: "utf8" });
      if (r.status !== 0) throw new Error(`git ${args.join(" ")} failed: ${r.stderr}`);
      return r.stdout.trim();
    };
    const writeFileRel = (rel, content) => {
      const p = join(tmpRepo, rel);
      mkdirSync(dirname(p), { recursive: true });
      writeFileSync(p, content);
    };
    try {
      runGitIn("init", "-q");
      runGitIn("config", "user.email", "test@example.com");
      runGitIn("config", "user.name", "Test");

      writeFileRel(
        "package.json",
        JSON.stringify({ name: "synth-mf-strict", imports: { "#cfg/*": "./src/cfg/*.ts" } }, null, 2),
      );
      writeFileRel("src/cfg/constants.ts", `export const OFFSET = 7;\n`);
      writeFileRel(
        "src/math-core.ts",
        `export const SCALE = 3;
export enum Unit { Px = 1, Pt = 2 }
export interface MetricInput { value: number; }
export function doubleAdd(n: number): number {
  return n * SCALE + 1;
}
export function describeInput(inp: MetricInput): string {
  return JSON.stringify(inp);
}
`,
      );
      writeFileRel("src/barrel.ts", `export * from "./math-core";\n`);
      writeFileRel(
        "src/named-barrel.ts",
        `export { doubleAdd as calcDouble, SCALE } from "./math-core";\n`,
      );
      writeFileRel(
        "src/consumer.ts",
        `import { OFFSET } from "#cfg/constants";
import * as Core from "./math-core";
import { SCALE, Unit, MetricInput, describeInput } from "./barrel";
import { calcDouble } from "./named-barrel";

function localAdjust(n: number): number {
  return n + 2;
}

export function renderSummary(inp: MetricInput): string {
  const a = localAdjust(inp.value);
  const b = calcDouble(a) + Core.doubleAdd(a) + SCALE + Unit.Px + OFFSET;
  return JSON.stringify({ b, desc: describeInput(inp) });
}
`,
      );
      writeFileRel(
        "src/cross-only.ts",
        `import { doubleAdd } from "./barrel";
export type Tag = string;
export function renderCrossOnly(n: number, tag: Tag): string {
  return JSON.stringify({ tag, v: doubleAdd(n) });
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "base multi-file");
      const baseRef = runGitIn("rev-parse", "HEAD");

      // Positive multi-file pure refactor:
      // - src/math-core.ts edits interface MetricInput + refactors doubleAdd (Lean-proven) while keeping SCALE/Unit unchanged
      // - src/consumer.ts refactors localAdjust (Lean-proven); unchanged renderSummary uses #imports, namespace, barrel, const, enum, type-erasure callee
      // - src/cross-only.ts edits type Tag + keeps unchanged renderCrossOnly calling cross-file proven doubleAdd (directProven.size === 0 in cross-only.ts)
      writeFileRel(
        "src/math-core.ts",
        `export const SCALE = 3;
export enum Unit { Px = 1, Pt = 2 }
export interface MetricInput { value: number; label?: string; }
export function doubleAdd(n: number): number {
  return 1 + SCALE * n;
}
export function describeInput(inp: MetricInput): string {
  return JSON.stringify(inp);
}
`,
      );
      writeFileRel(
        "src/consumer.ts",
        `import { OFFSET } from "#cfg/constants";
import * as Core from "./math-core";
import { SCALE, Unit, MetricInput, describeInput } from "./barrel";
import { calcDouble } from "./named-barrel";

function localAdjust(n: number): number {
  return 2 + n;
}

export function renderSummary(inp: MetricInput): string {
  const a = localAdjust(inp.value);
  const b = calcDouble(a) + Core.doubleAdd(a) + SCALE + Unit.Px + OFFSET;
  return JSON.stringify({ b, desc: describeInput(inp) });
}
`,
      );
      writeFileRel(
        "src/cross-only.ts",
        `import { doubleAdd } from "./barrel";
export type Tag = string | number;
export function renderCrossOnly(n: number, tag: Tag): string {
  return JSON.stringify({ tag, v: doubleAdd(n) });
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "pure multi-file refactor");
      const cleanRef = runGitIn("rev-parse", "HEAD");

      const okRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${baseRef}..${cleanRef}`, "--strict", "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(okRes.status, 0, `expected exit 0 under --strict for multi-file pure refactor, got ${okRes.status}\n${okRes.stdout}\n${okRes.stderr}`);
      const okReport = JSON.parse(okRes.stdout);
      assert.equal(okReport.counts.semanticChange, 0);
      assert.equal(okReport.counts.unverified, 0);
      assert.ok(okReport.counts.proven >= 4, `expected >= 4 proven entries, got ${JSON.stringify(okReport.counts)}`);
      const renderEntry = okReport.entries.find((e) => e.file === "src/consumer.ts" && e.name === "renderSummary");
      assert.equal(renderEntry?.verdict, "proven", `expected renderSummary proven, got ${JSON.stringify(renderEntry)}`);

      // Negative 1: exported const SCALE changed (3 -> 4) -> MUST fail under --strict (exit != 0)!
      writeFileRel(
        "src/math-core.ts",
        `export const SCALE = 4;
export enum Unit { Px = 1, Pt = 2 }
export interface MetricInput { value: number; label?: string; }
export function doubleAdd(n: number): number {
  return 1 + SCALE * n;
}
export function describeInput(inp: MetricInput): string {
  return JSON.stringify(inp);
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "changed exported const SCALE");
      const badConstRef = runGitIn("rev-parse", "HEAD");

      const badConstRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${baseRef}..${badConstRef}`, "--strict", "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.notEqual(badConstRes.status, 0, `expected non-zero exit when exported const SCALE changed, got 0\n${badConstRes.stdout}`);
      const badConstReport = JSON.parse(badConstRes.stdout);
      const badRender = badConstReport.entries.find((e) => e.file === "src/consumer.ts" && e.name === "renderSummary");
      assert.notEqual(badRender?.verdict, "proven", `renderSummary MUST NOT be proven when SCALE changed: ${JSON.stringify(badRender)}`);

      // Negative 2: unverified helper change through barrel & namespace -> MUST stay unverified under --strict (exit 3)!
      writeFileRel(
        "src/math-core.ts",
        `export const SCALE = 3;
export enum Unit { Px = 1, Pt = 2 }
export interface MetricInput { value: number; label?: string; }
export function doubleAdd(n: number): number {
  const m = new Map<number, number>();
  m.set(0, 1 + SCALE * n);
  return m.get(0) ?? 0;
}
export function describeInput(inp: MetricInput): string {
  return JSON.stringify(inp);
}
`,
      );
      runGitIn("add", "-A");
      runGitIn("commit", "-q", "-m", "unverified doubleAdd change");
      const unvRef = runGitIn("rev-parse", "HEAD");

      const unvRes = spawnSync("node", [cli, "diff", "--cwd", tmpRepo, `${baseRef}..${unvRef}`, "--strict", "--json"], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 5 * 60 * 1000,
      });
      assert.equal(unvRes.status, 3, `expected exit 3 under --strict for unverified barrel/namespace callee, got ${unvRes.status}\n${unvRes.stdout}\n${unvRes.stderr}`);
      const unvReport = JSON.parse(unvRes.stdout);
      const unvRender = unvReport.entries.find((e) => e.file === "src/consumer.ts" && e.name === "renderSummary");
      assert.equal(unvRender?.verdict, "unverified", `renderSummary MUST stay unverified when doubleAdd is unverified: ${JSON.stringify(unvRender)}`);
    } finally {
      rmSync(tmpRepo, { recursive: true, force: true });
    }
  });
} finally {
  rmSync(work, { recursive: true, force: true });
}

console.log(`\nDiff assurance checks: ${passed} passed, ${failed} failed.`);
process.exit(failed === 0 ? 0 : 1);
