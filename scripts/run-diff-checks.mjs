// Unit and end-to-end integration tests for `reproof diff` (git-diff assurance mode).
// All fixtures are synthetic (zero real PII or external proprietary code).
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { collectUnverifiedDiagnostics } from "../dist/diagnostics.js";
import { extractChangedCallables } from "../dist/diff-extract.js";
import { fuzzSourcePair } from "../dist/fuzz.js";
import { loadLibraryExports } from "../dist/libload.js";
import { parseLeanAxioms } from "../dist/proof.js";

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

  await test("e2e: working tree diff vs HEAD flags renamed, added, and removed exports as semantic-change", () => {
    const res = runDiff(["--json"]);
    assert.equal(res.status, 2, `expected exit 2, got ${res.status}\n${res.stdout}\n${res.stderr}`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.head, "WORKTREE");
    const byKind = new Map(report.entries.map((e) => [e.changeKind, e]));
    assert.ok(byKind.has("renamed"), `expected renamed in ${JSON.stringify(report.entries)}`);
    assert.ok(byKind.has("added"), `expected added in ${JSON.stringify(report.entries)}`);
    assert.ok(byKind.has("removed"), `expected removed in ${JSON.stringify(report.entries)}`);
    for (const e of report.entries) {
      assert.equal(e.verdict, "semantic-change");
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
} finally {
  rmSync(work, { recursive: true, force: true });
}

console.log(`\nDiff assurance checks: ${passed} passed, ${failed} failed.`);
process.exit(failed === 0 ? 0 : 1);
