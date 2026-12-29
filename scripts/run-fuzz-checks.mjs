// Integration tests for `reproof fuzz` (adversarial JS differential checker).
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const repoRoot = join(dirname(fileURLToPath(import.meta.url)), "..");
const cli = join(repoRoot, "dist", "cli.js");
const tmp = mkdtempSync(join(tmpdir(), "reproof-fuzz-test-"));

let failures = 0;

function check(name, beforeCode, afterCode, entry, expectExit, expectSubstr) {
  const b = join(tmp, `${name}_before.ts`);
  const a = join(tmp, `${name}_after.ts`);
  writeFileSync(b, beforeCode);
  writeFileSync(a, afterCode);
  const res = spawnSync("node", [cli, "fuzz", b, a, "--entry", entry, "--timeout-ms", "150"], {
    cwd: repoRoot,
    encoding: "utf8",
  });
  const out = `${res.stdout ?? ""}${res.stderr ?? ""}`;
  const ok = res.status === expectExit && (!expectSubstr || out.includes(expectSubstr));
  if (ok) {
    console.log(`PASS (${name}) — exit ${res.status}, expected ${expectExit}`);
  } else {
    failures += 1;
    console.log(`FAIL (${name}) — exit ${res.status}, expected ${expectExit}\n${out}`);
  }
}

try {
  // 1. Clean refactor passes
  check(
    "clean-add-refactor",
    `export function dbl(x: number): number { return x + x; }`,
    `export function dbl(x: number): number { return x * 2; }`,
    "dbl",
    0,
  );

  // 2. Catches Symbol.isConcatSpreadable = undefined bug
  check(
    "isConcatSpreadable-undefined",
    `export const mapCat = <T, G>(f: (x: T) => G) => (xs: T[]): unknown[] => {
      const m: unknown[] = []; for (const x of xs) m.push(f(x));
      return m.reduce((a: unknown[], b: unknown) => a.concat(b), []);
    };`,
    `const sp = (b: unknown): boolean => {
      if (b === null || (typeof b !== "object" && typeof b !== "function")) return false;
      if (!(Symbol.isConcatSpreadable in b)) return Array.isArray(b);
      return !!(b as Record<symbol, unknown>)[Symbol.isConcatSpreadable];
    };
    export const mapCat = <T, G>(f: (x: T) => G) => (xs: T[]): unknown[] => {
      const m: unknown[] = []; for (const x of xs) m.push(f(x));
      const r: unknown[] = [];
      for (const c of m) {
        if (!sp(c)) { r.push(c); continue; }
        const len = Math.max(0, Math.floor((c as { length: number }).length) || 0);
        for (let i = 0; i < len; i++) { if (i in (c as object)) r.push((c as Record<number, unknown>)[i]); else r.length += 1; }
      }
      return r;
    };`,
    "mapCat",
    2,
    "spreadable=undefined",
  );

  // 3. Catches infinite loop on length: Infinity via vm timeout
  check(
    "infinite-spreadable-timeout",
    `export const mapCat = <T, G>(f: (x: T) => G) => (xs: T[]): unknown[] => {
      const m: unknown[] = []; for (const x of xs) m.push(f(x));
      return m.reduce((a: unknown[], b: unknown) => a.concat(b), []);
    };`,
    `const sp = (b: unknown): boolean => {
      if (b === null || (typeof b !== "object" && typeof b !== "function")) return false;
      const v = (b as Record<symbol, unknown>)[Symbol.isConcatSpreadable];
      return v !== undefined ? Boolean(v) : Array.isArray(b);
    };
    export const mapCat = <T, G>(f: (x: T) => G) => (xs: T[]): unknown[] => {
      const m: unknown[] = []; for (const x of xs) m.push(f(x));
      const r: unknown[] = [];
      for (const c of m) {
        if (!sp(c)) { r.push(c); continue; }
        const len = Math.max(0, Math.floor((c as { length: number }).length) || 0);
        for (let i = 0; i < len; i++) { if (i in (c as object)) r.push((c as Record<number, unknown>)[i]); else r.length += 1; }
      }
      return r;
    };`,
    "mapCat",
    2,
    "TIMEOUT",
  );

  // 4. Catches IEEE-754 float drift in range(-9.9, -3.9)
  check(
    "range-float-drift",
    `export function range(s: number, e: number): number[] {
      const r: number[] = []; for (let i = s; i < e; i++) r.push(i); return r;
    }`,
    `export function range(s: number, e: number): number[] {
      const c = e > s ? Math.ceil(e - s) : 0;
      const r = new Array(c); for (let i = 0; i < c; i++) r[i] = s + i; return r;
    }`,
    "range",
    2,
    "-9.9",
  );

  // 5. Catches sync-vs-async return mismatch
  check(
    "sync-vs-async-mismatch",
    `export const apply = (f: (x: number) => unknown) => (xs: number[]) => xs.map(f);`,
    `export const apply = (f: (x: number) => unknown) => async (xs: number[]) => xs.map(f);`,
    "apply",
    2,
  );

  // 6. Catches charCodeAt out-of-bounds NaN vs -1 sentinel bug
  check(
    "charcodeat-oob-nan-vs-neg-one",
    `export function isAtEnd(s: string, i: number): boolean { return Number.isNaN(s.charCodeAt(i)); }`,
    `export function isAtEnd(s: string, i: number): boolean { return s.charCodeAt(i) === -1; }`,
    "isAtEnd",
    2,
  );

  // 7. Catches string indexing out-of-bounds undefined vs empty string bug
  check(
    "string-index-oob-undefined-vs-empty",
    `export function isMissingChar(s: string, i: number): boolean { return s[i] === undefined; }`,
    `export function isMissingChar(s: string, i: number): boolean { return s[i] === ""; }`,
    "isMissingChar",
    2,
  );

  // 8. Catches bare Option truthiness vs null-check mismatch on falsy string ""
  check(
    "option-string-truthiness-vs-null-check",
    `export function pick(s: string | null): string { return s ? s : "fallback"; }`,
    `export function pick(s: string | null): string { return s !== null ? s : "fallback"; }`,
    "pick",
    2,
  );

  // 9. Clean switch-to-find lookup-table refactor passes fuzz
  check(
    "switch-to-find-lookup-table",
    `export function label(k: string): string { switch (k) { case "a": return "A"; case "b": return "B"; default: return "other"; } }`,
    `const TBL: [string, string][] = [["a", "A"], ["b", "B"]]; export function label(k: string): string { return TBL.find((r) => r[0] === k)?.[1] ?? "other"; }`,
    "label",
    0,
  );
  // 10. Catches Object.prototype key leak in `key in plainObj` on unrestricted string
  check(
    "in-operator-prototype-key-leak",
    `export function lookupLabel(key: string): string { return key === "a" ? "alpha" : "other"; }`,
    `const TABLE: Record<string, string> = { a: "alpha" };
    export function lookupLabel(key: string): string { return key in TABLE ? TABLE[key] : "other"; }`,
    "lookupLabel",
    2,
    "toString",
  );

  // 11. Null-prototype dictionary `in` refactor passes even on Object.prototype keys
  check(
    "in-operator-null-proto-sound",
    `export function lookupLabel(key: string): string { return key === "a" ? "" : "other"; }`,
    `const TABLE: Record<string, string> = Object.assign(Object.create(null), { a: "" });
    export function lookupLabel(key: string): string { return key in TABLE ? TABLE[key] : "other"; }`,
    "lookupLabel",
    0,
  );

  // 12. Non-tuple split array destructuring + ...rest matches indexed/slice
  check(
    "split-array-destructuring-rest",
    `export function parseRecord(raw: string): [string, string[]] {
      const parts = raw.split(",");
      return [parts[0] + ":" + parts[1], parts.slice(2)];
    }`,
    `export function parseRecord(raw: string): [string, string[]] {
      const [first, second, ...rest] = raw.split(",");
      return [first + ":" + second, rest];
    }`,
    "parseRecord",
    0,
  );

  // 13. Catches swallowed throw regression in fuzz
  check(
    "swallowed-throw-vs-propagate",
    `export function checkPos(n: number): number { if (n <= 0) throw new RangeError("bad"); return n * 2; }`,
    `export function checkPos(n: number): number { try { if (n <= 0) throw new RangeError("bad"); return n * 2; } catch { return 0; } }`,
    "checkPos",
    2,
  );

  // 14. Bounded while -> for + break refactor passes fuzz (incl. NaN / untyped caller probes)
  check(
    "bounded-while-to-for-break",
    `export function sumPrefix(xs: number[], limit: number): number {
      let i = 0; let total = 0;
      while (i < limit && (xs[i] ?? 0) > 0) { total += xs[i] ?? 0; i++; }
      return total;
    }`,
    `export function sumPrefix(xs: number[], limit: number): number {
      let total = 0;
      for (let i = 0; i < limit; i++) { const v = xs[i] ?? 0; if (!(v > 0)) break; total += v; }
      return total;
    }`,
    "sumPrefix",
    0,
  );

  // 15. Catches off-by-one > vs >= in decrementing loop with break
  check(
    "decrementing-loop-break-off-by-one",
    `export function lastPositive(xs: number[]): number {
      let found = -1;
      for (let i = xs.length - 1; i >= 0; i--) { if (xs[i] > 0) { found = i; break; } }
      return found;
    }`,
    `export function lastPositive(xs: number[]): number {
      let found = -1;
      for (let i = xs.length - 1; i > 0; i--) { if (xs[i] > 0) { found = i; break; } }
      return found;
    }`,
    "lastPositive",
    2,
  );

  // 16. Files importing Node built-ins (`node:util`, `node:path`, bare `path`) load cleanly in fuzzer
  check(
    "node-builtin-imports-pass",
    `import { format } from "node:util";
    import path from "node:path";
    import { join } from "path";
    export const unusedFmt = (s: string) => format("%s:%s", path.basename(s), join("a", s));
    export function computeMargin(total: number, used: number): [number, number] {
      const left = Math.floor((total - used) / 2);
      const right = (total - used) - left;
      return [left, right];
    }`,
    `import { format } from "node:util";
    import path from "node:path";
    import { join } from "path";
    export const unusedFmt = (s: string) => format("%s:%s", path.basename(s), join("a", s));
    export function computeMargin(total: number, used: number): [number, number] {
      const free = total - used;
      const left = Math.floor(free / 2);
      return [left, free - left];
    }`,
    "computeMargin",
    0,
  );

  // 17. Files importing Node built-ins still catch real discrepancies in fuzzer
  check(
    "node-builtin-imports-catch-bug",
    `import { format } from "node:util";
    export function tagValue(n: number): string { return format("v=%d", n); }`,
    `import { format } from "node:util";
    export function tagValue(n: number): string { return format("v=%d", n + 1); }`,
    "tagValue",
    2,
  );

  // 18. Relative TS ESM `.js` specifier resolves sibling `.ts` file cleanly in fuzzer
  writeFileSync(join(tmp, "scale_helper.ts"), `export const SCALE = 3;\n`);
  check(
    "esm-js-specifier-to-ts-sibling",
    `import { SCALE } from "./scale_helper.js";
    export function scaled(x: number): number { return x * SCALE + 1; }`,
    `import { SCALE } from "./scale_helper.js";
    export function scaled(x: number): number { return 1 + SCALE * x; }`,
    "scaled",
    0,
  );

  // 19. Hygienic class field desugaring: param/local shadowing a field passes fuzz without SyntaxError
  check(
    "class-field-shadowing-hygiene-pass",
    `export class Tracker {
      private runId = 0;
      bump(next: number): void { const runId = next + 1; this.runId = runId; }
      isCurrent(runId: number): boolean { return this.runId === runId; }
    }`,
    `export class Tracker {
      private runId = 0;
      bump(next: number): void { const runId = next + 1; this.runId = runId; }
      isCurrent(runId: number): boolean { return runId === this.runId; }
    }`,
    "Tracker__isCurrent",
    0,
  );

  // 20. Hygienic class field desugaring: dropping `this.` on shadowed param is caught by fuzz
  check(
    "class-field-shadowing-hygiene-catch-bug",
    `export class Tracker {
      private runId = 0;
      bump(next: number): void { this.runId = next; }
      isCurrent(runId: number): boolean { return this.runId === runId; }
    }`,
    `export class Tracker {
      private runId = 0;
      bump(next: number): void { this.runId = next; }
      isCurrent(runId: number): boolean { return runId === runId; }
    }`,
    "Tracker__isCurrent",
    2,
  );

  // 21. ESM `import.meta.url` inside TS files runs cleanly in CJS vm sandbox
  check(
    "import-meta-url-in-ts-module",
    `import { createRequire } from "node:module";
    export const hasUrl = typeof import.meta.url === "string" && import.meta.url.startsWith("file://");
    export const req = createRequire(import.meta.url);
    export function addTwo(x: number): number { return x + 2; }`,
    `import { createRequire } from "node:module";
    export const hasUrl = typeof import.meta.url === "string" && import.meta.url.startsWith("file://");
    export const req = createRequire(import.meta.url);
    export function addTwo(x: number): number { return 2 + x; }`,
    "addTwo",
    0,
  );

  // 22. Returned closure refactored to delegate to a helper (different .toString()) passes behavioral probing
  check(
    "returned-closure-refactored-equivalent-pass",
    `export function makeOffset(k: number) {
      return (x: number) => x + k;
    }`,
    `function createAdder(delta: number) {
      return (n: number) => {
        const result = n + delta;
        return result;
      };
    }
    export function makeOffset(k: number) {
      return createAdder(k);
    }`,
    "makeOffset",
    0,
  );

  // 23. Returned closure with genuinely divergent output is caught by behavioral probing
  check(
    "returned-closure-divergent-catch-bug",
    `export function makeOffset(k: number) {
      return (x: number) => x + k;
    }`,
    `export function makeOffset(k: number) {
      return (x: number) => x + k + 1;
    }`,
    "makeOffset",
    2,
  );

  // 24. Returned decorator closure refactored (same return + same mutation) passes probing
  check(
    "returned-decorator-refactored-equivalent-pass",
    `export function attachTag(tag: string) {
      return (target: Record<string, unknown>, key: string, desc: { value: unknown; tag?: string }) => {
        target[key] = tag;
        desc.tag = tag;
        return desc;
      };
    }`,
    `function buildDecorator(label: string) {
      return (obj: Record<string, unknown>, prop: string, d: { value: unknown; tag?: string }) => {
        d.tag = label;
        obj[prop] = label;
        return d;
      };
    }
    export function attachTag(tag: string) {
      return buildDecorator(tag);
    }`,
    "attachTag",
    0,
  );

  // 25. Returned decorator closure with divergent argument mutation is caught by behavioral probing
  check(
    "returned-decorator-mutation-divergent-catch-bug",
    `export function attachTag(tag: string) {
      return (target: Record<string, unknown>, key: string, desc: { value: unknown; tag?: string }) => {
        target[key] = tag;
        return desc;
      };
    }`,
    `export function attachTag(tag: string) {
      return (target: Record<string, unknown>, key: string, desc: { value: unknown; tag?: string }) => {
        target[key] = tag + "!";
        return desc;
      };
    }`,
    "attachTag",
    2,
    "mutated args",
  );

  // 26. Isolated `class extends` method refactored to relative helper passes fuzz
  writeFileSync(
    join(tmp, "ready_guard.ts"),
    `export const NOT_READY = "not ready";
export function assertReady<T>(v: T | null | undefined, msg: string): T {
  if (!v) throw new Error(msg);
  return v;
}
`,
  );
  check(
    "isolated-class-extends-unwrap-pass",
    `abstract class BaseConn { abstract unwrap<T>(): T; }
    export class SubConn extends BaseConn {
      private client: any = null;
      public unwrap<T>(): T {
        if (!this.client) throw new Error("not ready");
        return this.client as T;
      }
    }`,
    `import { assertReady, NOT_READY } from "./ready_guard.js";
    abstract class BaseConn { abstract unwrap<T>(): T; }
    export class SubConn extends BaseConn {
      private client: any = null;
      public unwrap<T>(): T {
        return assertReady(this.client, NOT_READY);
      }
    }`,
    "SubConn__unwrap",
    0,
  );

  // 27. Isolated `class extends` method dropping null guard is caught by fuzz
  check(
    "isolated-class-extends-unwrap-catch-bug",
    `abstract class BaseConn { abstract unwrap<T>(): T; }
    export class SubConn extends BaseConn {
      private client: any = null;
      public unwrap<T>(): T {
        if (!this.client) throw new Error("not ready");
        return this.client as T;
      }
    }`,
    `abstract class BaseConn { abstract unwrap<T>(): T; }
    export class SubConn extends BaseConn {
      private client: any = null;
      public unwrap<T>(): T {
        return this.client as T;
      }
    }`,
    "SubConn__unwrap",
    2,
  );

  // 28. `tsconfig.json` `paths` alias (`@shared/*`) resolves cleanly in VM fuzzer
  mkdirSync(join(tmp, "shared"), { recursive: true });
  writeFileSync(
    join(tmp, "tsconfig.json"),
    JSON.stringify({ compilerOptions: { baseUrl: ".", paths: { "@shared/*": ["./shared/*"] } } }),
  );
  writeFileSync(
    join(tmp, "shared", "math.ts"),
    `export function clampPositive(n: number): number { return n < 0 ? 0 : n; }\n`,
  );
  check(
    "tsconfig-paths-alias-pass",
    `export function floorZero(n: number): number { return n < 0 ? 0 : n; }`,
    `import { clampPositive } from "@shared/math";
    export function floorZero(n: number): number { return clampPositive(n); }`,
    "floorZero",
    0,
  );

  // 29. Behavioral regression via `@shared/*` alias is caught by VM fuzzer
  check(
    "tsconfig-paths-alias-catch-bug",
    `export function floorZero(n: number): number { return n < 0 ? 0 : n; }`,
    `import { clampPositive } from "@shared/math";
    export function floorZero(n: number): number { return clampPositive(n) + 1; }`,
    "floorZero",
    2,
  );

  // 30. Stateful class internal field layout rename must NOT produce a false-positive fuzz discrepancy (exit 2)
  check(
    "stateful-class-field-layout-change-no-false-discrepancy",
    `export class WorkerState {
      private count: number = 0;
      private seenMap: Record<string, boolean> = {};
      public step(n: number): number { this.count = this.count + n; return this.count; }
    }`,
    `export class WorkerState {
      private count: number = 0;
      private dedupStore: Record<string, boolean> = {};
      public step(n: number): number { this.count = this.count + n; return this.count; }
    }`,
    "WorkerState__step",
    1,
  );

  // 31. Cross-file inherited base-class field & helper method refactor passes fuzz
  writeFileSync(
    join(tmp, "base_tracker.ts"),
    `export abstract class BaseTracker<E = unknown> {
  protected baseOffset: number = 10;
  protected bumpBase(x: number): number { return x + this.baseOffset; }
}
`,
  );
  check(
    "cross-file-inherited-base-member-pass",
    `import { BaseTracker } from "./base_tracker.js";
    export class StepTracker extends BaseTracker<string> {
      private bonus: number = 2;
      public total(x: number): number { return this.bumpBase(x) + this.bonus; }
    }`,
    `import { BaseTracker } from "./base_tracker.js";
    export class StepTracker extends BaseTracker<string> {
      private bonus: number = 2;
      public total(x: number): number { return x + this.baseOffset + this.bonus; }
    }`,
    "StepTracker__total",
    0,
  );

  // 32. Cross-file inherited base-class bug is caught by fuzz
  check(
    "cross-file-inherited-base-member-catch-bug",
    `import { BaseTracker } from "./base_tracker.js";
    export class StepTracker extends BaseTracker<string> {
      private bonus: number = 2;
      public total(x: number): number { return this.bumpBase(x) + this.bonus; }
    }`,
    `import { BaseTracker } from "./base_tracker.js";
    export class StepTracker extends BaseTracker<string> {
      private bonus: number = 2;
      public total(x: number): number { return x + this.baseOffset - this.bonus; }
    }`,
    "StepTracker__total",
    2,
  );

  // 33. Async stateful mutating method `return helperPromise(...)` awaits returned rejection cleanly (no false discrepancy)
  writeFileSync(
    join(tmp, "async_runner.ts"),
    `export async function runStream(src: any, onDone: () => void): Promise<void> {
  for await (const _x of src.items()) {}
  onDone();
}
`,
  );
  check(
    "async-stateful-return-promise-rejection-pass",
    `export class AsyncWorker {
      private active: boolean = true;
      public async process(src: any) {
        for await (const _x of src.items()) {}
        this.active = false;
      }
    }`,
    `import { runStream } from "./async_runner.js";
    export class AsyncWorker {
      private active: boolean = true;
      public async process(src: any) {
        return runStream(src, () => { this.active = false; });
      }
    }`,
    "AsyncWorker__process",
    0,
  );
} finally {
  rmSync(tmp, { recursive: true, force: true });
}

console.log(failures === 0 ? "\nAll fuzz checks passed." : `\n${failures} fuzz check(s) FAILED.`);
process.exit(failures === 0 ? 0 : 1);
