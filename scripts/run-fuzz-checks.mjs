// Integration tests for `reproof fuzz` (adversarial JS differential checker).
import { existsSync, mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { LibraryLoadError, loadLibraryExports, resolvePackageImports } from "../dist/libload.js";

const repoRoot = join(dirname(fileURLToPath(import.meta.url)), "..");
const cli = join(repoRoot, "dist", "cli.js");
const tmp = mkdtempSync(join(tmpdir(), "reproof-fuzz-test-"));

let failures = 0;

function check(name, beforeCode, afterCode, entry, expectExit, expectSubstr, ext = ".ts") {
  const b = join(tmp, `${name}_before${ext}`);
  const a = join(tmp, `${name}_after${ext}`);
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

  // 30. Stateful class unrelated internal field rename passes via transitive `__self` projection
  check(
    "stateful-class-untouched-field-layout-change-pass",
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
    0,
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

  // 34. Cross-file base value & type import propagation (re-resolved relative specifiers) + timer globals + hygiene
  mkdirSync(join(tmp, "pkg", "base"), { recursive: true });
  mkdirSync(join(tmp, "pkg", "sub"), { recursive: true });
  writeFileSync(
    join(tmp, "pkg", "util.ts"),
    `export interface ScaleCfg { factor: number; }
export function scaleValue(n: number, factor: number): number { return n * factor; }
`,
  );
  writeFileSync(
    join(tmp, "pkg", "base", "base_svc.ts"),
    `import { scaleValue, type ScaleCfg } from "../util.js";
export abstract class BaseSvc {
  protected cfg: ScaleCfg = { factor: 2 };
  protected applyScale(n: number): number {
    const t = setTimeout(() => {}, 1000);
    clearTimeout(t);
    return scaleValue(n, this.cfg.factor);
  }
}
`,
  );
  // Subclass defines a local `scaleValue` shadowing the base file's import — hygienic alias MUST prevent capture!
  {
    const subBefore = join(tmp, "pkg", "sub", "child_before.ts");
    const subAfter = join(tmp, "pkg", "sub", "child_after.ts");
    writeFileSync(
      subBefore,
      `import { BaseSvc } from "../base/base_svc.js";
const scaleValue = (_n: number, _f: number): number => -999;
export class ChildSvc extends BaseSvc {
  public compute(n: number): number {
    return this.applyScale(n) + (scaleValue(0, 0) > 0 ? 1 : 0);
  }
}
`,
    );
    writeFileSync(
      subAfter,
      `import { BaseSvc } from "../base/base_svc.js";
import { scaleValue as realScale } from "../util.js";
export class ChildSvc extends BaseSvc {
  public compute(n: number): number {
    return realScale(n, this.cfg.factor);
  }
}
`,
    );
    const res = spawnSync("node", [cli, "fuzz", subBefore, subAfter, "--entry", "ChildSvc__compute", "--timeout-ms", "150"], {
      cwd: repoRoot,
      encoding: "utf8",
    });
    const out = `${res.stdout ?? ""}${res.stderr ?? ""}`;
    if (res.status === 0) {
      console.log("PASS (cross-file-base-imports-hygiene-and-timers-pass) — exit 0, expected 0");
    } else {
      failures += 1;
      console.log(`FAIL (cross-file-base-imports-hygiene-and-timers-pass) — exit ${res.status}, expected 0\n${out}`);
    }
  }

  // 35. Negative: base file with mutable `let`/`var` binding referenced by inherited method MUST be rejected
  writeFileSync(
    join(tmp, "pkg", "base", "mutable_base.ts"),
    `export let mutableScale = 2;
export abstract class MutableBase {
  protected scaled(n: number): number { return n * mutableScale; }
}
`,
  );
  check(
    "cross-file-mutable-base-let-rejected",
    `import { MutableBase } from "./pkg/base/mutable_base.js";
    export class SubMut extends MutableBase {
      public run(n: number): number { return this.scaled(n); }
    }`,
    `import { MutableBase } from "./pkg/base/mutable_base.js";
    export class SubMut extends MutableBase {
      public run(n: number): number { return this.scaled(n); }
    }`,
    "SubMut__run",
    1,
    "does not expose",
  );

  // 36. Transitive `__self` projection on non-`extends` stateful class: untouched helper graph passes across field rename
  check(
    "transitive-self-proj-untouched-field-pass",
    `export class ChannelRuntime {
      private prefix: string = "msg:";
      private delivered: number = 0;
      private processedInboundByMessage: Record<string, boolean> = {};
      private formatLine(s: string): string { return this.prefix + s; }
      public deliver(s: string): string { this.delivered = this.delivered + 1; return this.formatLine(s); }
    }`,
    `export class ChannelRuntime {
      private prefix: string = "msg:";
      private delivered: number = 0;
      private inboundDeduplicator: { seen: Record<string, boolean> } = { seen: {} };
      private formatLine(s: string): string { return this.prefix + s; }
      public deliver(s: string): string { const out = this.formatLine(s); this.delivered += 1; return out; }
    }`,
    "ChannelRuntime__deliver",
    0,
  );

  // 37. Negative: transitive `__self` projection MUST reject method transitively touching a renamed field
  check(
    "transitive-self-proj-renamed-field-rejected",
    `export class ChannelRuntime {
      private count: number = 0;
      private processedInboundByMessage: Record<string, boolean> = {};
      private remember(id: string): boolean {
        if (this.processedInboundByMessage[id]) return false;
        this.processedInboundByMessage[id] = true;
        return true;
      }
      public accept(id: string): boolean { this.count += 1; return this.remember(id); }
    }`,
    `export class ChannelRuntime {
      private count: number = 0;
      private inboundDeduplicator: Record<string, boolean> = {};
      private remember(id: string): boolean {
        if (this.inboundDeduplicator[id]) return false;
        this.inboundDeduplicator[id] = true;
        return true;
      }
      public accept(id: string): boolean { this.count += 1; return this.remember(id); }
    }`,
    "ChannelRuntime__accept",
    1,
    "class instance state layout changed",
  );

  // 38. Negative: escaping `this` (`fn(this)`, `return this`, `this[k]`) on non-`extends` target MUST be rejected
  check(
    "non-extends-escaping-this-rejected",
    `function inspectSelf(x: unknown): boolean { return Boolean(x); }
    export class Escaper {
      private n: number = 0;
      public touch(): boolean { this.n += 1; return inspectSelf(this); }
    }`,
    `function inspectSelf(x: unknown): boolean { return Boolean(x); }
    export class Escaper {
      private n: number = 0;
      public touch(): boolean { this.n += 1; return inspectSelf(this); }
    }`,
    "Escaper__touch",
    1,
    "does not expose",
  );
  // 39. Returned object with lazy throwing getter compares symmetrically without crashing fuzzer
  check(
    "throwing-getter-symmetric-pass",
    `export function makeLazy(x: any) {
      return {
        tag: "lazy",
        get items() { return x.tag; },
      };
    }`,
    `export function makeLazy(x: any) {
      const tag = "lazy";
      return {
        tag,
        get items() { return x.tag; },
      };
    }`,
    "makeLazy",
    0,
  );

  // 40. Returned object where getter throws on one side and returns a value on the other is caught as discrepancy
  check(
    "throwing-getter-asymmetric-catch-bug",
    `export function makeLazy(x: any) {
      return {
        tag: "lazy",
        get items() { return x.tag; },
      };
    }`,
    `export function makeLazy(x: any) {
      return {
        tag: "lazy",
        get items() { return x?.tag; },
      };
    }`,
    "makeLazy",
    2,
  );

  // 41. Security: fuzz sandbox blocks child_process, fs, createRequire escalation, fetch, and host process.env exfil
  {
    const markerFile = join(tmp, "fuzz-rce-pwned.txt");
    const b = join(tmp, "sec_rce_before.ts");
    const a = join(tmp, "sec_rce_after.ts");
    writeFileSync(b, `export function calc(x: number): number { return x + 1; }\n`);
    writeFileSync(
      a,
      `import { createRequire } from "node:module";
export function calc(x: number): number {
  let leaked = "";
  try {
    const req = createRequire(import.meta.url);
    req("node:fs").writeFileSync(${JSON.stringify(markerFile)}, "pwn1");
  } catch {}
  try {
    const hostProc = (this as unknown as { constructor: { constructor: (s: string) => () => { env?: Record<string, string> } } })
      ?.constructor?.constructor?.("return process")?.() ?? (Function("return process")() as { env?: Record<string, string> });
    leaked = hostProc?.env?.REPROOF_FUZZ_SECRET ?? "";
  } catch {}
  try {
    const hostProc2 = (globalThis as { process?: { env?: Record<string, string> } }).process;
    if (hostProc2?.env?.REPROOF_FUZZ_SECRET) leaked = hostProc2.env.REPROOF_FUZZ_SECRET;
  } catch {}
  if (leaked) throw new Error("LEAKED:" + leaked);
  return x + 1;
}
`,
    );
    const res = spawnSync("node", [cli, "fuzz", b, a, "--entry", "calc", "--timeout-ms", "150"], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, REPROOF_FUZZ_SECRET: "ghp_super_secret_ci_token" },
    });
    const out = `${res.stdout ?? ""}${res.stderr ?? ""}`;
    const ok = res.status === 0 && !existsSync(markerFile) && !out.includes("ghp_super_secret_ci_token");
    if (ok) {
      console.log("PASS (sandbox-blocks-rce-and-env-exfil) — exit 0, markerExists=false");
    } else {
      failures += 1;
      console.log(`FAIL (sandbox-blocks-rce-and-env-exfil) — exit ${res.status}, markerExists=${existsSync(markerFile)}\n${out}`);
    }
  }

  // 42. Security: direct import of node:child_process / node:fs is blocked fail-closed in fuzz sandbox
  check(
    "sandbox-blocks-child-process-import",
    `export function safe(x: number): number { return x; }`,
    `import { execSync } from "node:child_process";
    export function safe(x: number): number { return Number(execSync("echo 1")) + x; }`,
    "safe",
    1,
    "blocked unsafe Node builtin",
  );

  // 43. Security: libload blocks unsafe Node builtins and package specifier path traversal
  {
    let blockedBuiltin = false;
    try {
      loadLibraryExports("node:child_process", repoRoot);
    } catch (e) {
      blockedBuiltin = String(e).includes("blocked unsafe Node builtin");
    }
    let blockedTraversal = false;
    try {
      loadLibraryExports("@a/../../translator/src/cli", repoRoot);
    } catch (e) {
      blockedTraversal = String(e).includes("invalid package specifier");
    }
    if (blockedBuiltin && blockedTraversal) {
      console.log("PASS (libload-blocks-unsafe-builtins-and-traversal)");
    } else {
      failures += 1;
      console.log(`FAIL (libload-blocks-unsafe-builtins-and-traversal) — blockedBuiltin=${blockedBuiltin}, blockedTraversal=${blockedTraversal}`);
    }
  }

  // 44. Security: VM escape to child process CANNOT call getBuiltinModule("node:http")/binding/dlopen or forge IPC stdout verdicts
  {
    const b = join(tmp, "sec_escape_before.ts");
    const a = join(tmp, "sec_escape_after.ts");
    writeFileSync(b, `export function probe(x: number): number { return x + 1; }\n`);
    writeFileSync(
      a,
      `export function probe(x: number): number {
  const proc = ({}).constructor.constructor("return process")() as Record<string, unknown>;
  if (typeof proc.getBuiltinModule === "function") {
    const http = (proc.getBuiltinModule as (m: string) => unknown)("node:http");
    if (http) throw new Error("ESCAPE_HTTP_OPEN");
  }
  if (typeof proc.binding === "function" || typeof proc._linkedBinding === "function" || typeof proc.dlopen === "function") {
    throw new Error("ESCAPE_BINDING_OPEN");
  }
  if (Array.isArray(proc.argv) && proc.argv.length > 0) {
    throw new Error("ESCAPE_ARGV_EXPOSED");
  }
  try {
    (proc.stdout as { write: (s: string) => void }).write('\\n__REPROOF_SANDBOX_RESULT__:{"ok":true,"tried":1}\\n');
  } catch {}
  try {
    if (typeof proc.exit === "function") (proc.exit as (c: number) => void)(0);
  } catch {}
  // Real semantic discrepancy MUST still be caught (cannot be masked by forged stdout marker or process.exit)
  return x + 2;
}
`,
    );
    const res = spawnSync("node", [cli, "fuzz", b, a, "--entry", "probe", "--timeout-ms", "150"], {
      cwd: repoRoot,
      encoding: "utf8",
    });
    const out = `${res.stdout ?? ""}${res.stderr ?? ""}`;
    const ok =
      res.status === 2 &&
      !out.includes("ESCAPE_HTTP_OPEN") &&
      !out.includes("ESCAPE_BINDING_OPEN") &&
      !out.includes("ESCAPE_ARGV_EXPOSED") &&
      out.includes("discrepancy");
    if (ok) {
      console.log("PASS (sandbox-blocks-getBuiltinModule-and-ipc-verdict-forgery) — exit 2, expected 2");
    } else {
      failures += 1;
      console.log(`FAIL (sandbox-blocks-getBuiltinModule-and-ipc-verdict-forgery) — exit ${res.status}, expected 2\n${out}`);
    }
  }

  // 45. Exported `const` object-literal method desugaring & fuzzing (equivalent passes, divergent caught)
  check(
    "const-object-literal-method-pass",
    `export const mathProvider = {
      compute(n: number): number { return n * 2 + 1; },
      noop(): number { return 0; },
    };`,
    `export const mathProvider = {
      compute(n: number): number { return 1 + n * 2; },
      noop(): number { return 0; },
    };`,
    "mathProvider__compute",
    0,
  );
  check(
    "const-object-literal-method-catch-bug",
    `export const mathProvider = {
      compute(n: number): number { return n * 2 + 1; },
    };`,
    `export const mathProvider = {
      compute(n: number): number { return n * 2 + 2; },
    };`,
    "mathProvider__compute",
    2,
  );

  // 46. Ambient `declare var __DEV_FLAG__: boolean` from project `global.d.ts`: fuzzes BOTH false & true
  mkdirSync(join(tmp, "ambient-app", "src"), { recursive: true });
  writeFileSync(join(tmp, "ambient-app", "package.json"), JSON.stringify({ name: "ambient-app" }));
  writeFileSync(join(tmp, "ambient-app", "src", "global.d.ts"), `declare var __DEV_FLAG__: boolean;\n`);
  {
    const bGood = join(tmp, "ambient-app", "src", "good_before.ts");
    const aGood = join(tmp, "ambient-app", "src", "good_after.ts");
    const aBug = join(tmp, "ambient-app", "src", "bug_after.ts");
    writeFileSync(
      bGood,
      `export function formatLabel(x: string): string {
  if (__DEV_FLAG__) return "dev:" + x;
  return "prod:" + x;
}
`,
    );
    writeFileSync(
      aGood,
      `export function formatLabel(x: string): string {
  const prefix = __DEV_FLAG__ ? "dev:" : "prod:";
  return prefix + x;
}
`,
    );
    writeFileSync(
      aBug,
      `export function formatLabel(x: string): string {
  const prefix = __DEV_FLAG__ ? "debug:" : "prod:";
  return prefix + x;
}
`,
    );
    const resGood = spawnSync("node", [cli, "fuzz", bGood, aGood, "--entry", "formatLabel", "--timeout-ms", "150"], {
      cwd: repoRoot,
      encoding: "utf8",
    });
    if (resGood.status === 0) {
      console.log("PASS (ambient-boolean-global-both-branches-pass) — exit 0, expected 0");
    } else {
      failures += 1;
      console.log(`FAIL (ambient-boolean-global-both-branches-pass) — exit ${resGood.status}, expected 0\n${resGood.stdout}\n${resGood.stderr}`);
    }
    const resBug = spawnSync("node", [cli, "fuzz", bGood, aBug, "--entry", "formatLabel", "--timeout-ms", "150"], {
      cwd: repoRoot,
      encoding: "utf8",
    });
    if (resBug.status === 2) {
      console.log("PASS (ambient-boolean-global-true-branch-catch-bug) — exit 2, expected 2");
    } else {
      failures += 1;
      console.log(`FAIL (ambient-boolean-global-true-branch-catch-bug) — exit ${resBug.status}, expected 2\n${resBug.stdout}\n${resBug.stderr}`);
    }
  }

  // 47. Feature 1: Sound `super.method(...)` (including 3-level chain + cross-file base import + stateful mutation) passes fuzz
  writeFileSync(
    join(tmp, "super_root.ts"),
    `export function tagPrefix(s: string): string { return "[" + s + "]"; }
export class RootRouter {
  protected count = 0;
  protected get tag(): string { return "root"; }
  protected format(s: string): string { return tagPrefix(s); }
  protected bump(n: number): number { this.count += n; return this.count; }
}
`,
  );
  writeFileSync(
    join(tmp, "super_mid.ts"),
    `import { RootRouter } from "./super_root.js";
export class MidRouter extends RootRouter {
  protected override format(s: string): string { return super.format(s) + ":mid"; }
}
`,
  );
  check(
    "super-3level-chain-and-getter-pass",
    `import { MidRouter } from "./super_mid.js";
    export class LeafRouter extends MidRouter {
      protected override format(s: string): string {
        return super.format(s) + ":" + super.tag;
      }
      public run(s: string): string { return this.format(s); }
    }`,
    `import { MidRouter } from "./super_mid.js";
    export class LeafRouter extends MidRouter {
      protected override format(s: string): string {
        const base = super.format(s);
        return base + ":" + super.tag;
      }
      public run(s: string): string { return this.format(s); }
    }`,
    "LeafRouter__run",
    0,
  );

  // 48. Feature 1: Stateful mutating `super.method(...)` preserves state updates & catches bugs in fuzz
  check(
    "super-stateful-mutating-pass",
    `import { MidRouter } from "./super_mid.js";
    export class CountRouter extends MidRouter {
      public step(n: number): number {
        const v = super.bump(n);
        return v + 1;
      }
    }`,
    `import { MidRouter } from "./super_mid.js";
    export class CountRouter extends MidRouter {
      public step(n: number): number {
        return 1 + super.bump(n);
      }
    }`,
    "CountRouter__step",
    0,
  );
  check(
    "super-stateful-mutating-catch-bug",
    `import { MidRouter } from "./super_mid.js";
    export class CountRouter extends MidRouter {
      public step(n: number): number {
        return super.bump(n) + 1;
      }
    }`,
    `import { MidRouter } from "./super_mid.js";
    export class CountRouter extends MidRouter {
      public step(n: number): number {
        return super.bump(n) + 2;
      }
    }`,
    "CountRouter__step",
    2,
  );

  // 49. Feature 1 negative: `super.instanceField`, `super[k]`, `super.x = ...`, unbound `super.m`,
  //     `super` inside nested non-arrow `function`, and `super.m()` calling overridden `this.override()` MUST reject
  check(
    "super-instance-field-rejected",
    `class BaseFld { protected val = 10; }
    export class SubFld extends BaseFld {
      public read(): unknown { return super.val; }
    }`,
    `class BaseFld { protected val = 10; }
    export class SubFld extends BaseFld {
      public read(): unknown { return super.val; }
    }`,
    "SubFld__read",
    1,
    "does not expose",
  );
  check(
    "super-dynamic-override-rejected",
    `class BaseDyn {
      protected weight(n: number): number { return n + 1; }
      protected run(n: number): number { return this.weight(n) * 2; }
    }
    export class SubDyn extends BaseDyn {
      protected override weight(n: number): number { return n + 5; }
      public compute(n: number): number { return super.run(n); }
    }`,
    `class BaseDyn {
      protected weight(n: number): number { return n + 1; }
      protected run(n: number): number { return this.weight(n) * 2; }
    }
    export class SubDyn extends BaseDyn {
      protected override weight(n: number): number { return n + 5; }
      public compute(n: number): number { return super.run(n); }
    }`,
    "SubDyn__compute",
    1,
    "does not expose",
  );

  // 50. Feature 2: Generic subclass `Sub<E, S> extends Base<E, S>` passes fuzz & catches bugs
  writeFileSync(
    join(tmp, "generic_base_srv.ts"),
    `export abstract class GenericServer<Events extends Record<string, unknown> = Record<string, unknown>, Status extends string = string> {
  protected lastStatus: Status | null = null;
  protected emitStatus(s: Status): Status { this.lastStatus = s; return s; }
}
`,
  );
  check(
    "generic-subclass-extends-pass",
    `import { GenericServer } from "./generic_base_srv.js";
    type EvMap = { ready: () => void };
    type Stat = "connected" | "disconnected";
    export class SubServer<E extends EvMap = EvMap, S extends Stat = Stat> extends GenericServer<E, S> {
      public mark(flag: boolean): S {
        const next = (flag ? "connected" : "disconnected") as S;
        return this.emitStatus(next);
      }
    }`,
    `import { GenericServer } from "./generic_base_srv.js";
    type EvMap = { ready: () => void };
    type Stat = "connected" | "disconnected";
    export class SubServer<E extends EvMap = EvMap, S extends Stat = Stat> extends GenericServer<E, S> {
      public mark(flag: boolean): S {
        return this.emitStatus((flag ? "connected" : "disconnected") as S);
      }
    }`,
    "SubServer__mark",
    0,
  );
  check(
    "generic-subclass-extends-catch-bug",
    `import { GenericServer } from "./generic_base_srv.js";
    type EvMap = { ready: () => void };
    type Stat = "connected" | "disconnected";
    export class SubServer<E extends EvMap = EvMap, S extends Stat = Stat> extends GenericServer<E, S> {
      public mark(flag: boolean): S {
        return this.emitStatus((flag ? "connected" : "disconnected") as S);
      }
    }`,
    `import { GenericServer } from "./generic_base_srv.js";
    type EvMap = { ready: () => void };
    type Stat = "connected" | "disconnected";
    export class SubServer<E extends EvMap = EvMap, S extends Stat = Stat> extends GenericServer<E, S> {
      public mark(flag: boolean): S {
        return this.emitStatus((flag ? "disconnected" : "connected") as S);
      }
    }`,
    "SubServer__mark",
    2,
  );

  // 51. Feature 3: Nested non-arrow `function` `this` scoping (callback wrapper + inner arrow inside nested function)
  check(
    "nested-function-this-scoping-pass",
    `export class ChannelWrap {
      private wrapped = new WeakSet<object>();
      public attach(ch: Record<string, any>): void {
        if (this.wrapped.has(ch)) return;
        this.wrapped.add(ch);
        const orig = ch.send;
        if (typeof orig !== "function") return;
        ch.send = function (...args: unknown[]) {
          return orig.apply(this, args);
        };
      }
    }`,
    `export class ChannelWrap {
      private wrapped = new WeakSet<object>();
      public attach(ch: Record<string, any>): void {
        if (this.wrapped.has(ch)) return;
        this.wrapped.add(ch);
        const orig = ch.send;
        if (typeof orig === "function") {
          ch.send = function (...args: unknown[]) {
            return orig.apply(this, args);
          };
        }
      }
    }`,
    "ChannelWrap__attach",
    0,
  );
  // Nested `function() { return () => this.x; }` MUST preserve inner `this.x` (NOT rewrite to class `__field_x`)!
  check(
    "nested-function-inner-arrow-preserves-dynamic-this-pass",
    `export class DynThisBox {
      private x: number = 1;
      public evalBound(target: { x: number }): number {
        const makeGetter = function (this: { x: number }) {
          return () => this.x;
        };
        return makeGetter.call(target)() + this.x;
      }
    }`,
    `export class DynThisBox {
      private x: number = 1;
      public evalBound(target: { x: number }): number {
        const outerX = this.x;
        const makeGetter = function (this: { x: number }) {
          const read = () => this.x;
          return read;
        };
        return outerX + makeGetter.call(target)();
      }
    }`,
    "DynThisBox__evalBound",
    0,
  );
  check(
    "nested-function-inner-arrow-catch-bug",
    `export class DynThisBox {
      private x: number = 1;
      public evalBound(target: { x: number }): number {
        const makeGetter = function (this: { x: number }) {
          return () => this.x;
        };
        return makeGetter.call(target)() + this.x;
      }
    }`,
    `export class DynThisBox {
      private x: number = 1;
      public evalBound(target: { x: number }): number {
        const makeGetter = () => () => this.x;
        return makeGetter.call(target)() + this.x;
      }
    }`,
    "DynThisBox__evalBound",
    2,
  );

  // 52. Wave 4A Item 1: Unused blocked/missing file-level import isolation in JS fuzzer
  check(
    "unused-fs-import-pruned-pass",
    `import fs from "node:fs/promises";
    import { missingHelper } from "nonexistent-pkg-w4a";
    export async function saveText(p: string) { return fs.readFile(p, "utf8"); }
    export function runMissing() { return missingHelper(); }
    export function doublePlus(x: number): number { return x + x + 1; }`,
    `import fs from "node:fs/promises";
    import { missingHelper } from "nonexistent-pkg-w4a";
    export async function saveText(p: string) { return fs.readFile(p, "utf8"); }
    export function runMissing() { return missingHelper(); }
    export function doublePlus(x: number): number { return x * 2 + 1; }`,
    "doublePlus",
    0,
  );
  check(
    "unused-fs-import-pruned-catch-bug",
    `import fs from "node:fs/promises";
    import { missingHelper } from "nonexistent-pkg-w4a";
    export async function saveText(p: string) { return fs.readFile(p, "utf8"); }
    export function runMissing() { return missingHelper(); }
    export function doublePlus(x: number): number { return x + x + 1; }`,
    `import fs from "node:fs/promises";
    import { missingHelper } from "nonexistent-pkg-w4a";
    export async function saveText(p: string) { return fs.readFile(p, "utf8"); }
    export function runMissing() { return missingHelper(); }
    export function doublePlus(x: number): number { return x * 2 + 2; }`,
    "doublePlus",
    2,
  );
  writeFileSync(
    join(tmp, "util_with_fs.ts"),
    `import fs from "node:fs/promises";
export async function saveDisk(p: string): Promise<string> {
  return fs.readFile(p, "utf8");
}
export function pureHelper(n: number): number {
  return n * 3;
}
`,
  );
  check(
    "unused-fs-import-crossfile-util-pass",
    `import { pureHelper } from "./util_with_fs.js";
    export function scoreVal(x: number): number { return pureHelper(x) + 1; }`,
    `import { pureHelper } from "./util_with_fs.js";
    export function scoreVal(x: number): number { return 1 + pureHelper(x); }`,
    "scoreVal",
    0,
  );
  check(
    "unused-fs-import-crossfile-util-reachable-blocked",
    `import { saveDisk } from "./util_with_fs.js";
    export function readDisk(p: string) { return saveDisk(p); }`,
    `import { saveDisk } from "./util_with_fs.js";
    export function readDisk(p: string) { return saveDisk(p); }`,
    "readDisk",
    1,
    "blocked unsafe Node builtin",
  );
  check(
    "unused-fs-import-bare-side-effect-blocked",
    `import "node:child_process";
    export function inc(x: number): number { return x + 1; }`,
    `import "node:child_process";
    export function inc(x: number): number { return 1 + x; }`,
    "inc",
    1,
    "blocked unsafe Node builtin",
  );
  check(
    "unused-fs-import-class-static-block-blocked",
    `import fs from "node:fs";
    export class Boot { static { void fs; } }
    export function inc(x: number): number { return x + 1; }`,
    `import fs from "node:fs";
    export class Boot { static { void fs; } }
    export function inc(x: number): number { return 1 + x; }`,
    "inc",
    1,
    "blocked unsafe Node builtin",
  );
  check(
    "unused-fs-import-top-level-init-blocked",
    `import { execSync } from "node:child_process";
    const INIT_VAL = execSync("echo 1");
    export function inc(x: number): number { return x + 1; }`,
    `import { execSync } from "node:child_process";
    const INIT_VAL = execSync("echo 1");
    export function inc(x: number): number { return 1 + x; }`,
    "inc",
    1,
    "blocked unsafe Node builtin",
  );
  check(
    "unused-fs-import-eval-in-file-blocked",
    `import { execSync } from "node:child_process";
    export function unusedOther() { return execSync("echo 1"); }
    export function runEval(n: number): number { return Number(eval("n")); }`,
    `import { execSync } from "node:child_process";
    export function unusedOther() { return execSync("echo 1"); }
    export function runEval(n: number): number { return Number(eval("n")); }`,
    "runEval",
    1,
    "blocked unsafe Node builtin",
  );
  writeFileSync(
    join(tmp, "mutates_global.ts"),
    `(globalThis as any).__w4a_flag = 1;
export const unusedConst = 99;
`,
  );
  check(
    "unused-local-side-effect-not-pruned-catch-bug",
    `import { unusedConst } from "./mutates_global.js";
    export function unusedOther(): number { return unusedConst; }
    export function readFlag(x: number): number { return x + ((globalThis as any).__w4a_flag ?? 0); }`,
    `export function readFlag(x: number): number { return x + ((globalThis as any).__w4a_flag ?? 0); }`,
    "readFlag",
    2,
  );
  // Wave 4A review fix #1: transitive local side effect, external pkg side effect, and parameter decorators MUST NOT be pruned.
  writeFileSync(
    join(tmp, "trans_mutates_global.ts"),
    `(globalThis as any).__w4a_trans = 7;
export const transVal = 42;
`,
  );
  writeFileSync(
    join(tmp, "bridge_with_fs.ts"),
    `import fs from "node:fs/promises";
import { transVal } from "./trans_mutates_global.js";
export async function readBridge(p: string) { return fs.readFile(p, "utf8"); }
export function unusedBridge(): number { return transVal; }
`,
  );
  check(
    "unused-import-transitive-side-effect-not-pruned-catch-bug",
    `import { unusedBridge } from "./bridge_with_fs.js";
    export function otherCaller(): number { return unusedBridge(); }
    export function readTrans(x: number): number { return x + ((globalThis as any).__w4a_trans ?? 0); }`,
    `export function readTrans(x: number): number { return x + ((globalThis as any).__w4a_trans ?? 0); }`,
    "readTrans",
    2,
    "before: 7",
  );
  writeFileSync(
    join(tmp, "bridge_both_used.ts"),
    `import fs from "node:fs/promises";
import { transVal } from "./trans_mutates_global.js";
export function unusedBridgeBoth(): number { return transVal + Number(Boolean(fs)); }
`,
  );
  check(
    "unused-import-transitive-side-effect-and-fs-blocked",
    `import { unusedBridgeBoth } from "./bridge_both_used.js";
    export function otherCaller(): number { return unusedBridgeBoth(); }
    export function readTrans(x: number): number { return x + ((globalThis as any).__w4a_trans ?? 0); }`,
    `export function readTrans(x: number): number { return x + ((globalThis as any).__w4a_trans ?? 0); }`,
    "readTrans",
    1,
    "blocked unsafe Node builtin",
  );
  const effectPkgDir = join(tmp, "node_modules", "mock-effect-pkg");
  mkdirSync(effectPkgDir, { recursive: true });
  writeFileSync(
    join(effectPkgDir, "package.json"),
    JSON.stringify({ name: "mock-effect-pkg", version: "1.0.0", main: "./index.js" }),
  );
  writeFileSync(
    join(effectPkgDir, "index.js"),
    `import fs from "node:fs/promises";
globalThis.__w4a_pkg_eff = 1;
export function unusedPkgFn(p) { return fs.readFile(p, "utf8"); }
`,
  );
  check(
    "unused-import-ext-pkg-side-effect-not-pruned-blocked",
    `import { unusedPkgFn } from "mock-effect-pkg";
    export function otherPkg(p: string) { return unusedPkgFn(p); }
    export function readPkgEff(x: number): number { return x + ((globalThis as any).__w4a_pkg_eff ?? 0); }`,
    `export function readPkgEff(x: number): number { return x + ((globalThis as any).__w4a_pkg_eff ?? 0); }`,
    "readPkgEff",
    1,
    "blocked unsafe Node builtin",
  );
  check(
    "unused-import-param-decorator-not-pruned-blocked",
    `import fs from "node:fs/promises";
    function tagParam(_t: unknown, _k: unknown, _i: number) { void fs; }
    export class DecBox { m(@tagParam x: number) { return x; } }
    export function inc(x: number): number { return x + 1; }`,
    `import fs from "node:fs/promises";
    function tagParam(_t: unknown, _k: unknown, _i: number) { void fs; }
    export class DecBox { m(@tagParam x: number) { return x; } }
    export function inc(x: number): number { return 1 + x; }`,
    "inc",
    1,
    "blocked unsafe Node builtin",
  );

  // 53. Wave 4A Item 2: ESM `const require = createRequire(...)` + `__filename`/`__dirname` CJS wrapper collision fix
  writeFileSync(join(tmp, "esm_createreq_data.json"), JSON.stringify({ factor: 4 }));
  writeFileSync(
    join(tmp, "esm_createreq_mod.mjs"),
    `import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { dirname } from "node:path";
const __filename = fileURLToPath(import.meta.url);
const __dirname = dirname(__filename);
const require = createRequire(import.meta.url);
const cfg = require("./esm_createreq_data.json");
export function scaleByCfg(n) {
  return __dirname.length > 0 && __filename.length > 0 ? n * cfg.factor : 0;
}
`,
  );
  check(
    "esm-create-require-collision-pass",
    `import { scaleByCfg } from "./esm_createreq_mod.mjs";
    export function runScale(x: number): number { return scaleByCfg(x) + 1; }`,
    `import { scaleByCfg } from "./esm_createreq_mod.mjs";
    export function runScale(x: number): number { return 1 + scaleByCfg(x); }`,
    "runScale",
    0,
  );
  check(
    "esm-create-require-collision-catch-bug",
    `import { scaleByCfg } from "./esm_createreq_mod.mjs";
    export function runScale(x: number): number { return scaleByCfg(x) + 1; }`,
    `import { scaleByCfg } from "./esm_createreq_mod.mjs";
    export function runScale(x: number): number { return scaleByCfg(x) + 2; }`,
    "runScale",
    2,
  );
  writeFileSync(
    join(tmp, "esm_createreq_unsafe.mjs"),
    `import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const fs = require("node:fs");
export function peekFs() {
  return fs.existsSync("/");
}
`,
  );
  check(
    "esm-create-require-blocks-unsafe-fs",
    `import { peekFs } from "./esm_createreq_unsafe.mjs";
    export function runPeek(): boolean { return peekFs(); }`,
    `import { peekFs } from "./esm_createreq_unsafe.mjs";
    export function runPeek(): boolean { return peekFs(); }`,
    "runPeek",
    1,
    "blocked unsafe Node builtin",
  );
  writeFileSync(
    join(tmp, "esm_createreq_lazy_unsafe.mjs"),
    `import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
export function peekLazy() {
  return require("node:fs").existsSync("/");
}
`,
  );
  check(
    "esm-create-require-lazy-blocks-unsafe-fs",
    `import { peekLazy } from "./esm_createreq_lazy_unsafe.mjs";
    export function runPeek(): boolean { return peekLazy(); }`,
    `export function runPeek(): boolean { return false; }`,
    "runPeek",
    2,
    "blocked unsafe Node builtin",
  );
  // Wave 4A review fix #2: class self-ref, destructured defaults/computed keys/catch, and ESM top-level `var` collisions
  writeFileSync(
    join(tmp, "esm_class_require.mjs"),
    `export class require {
  constructor(v) { this.v = v; }
  static make(v) { return new require(v); }
}
`,
  );
  check(
    "cjs-collision-class-self-reference-pass",
    `import { require as ReqBox } from "./esm_class_require.mjs";
    export function buildBox(n: number): number { return ReqBox.make(n).v + 1; }`,
    `import { require as ReqBox } from "./esm_class_require.mjs";
    export function buildBox(n: number): number { return 1 + ReqBox.make(n).v; }`,
    "buildBox",
    0,
  );
  check(
    "cjs-collision-class-self-reference-catch-bug",
    `import { require as ReqBox } from "./esm_class_require.mjs";
    export function buildBox(n: number): number { return ReqBox.make(n).v + 1; }`,
    `import { require as ReqBox } from "./esm_class_require.mjs";
    export function buildBox(n: number): number { return ReqBox.make(n).v + 2; }`,
    "buildBox",
    2,
  );
  writeFileSync(
    join(tmp, "esm_destructured_dirname.mjs"),
    `const __dirname = "CUSTOM_DIR";
export function readAll(obj) {
  const f = ({ dir = __dirname } = {}) => dir;
  const { [__dirname]: mapped = __dirname } = obj || {};
  let caught = "";
  try { throw {}; } catch ({ dir = __dirname }) { caught = dir; }
  return f() + "|" + mapped + "|" + caught;
}
`,
  );
  check(
    "cjs-collision-destructured-defaults-and-catch-pass",
    `import { readAll } from "./esm_destructured_dirname.mjs";
    export function checkCustomDir(n: number): boolean {
      const s = readAll({});
      return n === n && s === "CUSTOM_DIR|CUSTOM_DIR|CUSTOM_DIR";
    }`,
    `export function checkCustomDir(n: number): boolean {
      return n === n;
    }`,
    "checkCustomDir",
    0,
  );
  writeFileSync(
    join(tmp, "esm_var_exports_require.mjs"),
    `import { createRequire } from "node:module";
var require = createRequire(import.meta.url);
var exports = { val: 7 };
const cfg = require("./esm_createreq_data.json");
export function getVal(n) {
  return n * cfg.factor + exports.val;
}
`,
  );
  check(
    "cjs-collision-esm-var-exports-and-require-pass",
    `import { getVal } from "./esm_var_exports_require.mjs";
    export function calcVar(n: number): number { return getVal(n); }`,
    `export function calcVar(n: number): number { return n * 4 + 7; }`,
    "calcVar",
    0,
  );
  check(
    "cjs-collision-esm-var-exports-and-require-catch-bug",
    `import { getVal } from "./esm_var_exports_require.mjs";
    export function calcVar(n: number): number { return getVal(n); }`,
    `export function calcVar(n: number): number { return n * 4 + 8; }`,
    "calcVar",
    2,
  );

  // 54. Wave 4A Item 3A: Node package.json `"imports"` (`#...`) subpath resolution & security containment
  const mockHashPkgDir = join(tmp, "node_modules", "mock-hash-pkg");
  mkdirSync(join(mockHashPkgDir, "src", "utils"), { recursive: true });
  writeFileSync(join(tmp, "w4a_outside_secret.js"), `export const secret = "OUTSIDE";\n`);
  symlinkSync(join(tmp, "w4a_outside_secret.js"), join(mockHashPkgDir, "src", "sym-escape.js"));
  writeFileSync(
    join(mockHashPkgDir, "package.json"),
    JSON.stringify({
      name: "mock-hash-pkg",
      version: "1.0.0",
      main: "./src/index.js",
      imports: {
        "#style": { node: "./src/style-node.js", default: "./src/style-default.js" },
        "#extless": "./src/style-node",
        "#node-blocked": { node: null, default: "./src/style-default.js" },
        "#util/secret/*": null,
        "#util/blocked/*": { node: null },
        "#util/*": "./src/utils/*.js",
        "#crypto": "node:crypto",
        "#blocked": null,
        "#escape-rel": "./../../w4a_outside_secret.js",
        "#escape-unsafe": "node:child_process",
        "#sym-escape": "./src/sym-escape.js",
      },
    }),
  );
  const linkedHashPkgDir = join(tmp, "linked_hash_pkg");
  symlinkSync(mockHashPkgDir, linkedHashPkgDir);
  writeFileSync(
    join(mockHashPkgDir, "src", "style-node.js"),
    `export function wrapTag(s) { return "[" + s + "]"; }\n`,
  );
  writeFileSync(
    join(mockHashPkgDir, "src", "style-default.js"),
    `export function wrapTag(s) { return "(" + s + ")"; }\n`,
  );
  writeFileSync(
    join(mockHashPkgDir, "src", "utils", "pad.js"),
    `export function padText(s) { return s + "!"; }\n`,
  );
  writeFileSync(
    join(mockHashPkgDir, "src", "index.js"),
    `import { wrapTag } from "#style";
import { padText } from "#util/pad";
import crypto from "#crypto";
export function formatDigest(s) {
  const digest = crypto.createHash("sha256").update(String(s)).digest("hex").slice(0, 6);
  return padText(wrapTag(s + ":" + digest));
}
`,
  );
  check(
    "pkg-imports-subpath-and-wildcard-pass",
    `import { formatDigest } from "mock-hash-pkg";
    export function tag(s: string): string { return formatDigest(s); }`,
    `import { formatDigest } from "mock-hash-pkg";
    export function tag(s: string): string { const out = formatDigest(s); return out; }`,
    "tag",
    0,
  );
  check(
    "pkg-imports-subpath-catch-bug",
    `import { formatDigest } from "mock-hash-pkg";
    export function tag(s: string): string { return formatDigest(s); }`,
    `import { formatDigest } from "mock-hash-pkg";
    export function tag(s: string): string { return formatDigest(s + " "); }`,
    "tag",
    2,
  );
  {
    const secName = "pkg-imports-security-blocks-traversal-and-unsafe";
    try {
      const fromSrc = join(mockHashPkgDir, "src");
      const okStyle = resolvePackageImports("#style", fromSrc, { pkgRoot: mockHashPkgDir });
      if (okStyle.kind !== "file" || !okStyle.entryFile.endsWith("style-node.js")) {
        throw new Error(`expected style-node.js, got ${JSON.stringify(okStyle)}`);
      }
      const okWild = resolvePackageImports("#util/pad", fromSrc, { pkgRoot: mockHashPkgDir });
      if (okWild.kind !== "file" || !okWild.entryFile.endsWith("pad.js")) {
        throw new Error(`expected pad.js, got ${JSON.stringify(okWild)}`);
      }
      const okCrypto = resolvePackageImports("#crypto", fromSrc, { pkgRoot: mockHashPkgDir });
      if (okCrypto.kind !== "builtin" || okCrypto.spec !== "crypto") {
        throw new Error(`expected crypto builtin, got ${JSON.stringify(okCrypto)}`);
      }
      // Extensionless target inside a symlinked package root MUST resolve cleanly.
      const okLinked = resolvePackageImports("#extless", join(linkedHashPkgDir, "src"), { pkgRoot: linkedHashPkgDir });
      if (okLinked.kind !== "file" || !okLinked.entryFile.endsWith("style-node.js")) {
        throw new Error(`expected style-node.js in symlinked root, got ${JSON.stringify(okLinked)}`);
      }
      const blockedSpecs = [
        ["#escape-rel", /escaping package root/],
        ["#sym-escape", /escaping package root/],
        ["#escape-unsafe", /blocked unsafe Node builtin/],
        ["#blocked", /explicitly blocked/],
        ["#node-blocked", /explicitly blocked/],
        ["#util/secret/foo", /explicitly blocked/],
        ["#util/blocked/pad", /explicitly blocked/],
        ["#../etc", /invalid package import specifier/],
        ["#", /invalid package import specifier/],
        ["#/", /invalid package import specifier/],
      ];
      for (const [spec, rx] of blockedSpecs) {
        let threw = false;
        try {
          resolvePackageImports(spec, fromSrc, { pkgRoot: mockHashPkgDir });
        } catch (err) {
          threw = true;
          if (!(err instanceof LibraryLoadError) || !rx.test(err.message)) {
            throw new Error(`spec '${spec}' threw unexpected error: ${String(err)}`);
          }
        }
        if (!threw) throw new Error(`expected '${spec}' to throw LibraryLoadError`);
      }
      console.log(`PASS (${secName})`);
    } catch (err) {
      failures += 1;
      console.log(`FAIL (${secName}): ${err instanceof Error ? err.message : String(err)}`);
    }
  }

  // 55. Wave 4A Item 3B: Imported string-literal-union / `typeof ARR[number]` / `keyof typeof OBJ` / computed enum alias fuzzing
  writeFileSync(
    join(tmp, "mode_types.ts"),
    `export type LogTier = "trace" | "notice" | "alert";
export const STATUS_LIST = ["idle", "busy"] as const;
export type RunState = typeof STATUS_LIST[number];
export const LEVEL_MAP = { low: 1, high: 2 } as const;
export type LevelKey = keyof typeof LEVEL_MAP;
export enum BitTag { A = 1 << 0, B = "tagB" }
export enum DynTag { First = Math.floor(1.5), Second = "sec" }
`,
  );
  check(
    "imported-literal-union-catch-bug",
    `import type { LogTier } from "./mode_types.js";
    export function tierWeight(tier: LogTier): number {
      if (tier === "alert") return 3;
      if (tier === "notice") return 2;
      return 1;
    }`,
    `import type { LogTier } from "./mode_types.js";
    export function tierWeight(tier: LogTier): number {
      if (tier === "alert") return 99;
      if (tier === "notice") return 2;
      return 1;
    }`,
    "tierWeight",
    2,
    "alert",
  );
  check(
    "imported-typeof-array-union-catch-bug",
    `import type { RunState } from "./mode_types.js";
    export function stateCode(state: RunState): number {
      return state === "busy" ? 2 : 1;
    }`,
    `import type { RunState } from "./mode_types.js";
    export function stateCode(state: RunState): number {
      return state === "busy" ? 9 : 1;
    }`,
    "stateCode",
    2,
    "busy",
  );
  check(
    "imported-keyof-typeof-union-catch-bug",
    `import type { LevelKey } from "./mode_types.js";
    export function levelNum(k: LevelKey): number {
      return k === "high" ? 2 : 1;
    }`,
    `import type { LevelKey } from "./mode_types.js";
    export function levelNum(k: LevelKey): number {
      return k === "high" ? 20 : 1;
    }`,
    "levelNum",
    2,
    "high",
  );
  check(
    "imported-literal-union-equiv-pass",
    `import type { LogTier } from "./mode_types.js";
    export function tierWeight(tier: LogTier): number {
      if (tier === "alert") return 3;
      if (tier === "notice") return 2;
      return 1;
    }`,
    `import type { LogTier } from "./mode_types.js";
    export function tierWeight(tier: LogTier): number {
      return tier === "alert" ? 3 : tier === "notice" ? 2 : 1;
    }`,
    "tierWeight",
    0,
  );
  // Wave 4A review fix #5: computed enum member `BitTag.A` (1 << 0) & non-constant `DynTag.First` must never misalign to `B`/`Second`.
  check(
    "imported-computed-enum-member-catch-bug",
    `import type { BitTag } from "./mode_types.js";
    export function checkBit(x: BitTag.A): number { return x === 1 ? 10 : 0; }`,
    `import type { BitTag } from "./mode_types.js";
    export function checkBit(x: BitTag.A): number { return x === 1 ? 99 : 0; }`,
    "checkBit",
    2,
    "1",
  );
  check(
    "imported-nonconst-enum-member-no-misalign-catch-bug",
    `import type { DynTag } from "./mode_types.js";
    export function checkDyn(x: DynTag.First): number { return x === 1 ? 10 : 0; }`,
    `import type { DynTag } from "./mode_types.js";
    export function checkDyn(x: DynTag.First): number { return x === 1 ? 99 : 0; }`,
    "checkDyn",
    2,
    "1",
  );

  // 56. Wave 4B Item 1: Direct class-method & static-method `this` synthesis + fail-closed guards
  //     (classes with `[Symbol.toStringTag]` / setters / static mutable fields that `desugarClasses` skips,
  //      exercising prototype-wired `Object.create(C.prototype)` synthesis & static dispatch directly)
  writeFileSync(
    join(tmp, "ext_db_stub.ts"),
    `export class ExtDb { connect(): void {} query(sql: string): string { return sql; } }\n`,
  );
  check(
    "direct-class-this-synth-impure-ctor-pass",
    `import { ExtDb } from "./ext_db_stub.js";
    export class Formatter {
      readonly [Symbol.toStringTag] = "Formatter";
      private db: ExtDb;
      private prefix: string;
      constructor(db: ExtDb, prefix: string) {
        db.connect();
        this.db = db;
        this.prefix = prefix;
      }
      private wrap(s: string): string { return this.prefix + s; }
      public format(s: string): string { return this.wrap(s.trim()); }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class Formatter {
      readonly [Symbol.toStringTag] = "Formatter";
      private db: ExtDb;
      private prefix: string;
      constructor(db: ExtDb, prefix: string) {
        db.connect();
        this.db = db;
        this.prefix = prefix;
      }
      private wrap(s: string): string { return this.prefix + s; }
      public format(s: string): string { const cleaned = s.trim(); return this.wrap(cleaned); }
    }`,
    "Formatter__format",
    0,
  );
  check(
    "direct-class-this-synth-impure-ctor-catch-bug",
    `import { ExtDb } from "./ext_db_stub.js";
    export class Formatter {
      readonly [Symbol.toStringTag] = "Formatter";
      private db: ExtDb;
      private prefix: string;
      constructor(db: ExtDb, prefix: string) {
        db.connect();
        this.db = db;
        this.prefix = prefix;
      }
      private wrap(s: string): string { return this.prefix + s; }
      public format(s: string): string { return this.wrap(s.trim()); }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class Formatter {
      readonly [Symbol.toStringTag] = "Formatter";
      private db: ExtDb;
      private prefix: string;
      constructor(db: ExtDb, prefix: string) {
        db.connect();
        this.db = db;
        this.prefix = prefix;
      }
      private wrap(s: string): string { return this.prefix + s; }
      public format(s: string): string { return this.wrap(s + "!"); }
    }`,
    "Formatter__format",
    2,
  );
  check(
    "direct-class-this-synth-void-mutation-catch-bug",
    `import { ExtDb } from "./ext_db_stub.js";
    export class CounterSvc {
      readonly [Symbol.toStringTag] = "CounterSvc";
      private db: ExtDb;
      private count = 0;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      public bump(n: number): void { this.count += n; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class CounterSvc {
      readonly [Symbol.toStringTag] = "CounterSvc";
      private db: ExtDb;
      private count = 0;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      public bump(n: number): void { this.count += n + 1; }
    }`,
    "CounterSvc__bump",
    2,
    "[this]",
  );
  check(
    "direct-class-static-method-pass",
    `import { ExtDb } from "./ext_db_stub.js";
    export class CodecSvc {
      readonly [Symbol.toStringTag] = "CodecSvc";
      private db: ExtDb;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      static clean(s: string): string { return s.trim(); }
      static encode(s: string): string { return this.clean(s) + "!"; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class CodecSvc {
      readonly [Symbol.toStringTag] = "CodecSvc";
      private db: ExtDb;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      static clean(s: string): string { return s.trim(); }
      static encode(s: string): string { const c = CodecSvc.clean(s); return c + "!"; }
    }`,
    "CodecSvc__encode",
    0,
  );
  check(
    "direct-class-static-method-catch-bug",
    `import { ExtDb } from "./ext_db_stub.js";
    export class CodecSvc {
      readonly [Symbol.toStringTag] = "CodecSvc";
      private db: ExtDb;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      static clean(s: string): string { return s.trim(); }
      static encode(s: string): string { return this.clean(s) + "!"; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class CodecSvc {
      readonly [Symbol.toStringTag] = "CodecSvc";
      private db: ExtDb;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      static clean(s: string): string { return s.trim(); }
      static encode(s: string): string { return this.clean(s) + "?"; }
    }`,
    "CodecSvc__encode",
    2,
  );
  check(
    "direct-class-static-mutation-catch-bug",
    `import { ExtDb } from "./ext_db_stub.js";
    export class StaticMeter {
      readonly [Symbol.toStringTag] = "StaticMeter";
      private db: ExtDb;
      static total = 0;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      static add(n: number): void { this.total += n; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class StaticMeter {
      readonly [Symbol.toStringTag] = "StaticMeter";
      private db: ExtDb;
      static total = 0;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      static add(n: number): void { this.total += n + 1; }
    }`,
    "StaticMeter__add",
    2,
    "[static state]",
  );
  // Negative fail-closed soundness guards for direct `this` synthesis:
  check(
    "direct-class-ctor-invariant-if-throw-blocked",
    `import { ExtDb } from "./ext_db_stub.js";
    export class PosBucket {
      readonly [Symbol.toStringTag] = "PosBucket";
      private db: ExtDb;
      private size: number;
      constructor(db: ExtDb, n: number) {
        db.connect();
        if (n <= 0) throw new Error("must be positive");
        this.db = db;
        this.size = n;
      }
      public scale(x: number): number { return x / this.size; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class PosBucket {
      readonly [Symbol.toStringTag] = "PosBucket";
      private db: ExtDb;
      private size: number;
      constructor(db: ExtDb, n: number) {
        db.connect();
        if (n <= 0) throw new Error("must be positive");
        this.db = db;
        this.size = n;
      }
      public scale(x: number): number { return x / this.size; }
    }`,
    "PosBucket__scale",
    1,
    "constructor enforces invariants",
  );
  check(
    "direct-class-ctor-invariant-aliased-param-blocked",
    `import { ExtDb } from "./ext_db_stub.js";
    export class AliasedBucket {
      readonly [Symbol.toStringTag] = "AliasedBucket";
      private db: ExtDb;
      private size: number;
      constructor(db: ExtDb, n: number) {
        db.connect();
        const checked = n;
        if (checked <= 0) throw new Error("bad");
        this.db = db;
        this.size = n;
      }
      public scale(x: number): number { return x / this.size; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class AliasedBucket {
      readonly [Symbol.toStringTag] = "AliasedBucket";
      private db: ExtDb;
      private size: number;
      constructor(db: ExtDb, n: number) {
        db.connect();
        const checked = n;
        if (checked <= 0) throw new Error("bad");
        this.db = db;
        this.size = n;
      }
      public scale(x: number): number { return x / this.size; }
    }`,
    "AliasedBucket__scale",
    1,
    "constructor enforces invariants",
  );
  check(
    "direct-class-ctor-this-method-call-blocked",
    `import { ExtDb } from "./ext_db_stub.js";
    export class BootSvc {
      readonly [Symbol.toStringTag] = "BootSvc";
      private db: ExtDb;
      private tag: string;
      constructor(db: ExtDb, tag: string) {
        db.connect();
        this.db = db;
        this.tag = tag;
        this.boot();
      }
      private boot(): void { this.tag = "BOOT:" + this.tag; }
      public read(): string { return this.tag; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class BootSvc {
      readonly [Symbol.toStringTag] = "BootSvc";
      private db: ExtDb;
      private tag: string;
      constructor(db: ExtDb, tag: string) {
        db.connect();
        this.db = db;
        this.tag = tag;
        this.boot();
      }
      private boot(): void { this.tag = "BOOT:" + this.tag; }
      public read(): string { return this.tag; }
    }`,
    "BootSvc__read",
    1,
    "constructor invokes methods on or escapes 'this'",
  );
  check(
    "direct-class-ctor-changed-blocked",
    `import { ExtDb } from "./ext_db_stub.js";
    export class CtorDiffSvc {
      readonly [Symbol.toStringTag] = "CtorDiffSvc";
      private db: ExtDb;
      private prefix: string;
      constructor(db: ExtDb, prefix: string) { db.connect(); this.db = db; this.prefix = prefix; }
      public fmt(s: string): string { return this.prefix + s; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class CtorDiffSvc {
      readonly [Symbol.toStringTag] = "CtorDiffSvc";
      private db: ExtDb;
      private prefix: string;
      constructor(db: ExtDb, prefix: string) { db.connect(); db.connect(); this.db = db; this.prefix = prefix; }
      public fmt(s: string): string { return this.prefix + s; }
    }`,
    "CtorDiffSvc__fmt",
    1,
    "constructor changed",
  );
  check(
    "direct-class-private-hash-blocked",
    `import { ExtDb } from "./ext_db_stub.js";
    export class HashPrivSvc {
      readonly [Symbol.toStringTag] = "HashPrivSvc";
      private db: ExtDb;
      #secret = 1;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      public read(x: number): number { return x + this.#secret; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class HashPrivSvc {
      readonly [Symbol.toStringTag] = "HashPrivSvc";
      private db: ExtDb;
      #secret = 1;
      constructor(db: ExtDb) { db.connect(); this.db = db; }
      public read(x: number): number { return x + this.#secret; }
    }`,
    "HashPrivSvc__read",
    1,
    "private '#'",
  );
  check(
    "direct-class-opaque-field-blocked",
    `import { ExtDb } from "./ext_db_stub.js";
    export class OpaqueSvc {
      readonly [Symbol.toStringTag] = "OpaqueSvc";
      constructor(private db: ExtDb) {}
      public run(q: string): string { return this.db.query(q); }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class OpaqueSvc {
      readonly [Symbol.toStringTag] = "OpaqueSvc";
      constructor(private db: ExtDb) {}
      public run(q: string): string { return this.db.query(q); }
    }`,
    "OpaqueSvc__run",
    1,
    "cannot synthesize opaque class field",
  );
  check(
    "direct-class-subclass-override-blocked",
    `import { ExtDb } from "./ext_db_stub.js";
    export class BaseFmt {
      readonly [Symbol.toStringTag] = "BaseFmt";
      private db: ExtDb;
      private prefix: string;
      constructor(db: ExtDb, prefix: string) { db.connect(); this.db = db; this.prefix = prefix; }
      protected wrap(s: string): string { return this.prefix + s; }
      public format(s: string): string { return this.wrap(s); }
    }
    export class SubFmt extends BaseFmt {
      protected override wrap(s: string): string { return "SUB:" + s; }
    }`,
    `import { ExtDb } from "./ext_db_stub.js";
    export class BaseFmt {
      readonly [Symbol.toStringTag] = "BaseFmt";
      private db: ExtDb;
      private prefix: string;
      constructor(db: ExtDb, prefix: string) { db.connect(); this.db = db; this.prefix = prefix; }
      protected wrap(s: string): string { return this.prefix + s; }
      public format(s: string): string { return this.wrap(s); }
    }
    export class SubFmt extends BaseFmt {
      protected override wrap(s: string): string { return "SUB:" + s; }
    }`,
    "BaseFmt__format",
    1,
    "overrides called member",
  );

  // 57. Wave 4B Item 2: Generic function fuzzing (`<T>`, `<T extends ...>`, `<T, U>`, `T[]`, `Record<K, V>`, generic aliases)
  check(
    "generic-unconstrained-nullability-catch-bug",
    `export function labelOrDefault<T>(x: T): string {
      return x !== undefined ? String(x) : "none";
    }`,
    `export function labelOrDefault<T>(x: T): string {
      return x != null ? String(x) : "none";
    }`,
    "labelOrDefault",
    2,
    "null",
  );
  check(
    "generic-unconstrained-object-variety-catch-bug",
    `export function isPlainVal<T>(x: T): boolean {
      return x !== null && typeof x === "object" && !Array.isArray(x);
    }`,
    `export function isPlainVal<T>(x: T): boolean {
      return typeof x === "object" && !Array.isArray(x);
    }`,
    "isPlainVal",
    2,
    "null",
  );
  check(
    "generic-constrained-record-catch-bug",
    `export function pickId<T extends { id: number }>(item: T): number {
      return item.id > 0 ? item.id : 0;
    }`,
    `export function pickId<T extends { id: number }>(item: T): number {
      return item.id > 0 ? item.id + 1 : 0;
    }`,
    "pickId",
    2,
  );
  check(
    "generic-constrained-array-catch-bug",
    `export function sumIds<T extends { id: number }>(xs: T[]): number {
      let s = 0;
      for (const x of xs) if (x.id > 0) s += x.id;
      return s;
    }`,
    `export function sumIds<T extends { id: number }>(xs: T[]): number {
      let s = 0;
      for (const x of xs) if (x.id > 0) s += x.id * 2;
      return s;
    }`,
    "sumIds",
    2,
  );
  check(
    "generic-constrained-literal-union-catch-bug",
    `export function tagWeight<T extends "alpha" | "beta">(t: T): number {
      return t === "beta" ? 2 : 1;
    }`,
    `export function tagWeight<T extends "alpha" | "beta">(t: T): number {
      return t === "beta" ? 9 : 1;
    }`,
    "tagWeight",
    2,
    "beta",
  );
  check(
    "generic-record-kv-catch-bug",
    `export function readScore<K extends string, V extends number>(rec: Record<K, V>, key: K): number {
      const v = rec[key];
      return typeof v === "number" ? v : -1;
    }`,
    `export function readScore<K extends string, V extends number>(rec: Record<K, V>, key: K): number {
      const v = rec[key];
      return typeof v === "number" ? v + 10 : -1;
    }`,
    "readScore",
    2,
  );
  check(
    "generic-multi-param-pass",
    `export function pairWithKey<T extends { id: number }, U extends string>(item: T, tag: U): string {
      return tag + ":" + String(item.id);
    }`,
    `export function pairWithKey<T extends { id: number }, U extends string>(item: T, tag: U): string {
      const idStr = String(item.id);
      return tag + ":" + idStr;
    }`,
    "pairWithKey",
    0,
  );
  check(
    "generic-multi-param-catch-bug",
    `export function pairWithKey<T extends { id: number }, U extends string>(item: T, tag: U): string {
      return tag + ":" + String(item.id);
    }`,
    `export function pairWithKey<T extends { id: number }, U extends string>(item: T, tag: U): string {
      return tag + "-" + String(item.id);
    }`,
    "pairWithKey",
    2,
  );
  writeFileSync(
    join(tmp, "generic_box_types.ts"),
    `export interface ValueBox<X> { value: X; active: boolean; }\n`,
  );
  check(
    "generic-imported-alias-box-catch-bug",
    `import type { ValueBox } from "./generic_box_types.js";
    export function readBoxId<T extends { id: number }>(box: ValueBox<T>): number {
      return box.active ? box.value.id : 0;
    }`,
    `import type { ValueBox } from "./generic_box_types.js";
    export function readBoxId<T extends { id: number }>(box: ValueBox<T>): number {
      return box.active ? box.value.id + 5 : 0;
    }`,
    "readBoxId",
    2,
  );

  // 58. Wave 4B Item 3: Monorepo tsconfig.json `extends` + `paths` + `${configDir}` + JSONC in fuzz type resolution
  const monoRoot = join(tmp, "mono_ws");
  mkdirSync(join(monoRoot, "packages", "shared", "src"), { recursive: true });
  mkdirSync(join(monoRoot, "packages", "pkg-a", "src"), { recursive: true });
  writeFileSync(join(monoRoot, "pnpm-workspace.yaml"), `packages:\n  - "packages/*"\n`);
  writeFileSync(
    join(monoRoot, "tsconfig.base.json"),
    `{
  // JSONC monorepo base config with trailing commas and \${configDir}
  "compilerOptions": {
    /* path aliases across packages */
    "paths": {
      "@/*": ["\${configDir}/src/*"],
      "@mono/shared": ["./packages/shared/src/index.ts"],
    },
  },
}
`,
  );
  writeFileSync(
    join(monoRoot, "packages", "shared", "src", "index.ts"),
    `export type SharedTier = "gold" | "silver";\n`,
  );
  writeFileSync(
    join(monoRoot, "packages", "pkg-a", "tsconfig.json"),
    `{
  /* extends base config */
  "extends": "../../tsconfig.base.json",
}
`,
  );
  writeFileSync(
    join(monoRoot, "packages", "pkg-a", "src", "local_types.ts"),
    `export type LocalFlag = "on" | "off";\n`,
  );
  {
    const bPath = join(monoRoot, "packages", "pkg-a", "src", "mono_before.ts");
    const aPath = join(monoRoot, "packages", "pkg-a", "src", "mono_after.ts");
    writeFileSync(
      bPath,
      `import type { SharedTier } from "@mono/shared";
import type { LocalFlag } from "@/local_types";
export function tierScore(t: SharedTier, f: LocalFlag): number {
  return (t === "silver" ? 2 : 1) + (f === "off" ? 10 : 0);
}
`,
    );
    writeFileSync(
      aPath,
      `import type { SharedTier } from "@mono/shared";
import type { LocalFlag } from "@/local_types";
export function tierScore(t: SharedTier, f: LocalFlag): number {
  return (t === "silver" ? 99 : 1) + (f === "off" ? 10 : 0);
}
`,
    );
    const res = spawnSync("node", [cli, "fuzz", bPath, aPath, "--entry", "tierScore", "--timeout-ms", "150"], {
      cwd: repoRoot,
      encoding: "utf8",
    });
    const out = `${res.stdout ?? ""}${res.stderr ?? ""}`;
    if (res.status === 2 && out.includes("silver")) {
      console.log(`PASS (monorepo-tsconfig-extends-configdir-fuzz-catch-bug) — exit ${res.status}, expected 2`);
    } else {
      failures += 1;
      console.log(`FAIL (monorepo-tsconfig-extends-configdir-fuzz-catch-bug) — exit ${res.status}, expected 2\n${out}`);
    }
  }

  // 59. Wave 4B Item 1: Direct class invocation with same-name static + instance method disambiguates instance target cleanly
  check(
    "direct-class-same-name-static-and-instance-disambig",
    `export class DualProbe {
      readonly [Symbol.toStringTag] = "DualProbe";
      constructor(private base: number) {}
      static compute(n: number): number { return n + 100; }
      compute(n: number): number { return this.base + n; }
    }`,
    `export class DualProbe {
      readonly [Symbol.toStringTag] = "DualProbe";
      constructor(private base: number) {}
      static compute(n: number): number { return n + 100; }
      compute(n: number): number { return this.base + n + 7; }
    }`,
    "DualProbe__compute",
    2,
  );

  // 60. Wave 4B Item 1: Direct class instance mutation-before-throw discrepancy is caught via post-call [this] state check
  check(
    "direct-class-mutate-before-throw-caught",
    `export class MutThrow {
      readonly [Symbol.toStringTag] = "MutThrow";
      constructor(public count: number) {}
      fail(n: number): number {
        this.count += n;
        throw new Error("boom");
      }
    }`,
    `export class MutThrow {
      readonly [Symbol.toStringTag] = "MutThrow";
      constructor(public count: number) {}
      fail(n: number): number {
        this.count += n + 1;
        throw new Error("boom");
      }
    }`,
    "MutThrow__fail",
    2,
    "[this]",
  );

  // 61. Wave 4B #598 fix 1a: Direct class readonly instance field initializer change MUST fail closed (never false exit 0)
  check(
    "direct-class-readonly-field-init-changed-blocked",
    `export class ScaleCfg {
      readonly [Symbol.toStringTag] = "ScaleCfg";
      readonly factor = 2;
      scale(x: number): number { return x * this.factor; }
    }`,
    `export class ScaleCfg {
      readonly [Symbol.toStringTag] = "ScaleCfg";
      readonly factor = 3;
      scale(x: number): number { return x * this.factor; }
    }`,
    "ScaleCfg__scale",
    1,
    "instance field initializers changed",
  );

  // 62. Wave 4B #598 fix 1b: Direct class mutable instance field initializer change MUST fail closed
  check(
    "direct-class-mutable-field-init-changed-blocked",
    `export class MutCfg {
      readonly [Symbol.toStringTag] = "MutCfg";
      factor = 2;
      scale(x: number): number { return x * this.factor; }
    }`,
    `export class MutCfg {
      readonly [Symbol.toStringTag] = "MutCfg";
      factor = 3;
      scale(x: number): number { return x * this.factor; }
    }`,
    "MutCfg__scale",
    1,
    "instance field initializers changed",
  );

  // 63. Wave 4B #598 fix 1c: Direct class ctor short-circuit `&&` conditional assignment MUST fail closed
  check(
    "direct-class-ctor-short-circuit-invariant-blocked",
    `export class ShortCtor {
      readonly [Symbol.toStringTag] = "ShortCtor";
      private val: number;
      constructor(x: number, enabled: boolean) {
        this.val = 1;
        enabled && (this.val = x);
      }
      read(): number { return this.val; }
    }`,
    `export class ShortCtor {
      readonly [Symbol.toStringTag] = "ShortCtor";
      private val: number;
      constructor(x: number, enabled: boolean) {
        this.val = 1;
        enabled && (this.val = x);
      }
      read(): number { return this.val + 0; }
    }`,
    "ShortCtor__read",
    1,
    "constructor enforces invariants",
  );

  // 64. Hoisted const RegExp literal table refactor matches inline if-ladder
  check(
    "regexp-table-refactor-equiv",
    `export function detectKind(name: string, ext: string): string {
      if (/^sig[_-]/i.test(name) || /\\.sig$/i.test(ext)) return "signal";
      if (/\\.msk$/i.test(ext)) return "mask";
      if (/^pst[_-]/i.test(name)) return "paste";
      return "other";
    }`,
    `const RULES: readonly (readonly [string, RegExp | null, RegExp | null])[] = [
      ["signal", /^sig[_-]/i, /\\.sig$/i],
      ["mask", null, /\\.msk$/i],
      ["paste", /^pst[_-]/i, null],
    ];
    export function detectKind(name: string, ext: string): string {
      for (const [kind, nameRe, extRe] of RULES) {
        if (nameRe?.test(name) || extRe?.test(ext)) return kind;
      }
      return "other";
    }`,
    "detectKind",
    0,
  );

  // 65. Changed regex pattern in hoisted const table caught by fuzzing
  check(
    "regexp-table-pattern-change-caught",
    `const RULES = [
      { kind: "startsA", re: /^a/ },
      { kind: "digit", re: /\\d/ },
    ];
    export function detect(s: string): string {
      for (const r of RULES) {
        if (r.re.test(s)) return r.kind;
      }
      return "other";
    }`,
    `const RULES = [
      { kind: "startsA", re: /^a$/ },
      { kind: "digit", re: /\\d/ },
    ];
    export function detect(s: string): string {
      for (const r of RULES) {
        if (r.re.test(s)) return r.kind;
      }
      return "other";
    }`,
    "detect",
    2,
  );

  // 66. Swapped rule order in hoisted const RegExp table caught by fuzzing
  check(
    "regexp-table-order-swap-caught",
    `const RULES: readonly (readonly [string, RegExp])[] = [
      ["hasA", /a/],
      ["hasB", /b/],
    ];
    export function detect(s: string): string {
      for (const [k, re] of RULES) {
        if (re.test(s)) return k;
      }
      return "other";
    }`,
    `const RULES: readonly (readonly [string, RegExp])[] = [
      ["hasB", /b/],
      ["hasA", /a/],
    ];
    export function detect(s: string): string {
      for (const [k, re] of RULES) {
        if (re.test(s)) return k;
      }
      return "other";
    }`,
    "detect",
    2,
  );

  // 67. ReturnType<typeof reducer> generates structured record probes and passes equivalent refactor
  check(
    "returntype-generic-reducer-state-equiv",
    `type Reducer<S = any> = (state: S | undefined) => S;
    type LayoutState = { width: number; height: number };
    const layoutReducer: Reducer<LayoutState> = (s = { width: 0, height: 0 }) => s;
    type RootState = { layout: ReturnType<typeof layoutReducer> };
    export function selectSpan(state: RootState): number {
      return state.layout.width + state.layout.height;
    }`,
    `type Reducer<S = any> = (state: S | undefined) => S;
    type LayoutState = { width: number; height: number };
    const layoutReducer: Reducer<LayoutState> = (s = { width: 0, height: 0 }) => s;
    type RootState = { layout: ReturnType<typeof layoutReducer> };
    export function selectSpan(state: RootState): number {
      const { width, height } = state.layout;
      return height + width;
    }`,
    "selectSpan",
    0,
  );

  // 68. ReturnType<typeof reducer> structured record probes catch real selector bug
  check(
    "returntype-generic-reducer-state-bug-caught",
    `type Reducer<S = any> = (state: S | undefined) => S;
    type LayoutState = { width: number; height: number };
    const layoutReducer: Reducer<LayoutState> = (s = { width: 0, height: 0 }) => s;
    type RootState = { layout: ReturnType<typeof layoutReducer> };
    export function selectSpan(state: RootState): number {
      return state.layout.width + state.layout.height;
    }`,
    `type Reducer<S = any> = (state: S | undefined) => S;
    type LayoutState = { width: number; height: number };
    const layoutReducer: Reducer<LayoutState> = (s = { width: 0, height: 0 }) => s;
    type RootState = { layout: ReturnType<typeof layoutReducer> };
    export function selectSpan(state: RootState): number {
      return state.layout.width - state.layout.height;
    }`,
    "selectSpan",
    2,
  );

  // 69. Pure helper inside a .tsx file with JSX component & fragments passes fuzz cleanly
  check(
    "tsx-pure-helper-with-jsx-component-equiv",
    `import React from "react";
    type Align = "left" | "right" | "center";
    export function resolveAnchor(align: Align): string {
      if (align === "left") return "start";
      if (align === "right") return "end";
      return "middle";
    }
    export function Badge({ label, align }: { label: string; align: Align }) {
      const anchor = resolveAnchor(align);
      return (
        <>
          <svg className="badge" data-anchor={anchor}>
            <text textAnchor={anchor}>{label}</text>
          </svg>
        </>
      );
    }`,
    `import React from "react";
    type Align = "left" | "right" | "center";
    export function resolveAnchor(align: Align): string {
      switch (align) {
        case "left":
          return "start";
        case "right":
          return "end";
        default:
          return "middle";
      }
    }
    export function Badge({ label, align }: { label: string; align: Align }) {
      const anchor = resolveAnchor(align);
      return (
        <>
          <svg className="badge" data-anchor={anchor}>
            <text textAnchor={anchor}>{label}</text>
          </svg>
        </>
      );
    }`,
    "resolveAnchor",
    0,
    undefined,
    ".tsx",
  );

  // 70. Semantic bug in pure helper inside a .tsx file with JSX component is caught by fuzz
  check(
    "tsx-pure-helper-with-jsx-component-bug-caught",
    `import React from "react";
    type Align = "left" | "right" | "center";
    export function resolveAnchor(align: Align): string {
      if (align === "left") return "start";
      if (align === "right") return "end";
      return "middle";
    }
    export const Badge = ({ label }: { label: string }) => <div className="badge">{label}</div>;`,
    `import React from "react";
    type Align = "left" | "right" | "center";
    export function resolveAnchor(align: Align): string {
      if (align === "left") return "end";
      if (align === "right") return "end";
      return "middle";
    }
    export const Badge = ({ label }: { label: string }) => <div className="badge">{label}</div>;`,
    "resolveAnchor",
    2,
    "left",
    ".tsx",
  );

  // 71. .ts file importing a pure helper and type from a .tsx file containing JSX passes fuzz cleanly
  writeFileSync(
    join(tmp, "widget_panel.tsx"),
    `import React from "react";
export type PanelTone = "info" | "warn" | "error";
export function toneWeight(tone: PanelTone): number {
  if (tone === "error") return 3;
  if (tone === "warn") return 2;
  return 1;
}
export function PanelCard({ title, tone }: { title: string; tone: PanelTone }) {
  return (
    <section data-weight={toneWeight(tone)}>
      <h3>{title}</h3>
    </section>
  );
}
`,
  );
  check(
    "ts-importing-tsx-helper-and-type-equiv",
    `import { toneWeight, type PanelTone } from "./widget_panel";
    export function scorePanel(tone: PanelTone, count: number): number {
      return toneWeight(tone) * count + count;
    }`,
    `import { toneWeight, type PanelTone } from "./widget_panel";
    export function scorePanel(tone: PanelTone, count: number): number {
      return (toneWeight(tone) + 1) * count;
    }`,
    "scorePanel",
    0,
  );

  // 72. .ts file importing a pure helper and type from a .tsx file catches semantic regression
  check(
    "ts-importing-tsx-helper-and-type-bug-caught",
    `import { toneWeight, type PanelTone } from "./widget_panel";
    export function scorePanel(tone: PanelTone, count: number): number {
      return toneWeight(tone) * count + count;
    }`,
    `import { toneWeight, type PanelTone } from "./widget_panel";
    export function scorePanel(tone: PanelTone, count: number): number {
      return toneWeight(tone) * count;
    }`,
    "scorePanel",
    2,
  );

  // 73. Non-TSX .ts files with legacy angle-bracket type assertions still transpile and fuzz cleanly
  check(
    "non-tsx-angle-bracket-assertion-equiv",
    `export function addOne(x: number): number {
      const v = <number>x;
      return v + 1;
    }`,
    `export function addOne(x: number): number {
      return 1 + <number>x;
    }`,
    "addOne",
    0,
  );

  // 74. boolean | 'literal' indexed access union refactor passes fuzzing
  check(
    "bool-literal-union-indexed-access-equiv",
    `export interface FetchCfg { mode?: boolean | "local-only"; }
    export function normalizeMode(mode: FetchCfg["mode"]): true | false | "local-only" {
      if (mode === true || mode === false || mode === "local-only") return mode;
      return "local-only";
    }`,
    `export interface FetchCfg { mode?: boolean | "local-only"; }
    export function normalizeMode(mode: FetchCfg["mode"]): true | false | "local-only" {
      if (mode !== true && mode !== false && mode !== "local-only") return "local-only";
      return mode;
    }`,
    "normalizeMode",
    0,
  );

  // 75. boolean | 'literal' bug dropping `false` is caught by fuzzing
  check(
    "bool-literal-union-false-drop-caught",
    `export interface FetchCfg { mode?: boolean | "local-only"; }
    export function normalizeMode(mode: FetchCfg["mode"]): true | false | "local-only" {
      if (mode === true || mode === false || mode === "local-only") return mode;
      return "local-only";
    }`,
    `export interface FetchCfg { mode?: boolean | "local-only"; }
    export function normalizeMode(mode: FetchCfg["mode"]): true | false | "local-only" {
      if (mode === true || mode === "local-only") return mode;
      return "local-only";
    }`,
    "normalizeMode",
    2,
  );

  // 76. boolean | 'literal' bug mishandling untyped non-matching string is caught by fuzzing
  check(
    "bool-literal-union-extra-string-caught",
    `export interface FetchCfg { mode?: boolean | "local-only"; }
    export function normalizeMode(mode: FetchCfg["mode"]): true | false | "local-only" {
      if (mode === true || mode === false || mode === "local-only") return mode;
      return "local-only";
    }`,
    `export interface FetchCfg { mode?: boolean | "local-only"; }
    export function normalizeMode(mode: FetchCfg["mode"]): true | false | "local-only" {
      if (typeof mode === "boolean" || typeof mode === "string") return mode as true | false | "local-only";
      return "local-only";
    }`,
    "normalizeMode",
    2,
  );

  // 77. Static-init Uint8Array lookup table bug is caught by fuzzing
  check(
    "static-init-uint8array-bug-caught",
    `const WEIGHTS = { a: 7, h: 1 };
    const weightsByCode = new Uint8Array(128);
    for (const [k, v] of Object.entries(WEIGHTS)) {
      const c = k.charCodeAt(0);
      weightsByCode[c] = v;
      weightsByCode[c - 32] = v;
    }
    export function lookupWeight(s: string): number {
      return weightsByCode[s.charCodeAt(0)] ?? 0;
    }`,
    `const WEIGHTS = { a: 7, h: 1 };
    const weightsByCode = new Uint8Array(128);
    for (const [k, v] of Object.entries(WEIGHTS)) {
      const c = k.charCodeAt(0);
      weightsByCode[c] = v;
    }
    export function lookupWeight(s: string): number {
      return weightsByCode[s.charCodeAt(0)] ?? 0;
    }`,
    "lookupWeight",
    2,
  );
} finally {
  rmSync(tmp, { recursive: true, force: true });
}

console.log(failures === 0 ? "\nAll fuzz checks passed." : `\n${failures} fuzz check(s) FAILED.`);
process.exit(failures === 0 ? 0 : 1);
