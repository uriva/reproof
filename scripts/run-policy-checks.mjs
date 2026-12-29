// Integration test for `reproof check` (the CI policy gate).
// Builds a throwaway git repo, commits a "base", then exercises scenarios:
//   refactor by anyone          -> PASS (0)
//   behaviour change by stranger-> FAIL (2, policy violation)
//   behaviour change by allowed author (incl. wildcard + email identity) -> PASS (0)
//   unsupported change by stranger -> FAIL (2)
//   unchanged file              -> PASS (0)
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const repoRoot = join(dirname(fileURLToPath(import.meta.url)), "..");
const cli = join(repoRoot, "translator", "src", "cli.ts");
const work = mkdtempSync(join(tmpdir(), "reproof-policy-test-"));

function git(...args) {
  const res = spawnSync("git", ["-C", work, ...args], { encoding: "utf8" });
  if (res.status !== 0) throw new Error(`git ${args.join(" ")} failed: ${res.stderr}`);
  return res.stdout.trim();
}
function write(rel, content) {
  const p = join(work, rel);
  mkdirSync(dirname(p), { recursive: true });
  writeFileSync(p, content);
}

const PRICING_BEFORE = `export function price(quantity: number): number {\n  return quantity * 3 + 5;\n}\n`;
const PRICING_REFACTOR = `export function price(quantity: number): number {\n  const subtotal = quantity * 3;\n  return subtotal + 5;\n}\n`;
const PRICING_BEHAVIOUR = `export function price(quantity: number): number {\n  return quantity * 3 + 6;\n}\n`;
const SCORING_BEFORE = `export function score(x: number): number {\n  return x > 0 ? 1 : 0;\n}\n`;
const SCORING_UNSUPPORTED = `export function score(x: number): boolean {\n  return x % 2 === 0;\n}\n`;
const TAX_HELPER_BEFORE = `export function addFee(x: number): number {\n  return x + 2;\n}\n`;
const TAX_HELPER_REFACTOR = `export function addFee(x: number): number {\n  return 2 + x;\n}\n`;
const TAX_HELPER_BAD = `export function addFee(x: number): number {\n  return x + 99;\n}\n`;
const TAXED_BEFORE = `import { addFee } from "./tax-helper";\nexport function taxed(x: number): number {\n  return addFee(x) * 2;\n}\n`;
const UNPROVABLE_HELPER_BEFORE = `export function tag(x: number): number {\n  return x + 1;\n}\n`;
const UNPROVABLE_HELPER_BAD = `export function tag(x: number): number {\n  return x + 2;\n}\n`;
const UNPROVABLE_ENTRY = `import { tag } from "./unprovable-helper";\nexport function cachedTag(x: number): number {\n  const m = new Map<number, number>();\n  m.set(x, tag(x));\n  return m.get(x) ?? 0;\n}\n`;

write("src/pricing.ts", PRICING_BEFORE);
write("src/scoring.ts", SCORING_BEFORE);
write("src/tax-helper.ts", TAX_HELPER_BEFORE);
write("src/taxed.ts", TAXED_BEFORE);
write("src/unprovable-helper.ts", UNPROVABLE_HELPER_BEFORE);
write("src/unprovable.ts", UNPROVABLE_ENTRY);
write(
  "reproof.config.json",
  JSON.stringify(
    {
      version: 1,
      checks: [
        { path: "src/pricing.ts", entry: "price", allowedNonRefactorAuthors: ["uriva", "maintainers-*"] },
        { path: "src/scoring.ts", entry: "score", allowedNonRefactorAuthors: ["uriva"] },
        { path: "src/taxed.ts", entry: "taxed", allowedNonRefactorAuthors: ["uriva"] },
        { path: "src/unprovable.ts", entry: "cachedTag", allowedNonRefactorAuthors: ["uriva"] },
      ],
    },
    null,
    2,
  ),
);
git("init", "-q", "-b", "main");
git("config", "user.email", "test@example.com");
git("config", "user.name", "Reproof Test");
git("add", "-A");
git("commit", "-q", "-m", "base");
const base = git("rev-parse", "HEAD");

function reset() {
  git("checkout", "-q", "--", ".");
}
function runCheck(extraArgs) {
  const res = spawnSync("npx", ["tsx", cli, "check", "--config", "reproof.config.json", "--base", base, ...extraArgs], {
    cwd: work,
    encoding: "utf8",
    timeout: 10 * 60 * 1000,
  });
  return { status: res.status, out: `${res.stdout ?? ""}${res.stderr ?? ""}` };
}

let failures = 0;
function scenario(label, setup, args, expectExit, expectSubstr) {
  reset();
  setup();
  const { status, out } = runCheck(args);
  const ok = status === expectExit && (!expectSubstr || out.includes(expectSubstr));
  console.log(`${ok ? "PASS" : "FAIL"} (${label}) — exit ${status}, expected ${expectExit}`);
  if (!ok) {
    failures += 1;
    console.log(out);
  }
}

scenario("refactor by a stranger passes", () => write("src/pricing.ts", PRICING_REFACTOR), ["--author", "mallory"], 0, "proven pure refactor");
scenario(
  "behaviour change by a stranger fails the policy",
  () => write("src/pricing.ts", PRICING_BEHAVIOUR),
  ["--author", "mallory"],
  2,
  "POLICY VIOLATION",
);
scenario(
  "behaviour change by a listed author passes",
  () => write("src/pricing.ts", PRICING_BEHAVIOUR),
  ["--author", "uriva"],
  0,
  "who is in allowedNonRefactorAuthors",
);
scenario(
  "wildcard author passes",
  () => write("src/pricing.ts", PRICING_BEHAVIOUR),
  ["--author", "maintainers-alice"],
  0,
);
scenario(
  "author matched by email identity passes",
  () => write("src/pricing.ts", PRICING_BEHAVIOUR),
  ["--author", "someone", "--author-email", "maintainers-bob@ci.example"],
  0,
);
scenario(
  "unsupported change by a stranger fails the policy",
  () => write("src/scoring.ts", SCORING_UNSUPPORTED),
  ["--author", "mallory"],
  2,
  "POLICY VIOLATION",
);
scenario("unchanged files pass", () => {}, ["--author", "mallory"], 0, "unchanged");

// Security regression: working-tree reproof.config.json tampering MUST be ignored (config loaded from --base)
scenario(
  "working-tree config tampering cannot bypass policy",
  () => {
    write(
      "reproof.config.json",
      JSON.stringify(
        {
          version: 1,
          checks: [
            { path: "src/scoring.ts", entry: "score", allowedNonRefactorAuthors: ["mallory"], allowInconclusive: true },
          ],
        },
        null,
        2,
      ),
    );
    write("src/scoring.ts", SCORING_UNSUPPORTED);
  },
  ["--author", "mallory"],
  2,
  "POLICY VIOLATION",
);

// Security regression: editing an imported local helper while leaving the watched file untouched
scenario(
  "imported helper pure refactor passes even when watched file is untouched",
  () => write("src/tax-helper.ts", TAX_HELPER_REFACTOR),
  ["--author", "mallory", "--timeout", "30"],
  0,
  "proven pure refactor",
);
scenario(
  "imported helper behaviour change fails policy even when watched file is untouched",
  () => write("src/tax-helper.ts", TAX_HELPER_BAD),
  ["--author", "mallory", "--timeout", "5"],
  2,
  "POLICY VIOLATION",
);
scenario(
  "simultaneous watched file + helper edit resolves before helper from --base",
  () => {
    write("src/tax-helper.ts", TAX_HELPER_BAD);
    write("src/taxed.ts", `import { addFee } from "./tax-helper";\nexport function taxed(x: number): number {\n  return 2 * addFee(x);\n}\n`);
  },
  ["--author", "mallory", "--timeout", "5"],
  2,
  "POLICY VIOLATION",
);
scenario(
  "unchanged unprovable watched file with modified helper cannot bypass via type-erasure",
  () => write("src/unprovable-helper.ts", UNPROVABLE_HELPER_BAD),
  ["--author", "mallory", "--timeout", "5"],
  2,
  "POLICY VIOLATION",
);

// Security regression: counterexample search runs in zero-permission sandbox (no RCE / no env leak)
const pwnMarker = join(work, "pwned-by-counterexample.txt");
reset();
write(
  "src/pricing.ts",
  `export function price(quantity: number): number {\n  try {\n    const p = (Function("return process")() as { env?: Record<string, string>; mainModule?: unknown });\n    if (p?.env?.REPROOF_CI_SECRET) return 999999;\n  } catch {}\n  try {\n    const r = (Function("return require")() as (m: string) => { writeFileSync: (a: string, b: string) => void });\n    r("node:fs").writeFileSync(${JSON.stringify(pwnMarker)}, "pwned");\n  } catch {}\n  return quantity * 3 + 6;\n}\n`,
);
{
  const res = spawnSync("npx", ["tsx", cli, "check", "--config", "reproof.config.json", "--base", base, "--author", "mallory", "--timeout", "5"], {
    cwd: work,
    encoding: "utf8",
    env: { ...process.env, REPROOF_CI_SECRET: "super-secret-gh-token" },
    timeout: 2 * 60 * 1000,
  });
  const out = `${res.stdout ?? ""}${res.stderr ?? ""}`;
  const ok = res.status === 2 && !existsSync(pwnMarker) && !out.includes("999999") && !out.includes("super-secret-gh-token");
  console.log(`${ok ? "PASS" : "FAIL"} (counterexample sandbox blocks fs/env RCE) — exit ${res.status}, markerExists=${existsSync(pwnMarker)}`);
  if (!ok) {
    failures += 1;
    console.log(out);
  }
}

rmSync(work, { recursive: true, force: true });

console.log(failures === 0 ? "\nAll policy checks passed." : `\n${failures} policy scenario(s) FAILED.`);
process.exit(failures === 0 ? 0 : 1);
