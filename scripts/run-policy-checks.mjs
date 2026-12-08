// Integration test for `reproof check` (the CI policy gate).
// Builds a throwaway git repo, commits a "base", then exercises scenarios:
//   refactor by anyone          -> PASS (0)
//   behaviour change by stranger-> FAIL (2, policy violation)
//   behaviour change by allowed author (incl. wildcard + email identity) -> PASS (0)
//   unsupported change by stranger -> FAIL (2)
//   unchanged file              -> PASS (0)
import { spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, writeFileSync } from "node:fs";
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

write("src/pricing.ts", PRICING_BEFORE);
write("src/scoring.ts", SCORING_BEFORE);
write(
  "reproof.config.json",
  JSON.stringify(
    {
      version: 1,
      checks: [
        { path: "src/pricing.ts", entry: "price", allowedNonRefactorAuthors: ["uriva", "maintainers-*"] },
        { path: "src/scoring.ts", entry: "score", allowedNonRefactorAuthors: ["uriva"] },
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

console.log(failures === 0 ? "\nAll policy checks passed." : `\n${failures} policy scenario(s) FAILED.`);
process.exit(failures === 0 ? 0 : 1);
