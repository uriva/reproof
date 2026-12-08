// `reproof check`: the CI policy gate.
//
//   reproof check [--config reproof.config.json] --base <git-ref>
//                 --author <login-or-email> [--author-email <email>]
//                 [--timeout <seconds per proof attempt>]
//
// For every check in the config, the "before" version is read from git at
// --base (`git show <base>:<path>`) and compared with the working-tree file.
// Policy (see policy.ts): proven refactors pass for everyone; anything else
// passes only for authors in `allowedNonRefactorAuthors` (or anyone, when
// the check sets allowInconclusive and the change is merely unproven).
//
// Exit codes: 0 = all policies satisfied, 2 = a policy was violated,
//             1 = usage/config/git error.
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import { resolve } from "node:path";
import { formatValue } from "./counterexample.js";
import { authorMatches, ConfigError, parseConfig, type PolicyCheck } from "./policy.js";
import { findLeanCwd, provePair, type ProveResult } from "./prove.js";

interface CheckArgs {
  configPath: string;
  base?: string;
  identities: string[];
  timeoutSec: number;
}

function parseCheckArgs(argv: string[]): CheckArgs {
  let configPath = "reproof.config.json";
  let base: string | undefined;
  let timeoutSec = 30;
  const identities: string[] = [];
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i]!;
    if (a === "--config") configPath = argv[++i] ?? configPath;
    else if (a === "--base") base = argv[++i];
    else if (a === "--author" || a === "--author-email") {
      const v = argv[++i];
      if (v) identities.push(v);
    } else if (a === "--timeout") timeoutSec = Number(argv[++i]);
    else {
      console.error(`reproof check: unknown argument '${a}'`);
      console.error("usage: reproof check [--config reproof.config.json] --base <git-ref> --author <login-or-email> [--author-email <email>] [--timeout SECONDS]");
      process.exit(1);
    }
  }
  if (!base) {
    console.error("reproof check: --base <git-ref> is required (e.g. the PR base SHA or origin/main)");
    process.exit(1);
  }
  if (!Number.isFinite(timeoutSec) || timeoutSec <= 0) {
    console.error("reproof check: --timeout must be a positive number of seconds");
    process.exit(1);
  }
  return { configPath, base, identities, timeoutSec };
}

function gitShow(cwd: string, base: string, path: string): string | null {
  const res = spawnSync("git", ["-C", cwd, "show", `${base}:${path}`], {
    encoding: "utf8",
    maxBuffer: 10 * 1024 * 1024,
  });
  if (res.error || res.status !== 0) return null;
  return res.stdout;
}

type Outcome =
  | { kind: "pass"; reason: string }
  | { kind: "fail"; reason: string };

function evaluate(check: PolicyCheck, identities: string[], result: ProveResult): Outcome {
  const who = identities.join(", ") || "(no --author given)";
  const allowed = check.allowedNonRefactorAuthors;
  const authorised = authorMatches(allowed, identities);
  const allowedList = allowed.length ? allowed.join(", ") : "nobody";

  switch (result.verdict) {
    case "proven":
      return { kind: "pass", reason: `proven pure refactor — allowed for anyone (${result.detail})` };
    case "refuted": {
      const cx = result.counterexample
        ? ` Counterexample: ${check.entry}(${result.counterexample.args.map(formatValue).join(", ")}): before = ${formatValue(result.counterexample.oldValue)}, after = ${formatValue(result.counterexample.newValue)}.`
        : ` ${result.detail}.`;
      if (authorised) {
        return { kind: "pass", reason: `behaviour change by ${who}, who is in allowedNonRefactorAuthors.${cx}` };
      }
      return {
        kind: "fail",
        reason: `behaviour change by ${who}, who is not in allowedNonRefactorAuthors [${allowedList}].${cx}` +
          ` Either make this change a pure refactor, or get a listed author to land it.`,
      };
    }
    default: {
      // inconclusive | unsupported: not proven, not (yet) refuted.
      const label = result.verdict === "unsupported" ? `outside the provable subset (${result.detail})` : "unproven (no proof found, no counterexample in the searched domain)";
      if (check.allowInconclusive) {
        return { kind: "pass", reason: `unproven change allowed by allowInconclusive — ${label}` };
      }
      if (authorised) {
        return { kind: "pass", reason: `unproven change by ${who}, who is in allowedNonRefactorAuthors — ${label}` };
      }
      return {
        kind: "fail",
        reason: `unproven change by ${who}, who is not in allowedNonRefactorAuthors [${allowedList}] — ${label}.` +
          ` Not proven means not a verified refactor: either shrink the change into the provable subset, or get a listed author to land it.`,
      };
    }
  }
}

export function checkMain(argv: string[]): number {
  const args = parseCheckArgs(argv);
  const cwd = process.cwd();

  let configText: string;
  try {
    configText = readFileSync(resolve(cwd, args.configPath), "utf8");
  } catch {
    console.error(`reproof check: could not read config '${args.configPath}' (run from the repo root, or pass --config)`);
    return 1;
  }
  let config;
  try {
    config = parseConfig(configText, args.configPath);
  } catch (e) {
    console.error(`reproof check: ${e instanceof ConfigError ? e.message : String(e)}`);
    return 1;
  }

  // Fail fast if --base does not resolve at all.
  const baseProbe = spawnSync("git", ["-C", cwd, "rev-parse", "--verify", `${args.base}^{commit}`], { encoding: "utf8" });
  if (baseProbe.error || baseProbe.status !== 0) {
    console.error(`reproof check: --base '${args.base}' is not a commit in this repo (git rev-parse failed)`);
    return 1;
  }

  const leanCwd = findLeanCwd(cwd);
  let failures = 0;
  let errors = 0;

  for (const check of config.checks) {
    const label = `${check.path} (${check.entry})`;
    const afterFsPath = resolve(cwd, check.path);
    const beforeText = gitShow(cwd, args.base!, check.path);

    if (beforeText === null && !existsSync(afterFsPath)) {
      errors += 1;
      console.log(`✗ ${label}: ERROR — file exists neither at base '${args.base}' nor in the working tree; fix the config path`);
      continue;
    }

    let result: ProveResult;
    if (beforeText === null) {
      result = { verdict: "refuted", detail: "new file (nothing at base to prove against)" };
    } else if (!existsSync(afterFsPath)) {
      result = { verdict: "refuted", detail: "file deleted" };
    } else {
      const afterText = readFileSync(afterFsPath, "utf8");
      if (afterText === beforeText) {
        console.log(`✓ ${label}: unchanged since ${args.base} — pass`);
        continue;
      }
      try {
        result = provePair(beforeText, afterText, `${args.base}:${check.path}`, check.path, check.entry, {
          timeoutMs: args.timeoutSec * 1000,
          leanCwd,
          counterexample: true,
        });
      } catch (e) {
        errors += 1;
        console.log(`✗ ${label}: ERROR — ${e instanceof Error ? e.message : String(e)}`);
        continue;
      }
    }

    const outcome = evaluate(check, args.identities, result);
    if (outcome.kind === "pass") {
      console.log(`✓ ${label}: ${outcome.reason}`);
    } else {
      failures += 1;
      console.log(`✗ ${label}: POLICY VIOLATION — ${outcome.reason}`);
    }
  }

  if (errors > 0) {
    console.log(`\nreproof check: FAIL (${errors} error(s))`);
    return 1;
  }
  if (failures > 0) {
    console.log(`\nreproof check: FAIL (${failures} policy violation(s))`);
    return 2;
  }
  console.log(`\nreproof check: PASS — all ${config.checks.length} check(s) satisfy their policy`);
  return 0;
}
