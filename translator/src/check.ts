// `reproof check`: the CI policy gate.
//
//   reproof check [--config reproof.config.json] --base <git-ref>
//                 --author <login-or-email> [--author-email <email>]
//                 [--timeout <seconds per proof attempt>] [--no-counterexample]
//
// Security properties enforced by the gate:
//   - The policy config (`--config`) is ALWAYS loaded from the trusted `--base`
//     commit (`git show <base>:<path>`), never from the untrusted PR working tree.
//   - Transitive local imports (relative imports and tsconfig `paths`/`baseUrl`
//     aliases) are diffed between `--base` and the working tree so an unchanged
//     watched entry file cannot bypass the gate via an edited imported helper.
//   - `before` resolution uses `createGitFileReader(cwd, base)` so `before`
//     never leaks working-tree helper edits.
//   - Counterexample evaluation (when enabled) runs strictly inside a
//     zero-permission `node --permission` subprocess with `env: {}`.
//
// Exit codes: 0 = all policies satisfied, 2 = a policy was violated,
//             1 = usage/config/git error.
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import { dirname, isAbsolute, relative, resolve, sep } from "node:path";
import ts from "typescript";
import { formatValue } from "./counterexample.js";
import { createGitFileReader } from "./diff-extract.js";
import { authorMatches, ConfigError, parseConfig, type PolicyCheck } from "./policy.js";
import { findLeanCwd, provePair, type ProveResult } from "./prove.js";
import {
  isRelativeSpecifier,
  readDiskTsFile,
  resolveTsModuleFile,
  type VirtualFileReader,
} from "./resolve-types.js";

interface CheckArgs {
  configPath: string;
  base?: string;
  identities: string[];
  timeoutSec: number;
  counterexample: boolean;
}

function parseCheckArgs(argv: string[]): CheckArgs {
  let configPath = "reproof.config.json";
  let base: string | undefined;
  let timeoutSec = 30;
  let counterexample = true;
  const identities: string[] = [];
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i]!;
    if (a === "--config") configPath = argv[++i] ?? configPath;
    else if (a === "--base") base = argv[++i];
    else if (a === "--author" || a === "--author-email") {
      const v = argv[++i];
      if (v) identities.push(v);
    } else if (a === "--timeout") timeoutSec = Number(argv[++i]);
    else if (a === "--no-counterexample") counterexample = false;
    else {
      console.error(`reproof check: unknown argument '${a}'`);
      console.error(
        "usage: reproof check [--config reproof.config.json] --base <git-ref> --author <login-or-email> [--author-email <email>] [--timeout SECONDS] [--no-counterexample]",
      );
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
  return { configPath, base, identities, timeoutSec, counterexample };
}

function gitShow(cwd: string, base: string, repoRelPath: string): string | null {
  const res = spawnSync("git", ["-C", cwd, "show", `${base}:${repoRelPath}`], {
    encoding: "utf8",
    maxBuffer: 10 * 1024 * 1024,
  });
  if (res.error || res.status !== 0) return null;
  return res.stdout;
}

function getGitRoot(cwd: string): string {
  const res = spawnSync("git", ["-C", cwd, "rev-parse", "--show-toplevel"], { encoding: "utf8" });
  if (res.error || res.status !== 0 || !res.stdout.trim()) return resolve(cwd);
  return resolve(res.stdout.trim());
}

function toRepoRelPath(gitRoot: string, cwd: string, rawPath: string): string | null {
  const abs = resolve(cwd, rawPath);
  const rel = relative(gitRoot, abs).split(sep).join("/");
  if (!rel || rel === ".." || rel.startsWith("../") || isAbsolute(rel)) return null;
  return rel;
}

function extractModuleSpecifiers(sourceText: string, filePath: string): string[] {
  const sf = ts.createSourceFile(filePath, sourceText, ts.ScriptTarget.Latest, false);
  const specs = new Set<string>();
  const visit = (node: ts.Node): void => {
    if (ts.isImportDeclaration(node) && ts.isStringLiteral(node.moduleSpecifier)) {
      specs.add(node.moduleSpecifier.text);
    } else if (ts.isExportDeclaration(node) && node.moduleSpecifier && ts.isStringLiteral(node.moduleSpecifier)) {
      specs.add(node.moduleSpecifier.text);
    } else if (
      ts.isImportEqualsDeclaration(node) &&
      ts.isExternalModuleReference(node.moduleReference) &&
      ts.isStringLiteral(node.moduleReference.expression)
    ) {
      specs.add(node.moduleReference.expression.text);
    } else if (
      ts.isCallExpression(node) &&
      ((ts.isIdentifier(node.expression) && node.expression.text === "require") ||
        node.expression.kind === ts.SyntaxKind.ImportKeyword) &&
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

function resolveAnyLocalModule(
  fromDir: string,
  spec: string,
  readFile: VirtualFileReader,
): { filePath: string; text: string } | undefined {
  const tsHit = resolveTsModuleFile([fromDir], spec, readFile, { allowDeclFiles: true });
  if (tsHit) return tsHit;
  if (isRelativeSpecifier(spec)) {
    const base = resolve(fromDir, spec);
    const candidates = [
      base,
      `${base}.js`,
      `${base}.mjs`,
      `${base}.cjs`,
      `${base}.json`,
      resolve(base, "index.js"),
      resolve(base, "index.mjs"),
      resolve(base, "index.cjs"),
    ];
    for (const c of candidates) {
      const text = readFile(c);
      if (text !== null) return { filePath: c, text };
    }
  }
  return undefined;
}

/** Collect the transitive closure of local (relative or tsconfig-aliased) files
 *  imported by `entryAbsPath` using `readFile`. */
function collectTransitiveLocalDeps(
  entryAbsPath: string,
  entryText: string,
  readFile: VirtualFileReader,
): Map<string, string> {
  const deps = new Map<string, string>();
  const visited = new Set<string>([resolve(entryAbsPath)]);
  const queue: Array<{ absPath: string; text: string }> = [{ absPath: resolve(entryAbsPath), text: entryText }];

  while (queue.length > 0) {
    const cur = queue.shift()!;
    if (cur.absPath.endsWith(".json")) continue;
    const fromDir = dirname(cur.absPath);
    for (const spec of extractModuleSpecifiers(cur.text, cur.absPath)) {
      const hit = resolveAnyLocalModule(fromDir, spec, readFile);
      if (!hit) continue;
      const depAbs = resolve(hit.filePath);
      if (visited.has(depAbs)) continue;
      visited.add(depAbs);
      deps.set(depAbs, hit.text);
      queue.push({ absPath: depAbs, text: hit.text });
    }
  }
  return deps;
}

function depMapsEqual(a: Map<string, string>, b: Map<string, string>): boolean {
  if (a.size !== b.size) return false;
  for (const [k, v] of a) {
    if (!b.has(k) || b.get(k) !== v) return false;
  }
  return true;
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
      const label =
        result.verdict === "unsupported"
          ? `outside the provable subset (${result.detail})`
          : "unproven (no proof found, no counterexample in the searched domain)";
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

  // Fail fast if --base does not resolve at all (validated BEFORE reading config).
  const baseProbe = spawnSync("git", ["-C", cwd, "rev-parse", "--verify", `${args.base}^{commit}`], { encoding: "utf8" });
  if (baseProbe.error || baseProbe.status !== 0) {
    console.error(`reproof check: --base '${args.base}' is not a commit in this repo (git rev-parse failed)`);
    return 1;
  }

  const gitRoot = getGitRoot(cwd);
  const configRepoRel = toRepoRelPath(gitRoot, cwd, args.configPath);
  if (!configRepoRel) {
    console.error(`reproof check: --config '${args.configPath}' must point to a file inside the git repository`);
    return 1;
  }

  // Always load the policy config from the trusted `--base` commit, NEVER from
  // the untrusted PR working tree (prevents PRs from weakening policy checks).
  const configText = gitShow(gitRoot, args.base!, configRepoRel);
  if (configText === null) {
    console.error(
      `reproof check: could not read config '${configRepoRel}' from base '${args.base}' (policy config must exist in --base)`,
    );
    return 1;
  }

  let config;
  try {
    config = parseConfig(configText, `${args.base}:${configRepoRel}`);
  } catch (e) {
    console.error(`reproof check: ${e instanceof ConfigError ? e.message : String(e)}`);
    return 1;
  }

  const leanCwd = findLeanCwd(cwd);
  const beforeReadFile = createGitFileReader(cwd, args.base!);
  const afterReadFile = readDiskTsFile;
  let failures = 0;
  let errors = 0;

  for (const check of config.checks) {
    const label = `${check.path} (${check.entry})`;
    const checkRepoRel = toRepoRelPath(gitRoot, cwd, check.path);
    if (!checkRepoRel) {
      errors += 1;
      console.log(`✗ ${label}: ERROR — check path '${check.path}' escapes the repository root`);
      continue;
    }
    const afterFsPath = resolve(gitRoot, checkRepoRel);
    const beforeText = gitShow(gitRoot, args.base!, checkRepoRel);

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
      const beforeDeps = collectTransitiveLocalDeps(afterFsPath, beforeText, beforeReadFile);
      const afterDeps = collectTransitiveLocalDeps(afterFsPath, afterText, afterReadFile);
      const depsChanged = !depMapsEqual(beforeDeps, afterDeps);

      if (afterText === beforeText && !depsChanged) {
        console.log(`✓ ${label}: unchanged since ${args.base} — pass`);
        continue;
      }
      try {
        result = provePair(beforeText, afterText, afterFsPath, afterFsPath, check.entry, {
          timeoutMs: args.timeoutSec * 1000,
          leanCwd,
          counterexample: args.counterexample,
          beforeReadFile,
          afterReadFile,
          allowTypeErasure: !depsChanged,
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
