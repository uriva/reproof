// reproof CLI: reprove that a TS commit is a pure refactor.
//
//   reproof BEFORE.ts AFTER.ts --entry <fnName> [--out generated/CurrentProof.lean]
//                                [--timeout <seconds per proof attempt>]
//                                [--no-counterexample]
//
// Exit codes:
//   0  proven: Lean checked ∀ args, old(args) = new(args) for the v1 subset
//   2  refuted: a concrete counterexample input was found (behaviour changed),
//      or the entry signature itself changed
//   3  inconclusive: no proof found and no counterexample in the searched domain
//   1  error: unsupported TS construct, missing Lean, bad arguments, ...
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { findCounterexample, formatValue } from "./counterexample.js";
import { buildLeanFile, proofCandidates, runLean } from "./proof.js";
import { listTopLevelFunctions, TranslateError, translateSource } from "./translate.js";

interface Args {
  before: string;
  after: string;
  entry?: string;
  out: string;
  timeoutSec: number;
  counterexample: boolean;
}

function parseArgs(argv: string[]): Args {
  const positional: string[] = [];
  let entry: string | undefined;
  let out: string | undefined;
  let timeoutSec = 30;
  let counterexample = true;
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i]!;
    if (a === "--entry") entry = argv[++i];
    else if (a === "--out") out = argv[++i];
    else if (a === "--timeout") timeoutSec = Number(argv[++i]);
    else if (a === "--no-counterexample") counterexample = false;
    else if (a === "--help" || a === "-h") {
      console.log("usage: reproof BEFORE.ts AFTER.ts --entry <fnName> [--out PATH] [--timeout SECONDS] [--no-counterexample]");
      process.exit(0);
    } else positional.push(a);
  }
  if (positional.length !== 2) {
    console.error("usage: reproof BEFORE.ts AFTER.ts --entry <fnName> [--out PATH] [--timeout SECONDS] [--no-counterexample]");
    process.exit(1);
  }
  if (!Number.isFinite(timeoutSec) || timeoutSec <= 0) {
    console.error("--timeout must be a positive number of seconds");
    process.exit(1);
  }
  return { before: positional[0]!, after: positional[1]!, entry, out: out ?? join("generated", "CurrentProof.lean"), timeoutSec, counterexample };
}

function findRepoRoot(start: string): string {
  let dir = resolve(start);
  for (;;) {
    if (existsSync(join(dir, "lean-toolchain")) || existsSync(join(dir, "lakefile.lean"))) return dir;
    const parent = dirname(dir);
    if (parent === dir) return resolve(start);
    dir = parent;
  }
}

function main(): number {
  const args = parseArgs(process.argv.slice(2));
  const beforeText = readFileSync(args.before, "utf8");
  const afterText = readFileSync(args.after, "utf8");

  let entry = args.entry;
  if (!entry) {
    const beforeNames = listTopLevelFunctions(beforeText, args.before);
    const afterNames = new Set(listTopLevelFunctions(afterText, args.after));
    const common = beforeNames.filter((n) => afterNames.has(n));
    if (common.length === 1) entry = common[0]!;
    else {
      console.error(`--entry is required (could not infer a unique common function; common: ${common.join(", ") || "none"})`);
      return 1;
    }
  }

  let oldUnit, newUnit;
  try {
    oldUnit = translateSource(beforeText, args.before, "old_", entry);
    newUnit = translateSource(afterText, args.after, "new_", entry);
  } catch (e) {
    if (e instanceof TranslateError) {
      console.error(`✗ not in the provable subset:\n  ${e.message}`);
      return 1;
    }
    throw e;
  }

  const o = oldUnit.entry;
  const n = newUnit.entry;
  const sigOf = (params: { type: string }[], ret: string) => `(${params.map((p) => p.type).join(", ")}) => ${ret}`;
  if (o.params.length !== n.params.length || o.params.some((p, i) => p.type !== n.params[i]!.type) || o.returnType !== n.returnType) {
    console.error(
      `✗ NOT a pure refactor: the signature of '${entry}' changed.\n  before: ${sigOf(o.params, o.returnType)}\n  after:  ${sigOf(n.params, n.returnType)}`,
    );
    return 2;
  }

  const cwd = findRepoRoot(process.cwd());
  const outPath = resolve(cwd, args.out);
  mkdirSync(dirname(outPath), { recursive: true });

  const candidates = proofCandidates(oldUnit, newUnit);
  console.log(`reproof: proving ${o.leanName} = ${n.leanName} (${candidates.length} proof attempts, ${args.timeoutSec}s each)`);
  for (const [i, proofBody] of candidates.entries()) {
    writeFileSync(outPath, buildLeanFile(oldUnit, newUnit, proofBody));
    let run;
    try {
      run = runLean(outPath, cwd, args.timeoutSec * 1000);
    } catch (e) {
      console.error(`✗ ${e instanceof Error ? e.message : String(e)}`);
      return 1;
    }
    if (run.ok) {
      console.log(`\n✓ PROVEN pure refactor: ∀ ${o.params.map((p) => `(${p.leanName} : ${p.type})`).join(" ") || "(no arguments)"}, ${o.leanName} = ${n.leanName}`);
      console.log(`  proof (attempt ${i + 1}/${candidates.length}): ${proofBody}`);
      console.log(`  generated Lean: ${outPath}`);
      console.log("  checked by the Lean kernel for the reproof v1 subset (pure Int/Bool functions).");
      return 0;
    }
    console.log(`  attempt ${i + 1}/${candidates.length} failed: ${proofBody.slice(0, 90)}${proofBody.length > 90 ? "…" : ""}`);
  }

  if (args.counterexample) {
    const cx = findCounterexample(
      beforeText, afterText, args.before, args.after,
      oldUnit.functions.map((f) => f.tsName),
      newUnit.functions.map((f) => f.tsName),
      entry, o.params,
    );
    if (cx) {
      console.log(`\n✗ NOT a pure refactor — counterexample found after ${cx.tried} input(s):`);
      console.log(`  ${entry}(${cx.args.map(formatValue).join(", ")}): before = ${formatValue(cx.oldValue)}, after = ${formatValue(cx.newValue)}`);
      return 2;
    }
    console.log("\n? inconclusive: no proof found, and no counterexample in the searched domain.");
  } else {
    console.log("\n? inconclusive: no proof found.");
  }
  console.log("  This can mean the refactor needs a stronger proof attempt (raise --timeout),");
  console.log("  or the change is outside what the current tactics can close. See the generated file.");
  return 3;
}

process.exit(main());
