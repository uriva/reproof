#!/usr/bin/env node
// reproof CLI.
//
// Prove one pair of files is a pure refactor:
//   reproof BEFORE.ts AFTER.ts --entry <fnName> [--out generated/CurrentProof.lean]
//                                [--timeout <seconds per proof attempt>]
//                                [--no-counterexample]
// Exit codes: 0 proven, 2 refuted (counterexample / signature change),
//             3 inconclusive, 1 error (unsupported construct, ...).
//
// Enforce CI policies over a whole repo (see policy.ts):
//   reproof check [--config reproof.config.json] --base <ref> --author <id>
// Exit codes: 0 policies satisfied, 2 policy violation, 1 error.
import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { checkMain } from "./check.js";
import { formatValue } from "./counterexample.js";
import { diffMain } from "./diff.js";
import { isPythonPath } from "./frontend.js";
import { erasedPyAstEqual } from "./frontends/python/py-ast.js";
import { fuzzPythonSourcePair } from "./frontends/python/py-fuzz.js";
import { listPythonTopLevelFunctions } from "./frontends/python/py-translate.js";
import { fuzzPair } from "./fuzz.js";
import { erasedJsTokensEqual, findLeanCwd, provePair } from "./prove.js";
import { listTopLevelFunctions } from "./translate.js";

const PROVE_USAGE =
  "usage: reproof BEFORE.(ts|py) AFTER.(ts|py) --entry <fnName> [--out PATH] [--timeout SECONDS] [--no-counterexample] [--bound PARAM=LO..HI]\n" +
  "       reproof diff [RANGE] [--base <ref>] [--head <ref>] [--json|--markdown] [--strict] [--timeout SECONDS]\n" +
  "       reproof fuzz BEFORE.(ts|py) AFTER.(ts|py) --entry <fnName> [--timeout-ms MS]\n" +
  "       reproof check [--config reproof.config.json] --base <git-ref> --author <login-or-email> [--timeout SECONDS]";

export function proveMain(argv: string[]): number {
  const positional: string[] = [];
  let entry: string | undefined;
  let out: string | undefined;
  let timeoutSec = 30;
  let counterexample = true;
  const bounds: Record<string, { lo: number; hi: number }> = {};
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i]!;
    if (a === "--entry") entry = argv[++i];
    else if (a === "--out") out = argv[++i];
    else if (a === "--timeout") timeoutSec = Number(argv[++i]);
    else if (a === "--no-counterexample") counterexample = false;
    else if (a === "--bound") {
      const spec = argv[++i]!;
      const m = /^([A-Za-z_][A-Za-z0-9_]*)=(-?\d+)\.\.(-?\d+)$/.exec(spec);
      if (!m) {
        console.error(`--bound expects PARAM=LO..HI (got '${spec}')`);
        return 1;
      }
      bounds[m[1]!] = { lo: Number(m[2]), hi: Number(m[3]) };
    }
    else positional.push(a);
  }
  if (positional.length !== 2) {
    console.error(PROVE_USAGE);
    return 1;
  }
  if (!Number.isFinite(timeoutSec) || timeoutSec <= 0) {
    console.error("--timeout must be a positive number of seconds");
    return 1;
  }

  const [before, after] = positional as [string, string];
  const beforeText = readFileSync(before, "utf8");
  const afterText = readFileSync(after, "utf8");
  const isPy = isPythonPath(before) || isPythonPath(after);

  if (!entry) {
    const beforeNames = isPy ? listPythonTopLevelFunctions(beforeText) : listTopLevelFunctions(beforeText, before);
    const afterNames = new Set(isPy ? listPythonTopLevelFunctions(afterText) : listTopLevelFunctions(afterText, after));
    const common = beforeNames.filter((n) => afterNames.has(n));
    if (common.length === 1) entry = common[0]!;
    else if (isPy ? erasedPyAstEqual(beforeText, afterText) : erasedJsTokensEqual(beforeText, afterText, before, after)) {
      entry = "__type_erasure__";
    } else {
      console.error(`--entry is required (could not infer a unique common function; common: ${common.join(", ") || "none"})`);
      return 1;
    }
  }

  const cwd = findLeanCwd(process.cwd());
  const outPath = resolve(cwd, out ?? join("generated", "CurrentProof.lean"));

  let result;
  try {
    result = provePair(beforeText, afterText, before, after, entry, {
      timeoutMs: timeoutSec * 1000,
      leanCwd: cwd,
      outFile: outPath,
      counterexample,
      bounds: Object.keys(bounds).length ? bounds : undefined,
      onStart: ({ totalAttempts, oldLeanName, newLeanName }) => {
        console.log(`reproof: proving ${oldLeanName} = ${newLeanName} (${totalAttempts} proof attempts, ${timeoutSec}s each)`);
      },
      onAttemptFailed: ({ attempt, totalAttempts, proofBody }) => {
        console.log(`  attempt ${attempt}/${totalAttempts} failed: ${proofBody.slice(0, 90)}${proofBody.length > 90 ? "…" : ""}`);
      },
    });
  } catch (e) {
    console.error(`✗ ${e instanceof Error ? e.message : String(e)}`);
    return 1;
  }

  switch (result.verdict) {
    case "proven": {
      console.log(`\n✓ PROVEN pure refactor: ${result.detail}`);
      if (result.proofMethod === "type-erasure") {
        console.log(`  proof: ${result.proofBody}`);
        console.log("  checked by TypeScript type erasure (identical emitted JavaScript, 0 runtime tokens changed).");
      } else {
        console.log(`  proof (attempt ${result.attempt}/${result.totalAttempts}): ${result.proofBody}`);
        console.log(`  generated Lean: ${outPath}`);
        console.log("  checked by the Lean kernel for the reproof subset (pure functions, loops, records, options, and algebraic TsAsync).");
      }
      return 0;
    }
    case "refuted": {
      if (result.counterexample) {
        const cx = result.counterexample;
        console.log(`\n✗ NOT a pure refactor — counterexample found after ${cx.tried} input(s):`);
        console.log(`  ${entry}(${cx.args.map(formatValue).join(", ")}): before = ${formatValue(cx.oldValue)}, after = ${formatValue(cx.newValue)}`);
      } else {
        console.log(`\n✗ NOT a pure refactor: ${result.detail}`);
      }
      return 2;
    }
    case "unsupported":
      console.error(`✗ not in the provable subset:\n  ${result.detail}`);
      return 1;
    default:
      console.log(`\n? inconclusive: ${result.detail}.`);
      console.log("  This can mean the refactor needs a stronger proof attempt (raise --timeout),");
      console.log("  or the change is outside what the current tactics can close. See the generated file.");
      return 3;
  }
}

async function fuzzMain(argv: string[]): Promise<number> {
  const positional: string[] = [];
  let entry: string | undefined;
  let timeoutMs = 150;
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i]!;
    if (a === "--entry") entry = argv[++i];
    else if (a === "--timeout-ms") timeoutMs = Number(argv[++i]);
    else positional.push(a);
  }
  if (positional.length !== 2) {
    console.error("usage: reproof fuzz BEFORE.ts AFTER.ts --entry <fnName> [--timeout-ms MS]");
    return 1;
  }
  const [before, after] = positional as [string, string];
  const isPy = isPythonPath(before) || isPythonPath(after);
  if (!entry) {
    const beforeText = readFileSync(before, "utf8");
    const afterText = readFileSync(after, "utf8");
    const beforeNames = isPy ? listPythonTopLevelFunctions(beforeText) : listTopLevelFunctions(beforeText, before);
    const afterNames = new Set(isPy ? listPythonTopLevelFunctions(afterText) : listTopLevelFunctions(afterText, after));
    const common = beforeNames.filter((n) => afterNames.has(n));
    if (common.length === 1) entry = common[0]!;
    else {
      console.error(`--entry is required (common functions: ${common.join(", ") || "none"})`);
      return 1;
    }
  }
  const res = isPy
    ? await fuzzPythonSourcePair(readFileSync(before, "utf8"), readFileSync(after, "utf8"), entry, Math.max(1500, timeoutMs))
    : await fuzzPair(before, after, entry, timeoutMs);
  const langName = isPy ? "Python" : "JS";
  if (res.error) {
    console.error(`✗ fuzz error: ${res.error}`);
    return 1;
  }
  if (!res.ok && res.discrepancy) {
    const d = res.discrepancy;
    console.log(`\n✗ ${langName} differential discrepancy found after ${d.tried} probe(s):`);
    console.log(`  ${d.label}`);
    console.log(`  before: ${d.before}`);
    console.log(`  after:  ${d.after}`);
    return 2;
  }
  console.log(`\n✓ ${langName} differential fuzz passed (${res.tried} adversarial probes, no discrepancies).`);
  return 0;
}

async function main(): Promise<number> {
  const argv = process.argv.slice(2);
  if (argv[0] === "diff") return diffMain(argv.slice(1));
  if (argv[0] === "check") return checkMain(argv.slice(1));
  if (argv[0] === "fuzz") return fuzzMain(argv.slice(1));
  if (argv[0] === "--help" || argv[0] === "-h" || argv.length === 0) {
    console.log(PROVE_USAGE);
    return argv.length === 0 ? 1 : 0;
  }
  return proveMain(argv);
}

function flushStream(stream: NodeJS.WriteStream): Promise<void> {
  return new Promise((resolve) => {
    if (stream.writableFinished || stream.destroyed) {
      resolve();
      return;
    }
    if (stream.writableNeedDrain || stream.writableLength > 0) {
      const done = (): void => {
        stream.off("drain", done);
        stream.off("close", done);
        stream.off("error", done);
        resolve();
      };
      stream.once("drain", done);
      stream.once("close", done);
      stream.once("error", done);
      return;
    }
    resolve();
  });
}

main().then(
  async (code) => {
    process.exitCode = code;
    await Promise.all([flushStream(process.stdout), flushStream(process.stderr)]);
  },
  (err) => {
    console.error(err instanceof Error ? err.message : String(err));
    process.exitCode = 1;
  },
);
