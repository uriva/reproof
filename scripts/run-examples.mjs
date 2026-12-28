// Runs every example through the prover and checks the verdict:
// refactors must exit 0 (proven), the behaviour change must exit 2 (refuted),
// and unsupported constructs must exit 1 (rejected, never mistranslated).
// Usage: npm run test:examples   (requires node, npm, and Lean via elan)
import { spawnSync } from "node:child_process";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const repoRoot = join(dirname(fileURLToPath(import.meta.url)), "..");

const cases = [
  { dir: "01-rename-variable", entry: "score", expect: 0 },
  { dir: "02-extract-variable", entry: "squarePlusOne", expect: 0 },
  { dir: "03-extract-function", entry: "price", expect: 0 },
  { dir: "04-inline-function", entry: "price", expect: 0 },
  { dir: "05-if-to-ternary", entry: "isPositive", expect: 0 },
  { dir: "06-reorder-lets", entry: "combine", expect: 0 },
  { dir: "07-simplify-identities", entry: "identity", expect: 0 },
  { dir: "08-de-morgan", entry: "notBoth", expect: 0 },
  { dir: "09-behaviour-change", entry: "bump", expect: 2 },
  { dir: "10-expand-square", entry: "expandSquare", expect: 0 },
  { dir: "11-unsupported-modulo", entry: "remainder", expect: 1 },
  { dir: "12-string-clock", entry: "jsDate24Clock", expect: 0 },
  { dir: "13-pad-behaviour-change", entry: "jsDate24Clock", expect: 2 },
  { dir: "14-string-concat", entry: "concat2", expect: 0 },
  { dir: "15-month-acronyms", entry: "monthAcronyms", expect: 0 },
  { dir: "16-slice-behaviour-change", entry: "monthAcronyms", expect: 2 },
  { dir: "17-next-weekday-delta", entry: "deltaNext", expect: 0 },
  { dir: "18-last-weekday-delta", entry: "deltaLast", expect: 0 },
  { dir: "19-weekday-skeleton", entry: "weekdays", expect: 0 },
  { dir: "20-ordinal-suffix", entry: "suffixes", expect: 0, bound: "day=1..31" },
  { dir: "21-end-of-year", entry: "endOfYear", expect: 0 },
  { dir: "22-daystart-reuse", entry: "dayStarts", expect: 0 },
  { dir: "23-night-end-inline", entry: "isNight", expect: 0 },
  { dir: "24-countby-dedup", entry: "trio", expect: 0 },
  { dir: "25-letin-to-consts", entry: "approxEq", expect: 0 },
  { dir: "26-chord-bumpstat", entry: "bumpedStats", expect: 0 },
  { dir: "27-chord-legacy-level", entry: "legacyLevels", expect: 0 },
  { dir: "28-chord-storage-helpers", entry: "storageShapes", expect: 0 },
  { dir: "29-chord-rolling-reuse", entry: "rollingReuse", expect: 0 },
  { dir: "30-chord-rank-table", entry: "rankTitleBadge", expect: 0 },
  { dir: "31-chord-bonus-getters", entry: "bonusAndTops", expect: 0 },
  { dir: "32-majesty-damage-text", entry: "damageTexts", expect: 0 },
  { dir: "33-gamla-filter-direct", entry: "keepKept", expect: 0 },
  { dir: "34-gamla-pipe-direct", entry: "pipe3", expect: 0 },
  { dir: "35-gamla-mapcat-direct", entry: "cat3", expect: 0 },
  { dir: "36-gamla-map-direct", entry: "mapped", expect: 0 },
  { dir: "37-gamla-stack-direct", entry: "applied", expect: 0 },
  { dir: "38-gamla-zip-direct", entry: "zipped", expect: 0 },
  { dir: "39-gamla-sortkey-direct", entry: "sortedNeg", expect: 0 },
  { dir: "40-gamla-minmax-direct", entry: "smaller2", expect: 0 },
  { dir: "41-gamla-sum-direct", entry: "total2", expect: 0 },
  { dir: "42-gamla-range-direct", entry: "twoFrom", expect: 0 },
  { dir: "43-gamla-complement-direct", entry: "negated", expect: 0 },
  { dir: "44-gamla-repeat-direct", entry: "twice", expect: 0 },
  { dir: "45-prompt2bot-geo-pairs", entry: "pairTwo", expect: 0 },
  { dir: "46-prompt2bot-geo-coords", entry: "parseLine", expect: 0 },
  { dir: "47-supergreen-delete-account", entry: "cleanupTwo", expect: 0 },
  { dir: "48-loop-sum", entry: "sum", expect: 0 },
  { dir: "49-loop-filter", entry: "keep", expect: 0 },
  { dir: "50-loop-mapcat", entry: "mapCat", expect: 0 },
  { dir: "51-loop-range", entry: "range", expect: 0 },
  { dir: "52-record-option", entry: "applyBonus", expect: 0 },
  { dir: "53-async-complement", entry: "negateAsync", expect: 0 },
  { dir: "54-async-await-refactor", entry: "pipeline", expect: 0 },
  { dir: "55-unsupported-loop-break", entry: "firstPos", expect: 1 },
  { dir: "56-despaghetti-parallel-async", entry: "loadBoth", expect: 0 },
  { dir: "57-despaghetti-loop-continue", entry: "sumValidCorrect", expect: 0 },
  { dir: "58-despaghetti-for-push-to-map", entry: "getSupporters", expect: 0 },
  { dir: "59-despaghetti-array-spread-init-last", entry: "appendToLast", expect: 0 },
  { dir: "60-despaghetti-evaluate-objective", entry: "evalDestroyLairs", expect: 0 },
  { dir: "61-despaghetti-ternary-chain", entry: "extractError", expect: 0 },
  { dir: "62-despaghetti-destructure-math-abs", entry: "boxElevation", expect: 0 },
  { dir: "63-despaghetti-argmax-reduce", entry: "findBest", expect: 0 },
  { dir: "64-despaghetti-data-driven-some", entry: "isBlockedSuffix", expect: 0 },
  { dir: "65-bestface-elo", entry: "filterFreshPairs", expect: 0 },
  { dir: "66-bestface-galeshapley", entry: "galeShapleyDecisions", expect: 0 },
  { dir: "67-bestface-store", entry: "mergeAndVote", expect: 0 },
  { dir: "68-judge-whatsapp-parser", entry: "foldChatStep", expect: 0 },
  { dir: "69-judge-case-storage", entry: "lookupConversation", expect: 0 },
  { dir: "70-judge-alice-brief", entry: "sendBrief", expect: 0 },
  { dir: "71-talktime-clustering", entry: "partitionAnchors", expect: 0 },
  { dir: "72-talktime-voice-profiles", entry: "removeAndFindBest", expect: 0 },
  { dir: "73-talktime-pwa-install", entry: "triggerInstallFlow", expect: 0 },
  { dir: "74-chess-stockfish", entry: "evalAfterScore", expect: 0 },
  { dir: "75-chordear-progression", entry: "partitionProgression", expect: 0 },
  { dir: "76-chordear-advancement", entry: "evalAndThird", expect: 0 },
  { dir: "77-switch-grid-navigation", entry: "targetIndex", expect: 0 },
  { dir: "78-floor-div-format-duration", entry: "formatDuration", expect: 0 },
  { dir: "79-indexof-range-selection", entry: "extendSelection", expect: 0 },
  { dir: "80-switch-to-ternary-messages", entry: "statusMessage", expect: 0 },
  { dir: "81-optional-chaining-clamp", entry: "clampValue", expect: 0 },
  { dir: "82-findindex-slice-find", entry: "nextPendingId", expect: 0 },
  { dir: "83-ceil-floor-midpoint", entry: "midpoint", expect: 0 },
  { dir: "84-for-of-early-return", entry: "firstError", expect: 0 },
  { dir: "85-record-lookup-table", entry: "statusNotice", expect: 0 },
  { dir: "86-splice-to-immutable-insert", entry: "insertOrdered", expect: 0 },
  { dir: "87-set-partition-to-filter", entry: "partitionRemoved", expect: 0 },
  { dir: "88-inclusive-for-to-reduce", entry: "bestColumnCount", expect: 0 },
  { dir: "89-class-to-functions-stateless", entry: "targetIndex", expect: 0 },
  { dir: "90-class-readonly-getters-to-fn", entry: "nearest", expect: 0 },
  { dir: "91-stateful-class-to-functions", entry: "runSelection", expect: 0 },
  { dir: "92-join-filter-boolean-defaults", entry: "formatSummary", expect: 0 },
  { dir: "93-opaque-imported-types", entry: "PanelLeaveGuard__canLeave", expect: 0 },
  { dir: "94-cross-file-pick-method-sig", entry: "StatusBanner__summary", expect: 0 },
  { dir: "95-void-effect-world-monad", entry: "DialogActions__finish", expect: 0 },
  { dir: "96-type-erasure-inline-interfaces", entry: "SaveController__save", expect: 0 },
  { dir: "97-untyped-caller-guard", entry: "isAllowed", expect: 2 },
  { dir: "98-skip-unreachable-decls", entry: "normalizeLabel", expect: 0 },
  { dir: "99-string-order-and-split", entry: "compareAndFormat", expect: 0 },
  { dir: "100-option-logical-or-fallback", entry: "resolveFallback", expect: 0 },
  { dir: "101-string-includes-indexof-index", entry: "classifyInput", expect: 0 },
  { dir: "102-charcodeat-for-early-return", entry: "isSimpleToken", expect: 0 },
  { dir: "103-option-equality-comparison", entry: "pickMode", expect: 0 },
  { dir: "104-charcode-predicates", entry: "isValidIdentifier", expect: 0 },
  { dir: "105-partition-juxt-complement", entry: "partitionItems", expect: 0 },
  { dir: "106-charcode-map-every", entry: "isValidIdentifier", expect: 0 },
  { dir: "107-option-int-truthiness-refute", entry: "formatId", expect: 2 },
  { dir: "108-option-string-truthiness-refute", entry: "displayLabel", expect: 2 },
  { dir: "109-option-bool-truthiness-refute", entry: "isEnabled", expect: 2 },
  { dir: "110-option-filter-boolean-refute", entry: "keepTruthy", expect: 2 },
  { dir: "111-option-truthiness-equivalence", entry: "classifyOptions", expect: 0 },
  { dir: "112-option-opaque-truthiness-reject", entry: "hasToken", expect: 1 },
  { dir: "113-switch-to-record-find-table", entry: "statusLabel", expect: 0 },
  { dir: "114-tuple-find-truthy-narrowing", entry: "resolveTierLabel", expect: 0 },
  { dir: "115-split-array-destructuring", entry: "parseRecord", expect: 0 },
  { dir: "116-for-of-array-destructuring", entry: "formatPairs", expect: 0 },
  { dir: "117-in-operator-lookup-table", entry: "lookupPriority", expect: 0 },
  { dir: "118-unsupported-in-proto-key", entry: "lookupLabel", expect: 1 },
  { dir: "119-try-catch-extract-helper", entry: "loadOrFallback", expect: 0 },
  { dir: "120-nested-try-throw-propagation", entry: "runPipeline", expect: 0 },
  { dir: "121-catch-undefined-sentinel-refute", entry: "executeWithGuard", expect: 2 },
  { dir: "122-swallowed-throw-refute", entry: "parsePositive", expect: 2 },
  { dir: "123-unsupported-try-finally-reject", entry: "withCleanup", expect: 1 },
];

let failures = 0;
for (const c of cases) {
  const before = join("examples", c.dir, "before.ts");
  const after = join("examples", c.dir, "after.ts");
  console.log(`\n=== ${c.dir} (entry: ${c.entry}, expected exit ${c.expect}) ===`);
  const res = spawnSync(
    "npm",
    ["run", "--silent", "prove", "--", before, after, "--entry", c.entry, "--timeout", "20", "--out", join("generated", `${c.dir}.lean`), ...(c.bound ? ["--bound", c.bound] : [])],
    { cwd: repoRoot, encoding: "utf8", timeout: 10 * 60 * 1000 },
  );
  const out = `${res.stdout ?? ""}${res.stderr ?? ""}`;
  console.log(out.trim().split("\n").slice(-4).join("\n"));
  if (res.status === c.expect) {
    console.log(`PASS (${c.dir})`);
  } else {
    failures += 1;
    console.log(`FAIL (${c.dir}): expected exit ${c.expect}, got ${res.status}`);
    if (res.error) console.log(String(res.error));
  }
}

console.log(failures === 0 ? "\nAll examples passed." : `\n${failures} example(s) FAILED.`);
process.exit(failures === 0 ? 0 : 1);
