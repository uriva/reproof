// Runs every example through the prover and checks the verdict:
// refactors must exit 0 (proven), the behaviour change must exit 2 (refuted),
// and unsupported constructs must exit 1 (rejected, never mistranslated).
// Usage: npm run test:examples [-- --jobs <N>]   (or REPROOF_JOBS=<N>)
//        Requires node, npm, and Lean via elan.
import { spawn } from "node:child_process";
import { cpSync, existsSync, mkdirSync, rmSync } from "node:fs";
import os from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const repoRoot = join(dirname(fileURLToPath(import.meta.url)), "..");
const CASE_TIMEOUT_MS = 10 * 60 * 1000;

function defaultJobs() {
  const detected = os.availableParallelism ? os.availableParallelism() : os.cpus().length;
  return Math.max(1, Math.min(4, detected));
}

function parsePositiveInt(raw, source) {
  if (!/^[1-9]\d*$/.test(String(raw))) {
    console.error(`Invalid ${source} value '${raw}': expected a positive integer.`);
    process.exit(1);
  }
  return Number(raw);
}

function parseJobs(argv, env) {
  let cliJobs;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--jobs" || arg === "-j") {
      const next = argv[++i];
      if (next === undefined) {
        console.error(`Missing value for ${arg}: expected a positive integer.`);
        process.exit(1);
      }
      cliJobs = parsePositiveInt(next, arg);
    } else if (arg.startsWith("--jobs=")) {
      cliJobs = parsePositiveInt(arg.slice("--jobs=".length), "--jobs");
    } else {
      console.error(`Unknown argument '${arg}'. Usage: node scripts/run-examples.mjs [--jobs <N>]`);
      process.exit(1);
    }
  }
  if (cliJobs !== undefined) return cliJobs;
  if (env.REPROOF_JOBS !== undefined && env.REPROOF_JOBS !== "") {
    return parsePositiveInt(env.REPROOF_JOBS, "REPROOF_JOBS");
  }
  return defaultJobs();
}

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
  { dir: "124-for-of-break-equivalence", entry: "firstAboveThreshold", expect: 0 },
  { dir: "125-decrementing-for-break-equivalence", entry: "trimBuckets", expect: 0 },
  { dir: "126-multi-init-for-continue-break-equivalence", entry: "countMatchingBeforeStop", expect: 0 },
  { dir: "127-bounded-while-equivalence", entry: "sumPrefixWhilePositive", expect: 0 },
  { dir: "128-loop-break-off-by-one-refute", entry: "lastIndexMatching", expect: 2 },
  { dir: "129-unbounded-while-reject", entry: "findStep", expect: 1 },
  { dir: "130-prelude-shadowing-min-max", entry: "clampBounds", expect: 0 },
  { dir: "131-option-bool-range-shift", entry: "pruneWindow", expect: 0 },
  { dir: "132-option-bool-range-shift-refute", entry: "pruneWindow", expect: 2 },
  { dir: "133-class-field-shadowing-hygiene", entry: "SessionGuard__isCurrent", expect: 0 },
  { dir: "134-class-field-shadowing-refute", entry: "SessionGuard__isCurrent", expect: 2 },
  { dir: "135-cross-file-relative-helper", entry: "loadOrFail", expect: 0 },
  { dir: "136-cross-file-helper-regression-refute", entry: "computeNext", expect: 2 },
  { dir: "137-isolated-class-extends-unwrap", entry: "WorkerAdapter__unwrap", expect: 0 },
  { dir: "138-class-extends-super-reject", entry: "SubCalc__compute", expect: 1 },
  { dir: "139-class-extends-inherited-member-reject", entry: "SubCounter__total", expect: 1 },
  { dir: "140-nullable-object-truthiness-equiv", entry: "isConnected", expect: 0 },
  { dir: "141-primitive-ambiguous-truthiness-reject", entry: "unwrapValue", expect: 1 },
  { dir: "142-any-null-helper-soundness-reject", entry: "check", expect: 1 },
  { dir: "143-string-and-bool-condition-equiv", entry: "stripGroupPrefix", expect: 0 },
  { dir: "144-string-and-bool-value-reject", entry: "hasGroupPrefix", expect: 1 },
  { dir: "145-type-predicate-runtime-body-equiv", entry: "countMatching", expect: 0 },
  { dir: "146-lying-type-predicate-reject", entry: "unsafeLength", expect: 1 },
  { dir: "147-closed-record-entries-indexed-access", entry: "buildLimitOptions", expect: 0 },
  { dir: "148-open-record-entries-reject", entry: "copyOpenEntries", expect: 1 },
  { dir: "149-proto-unsafe-map-write-reject", entry: "setKey", expect: 1 },
  { dir: "150-tsconfig-paths-alias-helper", entry: "normalizeScore", expect: 0 },
  { dir: "151-is-undefined-nullable-reject", entry: "checkMissing", expect: 1 },
  { dir: "152-opaque-class-prop-and-pure-getter", entry: "StreamAdapter__unwrap", expect: 0 },
  { dir: "153-side-effecting-getter-reject", entry: "readTwice", expect: 1 },
  { dir: "154-class-extends-inherited-member-equiv", entry: "StepMeter__total", expect: 0 },
  { dir: "155-class-extends-dynamic-override-reject", entry: "CustomProcessor__compute", expect: 1 },
  { dir: "156-pure-helpers-alias-immutable-let", entry: "formatEntry", expect: 0 },
  { dir: "157-mutated-export-let-reject", entry: "withinLimit", expect: 1 },
  { dir: "158-invalid-generic-constraint-reject", entry: "badConstraintCall", expect: 1 },
  { dir: "159-constrained-generic-primitive-truthiness-reject", entry: "isPresent", expect: 1 },
  { dir: "160-imported-helper-world-abstract-equiv", entry: "formatTaskNotice", expect: 0 },
  { dir: "161-imported-helper-modified-dep-reject", entry: "tagItem", expect: 1 },
  { dir: "162-imported-helper-reorder-reject", entry: "combineStamps", expect: 3 },
  { dir: "163-imported-helper-drop-call-reject", entry: "passthrough", expect: 1 },
  { dir: "164-map-index-and-optional-chain-equiv", entry: "renderChoices", expect: 0 },
  { dir: "165-map-three-arg-reject", entry: "tagWithLength", expect: 1 },
  { dir: "166-any-dynamic-index-and-literal-split-equiv", entry: "resolveNode", expect: 0 },
  { dir: "167-any-dynamic-index-reorder-reject", entry: "readTwoKeys", expect: 2 },
  { dir: "168-regex-split-metachar-flag-capture-reject", entry: "splitTokens", expect: 1 },
  { dir: "169-unannotated-loop-early-return-and-regex-equiv", entry: "classifyPrefix", expect: 0 },
  { dir: "170-regex-stateful-global-test-reject", entry: "hasDigit", expect: 1 },
  { dir: "171-regex-pattern-change-reject", entry: "matchesTag", expect: 1 },
  { dir: "172-typeof-union-narrowing-equiv", entry: "hasActiveFlag", expect: 0 },
  { dir: "173-typeof-union-ambiguous-object-reject", entry: "checkInput", expect: 1 },
  { dir: "174-cross-file-exclude-extract-equiv", entry: "formatLevel", expect: 0 },
  { dir: "175-regex-match-replace-equiv", entry: "extractNormalizedTag", expect: 0 },
  { dir: "176-unary-plus-float-comparison-reject", entry: "isSingleDigit", expect: 1 },
  { dir: "177-unannotated-null-only-reject", entry: "alwaysNull", expect: 1 },
  { dir: "178-typeof-union-loose-eq-reject", entry: "looselyEqual", expect: 1 },
  { dir: "179-unary-plus-nullable-null-vs-undef-reject", entry: "belowTen", expect: 1 },
  { dir: "180-static-record-open-key-typeof-refute", entry: "checkKey", expect: 2 },
  { dir: "181-zipidx-callback-shadowing-regex-reject", entry: "matchAll", expect: 1 },
  { dir: "182-wrapped-typeof-union-loose-eq-reject", entry: "sameVal", expect: 1 },
  { dir: "183-typeof-union-callable-host-reject", entry: "isObj", expect: 1 },
  { dir: "184-unannotated-null-vs-undef-return-refute", entry: "maybeLabel", expect: 2 },
  { dir: "185-exported-global-regex-reject", entry: "stripLetters", expect: 1 },
  { dir: "186-nested-nullish-ternary-refute", entry: "pickTag", expect: 2 },
  { dir: "187-world-array-hof-throw-recur-equiv", entry: "selectMatchingPlan", expect: 0 },
  { dir: "188-partial-intersection-dts-enum-filter-equiv", entry: "pickActiveConfig", expect: 0 },
  { dir: "189-record-unknown-boxing-opt-chain-equiv", entry: "buildNoticeCard", expect: 0 },
  { dir: "190-world-find-eager-filter-reject", entry: "findFirstValid", expect: 3 },
  { dir: "191-world-hof-reorder-reject", entry: "findBothMatch", expect: 3 },
  { dir: "192-try-catch-throwing-imported-reject", entry: "safeParse", expect: 1 },
  { dir: "193-record-unknown-nullable-box-reject", entry: "buildMeta", expect: 1 },
  { dir: "194-record-unknown-type-swap-reject", entry: "makeEntry", expect: 2 },
  { dir: "195-opt-chain-falsy-narrow-refute", entry: "describeInfo", expect: 2 },
  { dir: "196-record-unknown-shorthand-rename-refute", entry: "makeBlock", expect: 2 },
  { dir: "197-filter-lying-predicate-option-reject", entry: "totalLengths", expect: 1 },
  { dir: "198-imported-helper-transitive-hash-reject", entry: "tagAll", expect: 1 },
  { dir: "199-dts-world-abstract-equiv", entry: "formatRangeTag", expect: 0, mockPkg: "mock-ver-lib" },
  { dir: "200-dts-world-except-throw-equiv", entry: "requireNormalized", expect: 0, mockPkg: "mock-ver-lib" },
  { dir: "201-dts-nonprim-mutation-reject", entry: "readAfterTouch", expect: 1, mockPkg: "mock-ver-lib" },
  { dir: "202-dts-loop-helper-mutation-reject", entry: "sumTouches", expect: 1, mockPkg: "mock-ver-lib" },
  { dir: "203-dts-try-catch-reject", entry: "safeNormalize", expect: 1, mockPkg: "mock-ver-lib" },
  { dir: "204-enum-string-numeric-union-equiv", entry: "summarizePatch", expect: 0 },
  { dir: "205-enum-mixed-reject", entry: "labelCode", expect: 1 },
  { dir: "206-array-isarray-and-hasown-equiv", entry: "inspectEntry", expect: 0 },
  { dir: "207-hasown-null-key-reject", entry: "hasEntry", expect: 1 },
  { dir: "208-unknown-null-undef-and-switch-equiv", entry: "normalizeChoice", expect: 0 },
  { dir: "209-unknown-null-vs-undef-reject", entry: "isNullOnly", expect: 1 },
  { dir: "210-unchecked-cast-isarray-reject", entry: "checkCastArray", expect: 1 },
  { dir: "211-bare-return-null-only-reject", entry: "maybeText", expect: 1 },
  { dir: "212-dts-reorder-calls-refute", entry: "normalizePair", expect: 3, mockPkg: "mock-ver-lib" },
  { dir: "213-hasown-vs-undef-check-reject", entry: "hasKey", expect: 1 },
  { dir: "214-tuple-isarray-refute", entry: "checkTuple", expect: 2 },
  { dir: "215-value-pos-and-option-reject", entry: "isNotOk", expect: 1 },
  { dir: "216-unchecked-cast-concrete-reject", entry: "isBoolVal", expect: 1 },
  { dir: "217-dts-destructure-after-call-reject", entry: "readCount", expect: 1, mockPkg: "mock-ver-lib" },
  { dir: "218-dts-closure-read-mutation-reject", entry: "readLater", expect: 1, mockPkg: "mock-ver-lib" },
  { dir: "219-dts-returned-state-mutation-reject", entry: "readMajor", expect: 1, mockPkg: "mock-ver-lib" },
  { dir: "220-dts-paren-mutarray-reject", entry: "touchTwice", expect: 1, mockPkg: "mock-ver-lib" },
  { dir: "221-shadowed-enum-tag-refute", entry: "pickKind", expect: 2 },
  { dir: "222-ternary-set-or-undef-equiv", entry: "buildOptionalSet", expect: 0 },
  { dir: "223-list-get-table-switch-equiv", entry: "lookupYear", expect: 0 },
  { dir: "224-nested-loop-early-return-switch-equiv", entry: "trimBalancedTail", expect: 0 },
  { dir: "225-switch-nested-break-fallthrough-reject", entry: "classifyTag", expect: 1 },
  { dir: "226-direct-option-nullable-return-refute", entry: "firstNonZero", expect: 2 },
  { dir: "227-nested-loop-early-return-no-false-proof", entry: "scanMatrix", expect: 3 },
  { dir: "228-dts-reexport-alias-and-optchain-equiv", entry: "describeHolder", expect: 0, mockPkg: "mock-chunk-lib" },
  { dir: "229-dts-optchain-after-call-mutation-reject", entry: "checkTagsAfterMutate", expect: 1, mockPkg: "mock-chunk-lib" },
  { dir: "230-switch-loop-break-isolation-refute", entry: "sumWithSwitchLoop", expect: 2 },
  { dir: "231-switch-break-local-shadow-reject", entry: "pickShadowed", expect: 1 },
  { dir: "232-nested-switch-try-catch-break-refute", entry: "nestedSwitchBreak", expect: 2 },
  { dir: "233-opaque-optchain-nullable-prop-reject", entry: "isMissingLabel", expect: 1 },
  { dir: "234-narrowed-union-helper-and-subunion-equiv", entry: "formatStatus", expect: 0 },
  { dir: "235-narrowed-union-wrong-tag-reject", entry: "formatStatus", expect: 1 },
  { dir: "236-switch-stacked-case-default-equiv", entry: "routeCode", expect: 0 },
  { dir: "237-switch-nonempty-fallthrough-default-reject", entry: "routeCode", expect: 1 },
  { dir: "238-switch-nonfinal-default-fallthrough-reject", entry: "routeCode", expect: 1 },
  { dir: "239-hof-loop-some-every-find-equiv", entry: "summarize", expect: 0 },
  { dir: "240-hof-indexed-reduce-and-zipidx-equiv", entry: "transformScores", expect: 0 },
  { dir: "241-hof-callback-mutation-reject", entry: "sumWithSideEffect", expect: 1 },
  { dir: "242-hof-2arg-index-bug-refute", entry: "shiftByIndex", expect: 2 },
  { dir: "243-static-map-set-lookup-and-size-equiv", entry: "lookupCode", expect: 0 },
  { dir: "244-static-map-dup-key-last-wins-refute", entry: "lookupCode", expect: 2 },
  { dir: "245-static-map-undef-val-has-vs-get-refute", entry: "hasKey", expect: 2 },
  { dir: "246-static-map-exported-or-mutated-reject", entry: "lookupCode", expect: 1 },
  { dir: "247-static-map-nan-key-reject", entry: "lookupVal", expect: 1 },
  { dir: "248-static-map-nullable-val-reject", entry: "lookupVal", expect: 1 },
  { dir: "249-narrowed-union-nested-if-shadow-reject", entry: "pickValue", expect: 1 },
  { dir: "250-set-array-ops-and-spread-reject", entry: "countUnique", expect: 1 },
  { dir: "251-set-isarray-false-equiv", entry: "checkNotArray", expect: 0 },
  { dir: "252-hof-2arg-mutmap-reject", entry: "filterWithMutMap", expect: 1 },
  { dir: "253-static-map-class-static-block-mutate-reject", entry: "lookupCode", expect: 1 },
  { dir: "254-hof-2arg-switch-break-reject", entry: "filterInSwitch", expect: 1 },
  { dir: "255-nested-tuple-return-and-destructure-equiv", entry: "splitSpan", expect: 0 },
  { dir: "256-nested-tuple-swap-refute", entry: "packPair", expect: 2 },
  { dir: "257-nested-tuple-vs-flat-tuple-refute", entry: "packTriple", expect: 2 },
  { dir: "258-nested-tuple-oob-index-reject", entry: "readThird", expect: 1 },
  { dir: "259-regexp-tuple-table-for-of-equiv", entry: "detectChannel", expect: 0 },
  { dir: "260-regexp-nullable-tuple-table-optchain-equiv", entry: "detectCategory", expect: 0 },
  { dir: "261-regexp-optional-tuple-elem-equiv", entry: "classifyTag", expect: 0 },
  { dir: "262-regexp-object-table-find-and-for-of-equiv", entry: "matchAsset", expect: 0 },
  { dir: "263-regexp-object-table-optional-field-truthy-equiv", entry: "classifyRoute", expect: 0 },
  { dir: "264-regexp-table-order-swap-refute", entry: "detectToken", expect: 2 },
  { dir: "265-regexp-table-pattern-change-reject", entry: "detectPrefix", expect: 1 },
  { dir: "266-regexp-table-stateful-flag-reject", entry: "detectDigit", expect: 1 },
  { dir: "267-regexp-table-stateful-sticky-reject", entry: "detectWord", expect: 1 },
  { dir: "268-sort-indexof-to-rank-lookup-equiv", entry: "orderEntries", expect: 0 },
  { dir: "269-sort-local-inplace-and-tosorted-equiv", entry: "sortTasks", expect: 0 },
  { dir: "270-sort-tagged-union-record-rank-equiv", entry: "orderVisiblePanels", expect: 0 },
  { dir: "271-sort-reversed-comparator-refute", entry: "sortNums", expect: 2 },
  { dir: "272-sort-stability-tiebreak-refute", entry: "sortItems", expect: 2 },
  { dir: "273-sort-wrong-rank-order-refute", entry: "orderPanels", expect: 2 },
  { dir: "274-sort-inconsistent-comparator-refute", entry: "sortNums", expect: 2 },
  { dir: "275-sort-no-comparator-reject", entry: "sortNums", expect: 1 },
  { dir: "276-sort-mutate-param-reject", entry: "sortNums", expect: 1 },
  { dir: "277-sort-aliased-local-reject", entry: "sortAliased", expect: 1 },
  { dir: "278-sort-impure-comparator-reject", entry: "sortAndCount", expect: 1 },
  { dir: "279-sort-nullable-elem-reject", entry: "sortNullable", expect: 1 },
  { dir: "280-sort-self-reading-comparator-reject", entry: "sortSelfRead", expect: 1 },
  { dir: "281-returntype-typeof-fn-equiv", entry: "summarizeBounds", expect: 0 },
  { dir: "282-returntype-generic-reducer-state-equiv", entry: "selectActiveOffset", expect: 0 },
  { dir: "283-returntype-nested-and-indexed-equiv", entry: "formatThemeMode", expect: 0 },
  { dir: "284-returntype-compound-generic-alias-equiv", entry: "readItemOrDefault", expect: 0 },
  { dir: "285-returntype-semantic-change-refute", entry: "totalArea", expect: 2 },
  { dir: "286-returntype-field-type-change-refute", entry: "readScale", expect: 2 },
  { dir: "287-returntype-unbound-generic-fn-reject", entry: "unwrapBox", expect: 1 },
  { dir: "288-returntype-unannotated-fn-reject", entry: "readField", expect: 1 },
  { dir: "289-number-guard-option-narrow-equiv", entry: "normalizePageOffset", expect: 0 },
  { dir: "290-const-table-bitwise-freeze-record-equiv", entry: "resolveTierBudget", expect: 0 },
  { dir: "291-number-isinteger-option-equiv", entry: "boundedCount", expect: 0 },
  { dir: "292-number-isfinite-delete-guard-refute", entry: "clampMetric", expect: 2 },
  { dir: "293-number-issafeint-else-narrow-refute", entry: "classifySafeValue", expect: 2 },
  { dir: "294-global-isfinite-reject", entry: "checkFinite", expect: 1 },
  { dir: "295-number-call-unnarrowed-option-reject", entry: "coerceOptional", expect: 1 },
  { dir: "296-const-table-div-float-reject", entry: "readHalf", expect: 1 },
  { dir: "297-const-table-shadowed-object-reject", entry: "readFrozen", expect: 1 },
  { dir: "298-const-table-exp-reject", entry: "readPower", expect: 1 },
  { dir: "299-finite-map-optional-fields-equiv", entry: "describeRegion", expect: 0 },
  { dir: "300-finite-map-optional-fields-refute", entry: "regionTag", expect: 2 },
  { dir: "301-finite-map-incompatible-field-reject", entry: "readCode", expect: 1 },
  { dir: "302-spread-optional-overwrite-reject", entry: "mergeRegion", expect: 1 },
  { dir: "303-static-init-uint8array-equiv", entry: "lookupArity", expect: 0 },
  { dir: "304-static-init-record-loop-equiv", entry: "getTierRank", expect: 0 },
  { dir: "305-static-init-uint8array-refute", entry: "readWeight", expect: 2 },
  { dir: "306-static-init-post-mutation-reject", entry: "readWeight", expect: 1 },
  { dir: "307-static-init-alias-escape-reject", entry: "readWeight", expect: 1 },
  { dir: "308-static-init-oob-write-reject", entry: "readWeight", expect: 1 },
  { dir: "309-bool-literal-union-normalize-equiv", entry: "normalizeMode", expect: 0 },
  { dir: "310-bool-literal-union-branch-equiv", entry: "resolvePolicy", expect: 0 },
  { dir: "311-bool-literal-union-refute", entry: "normalizeMode", expect: 2 },
  { dir: "312-bool-literal-union-loose-eq-reject", entry: "isLocalOnly", expect: 1 },
  { dir: "313-error-subclass-exhaustive-switch-equiv", entry: "priorityScore", expect: 0 },
  { dir: "314-error-subclass-instanceof-catch-equiv", entry: "classifyInput", expect: 0 },
  { dir: "315-error-subclass-distinct-class-refute", entry: "failWith", expect: 2 },
  { dir: "316-error-subclass-vs-base-error-refute", entry: "failWith", expect: 2 },
  { dir: "317-error-subclass-static-field-reject", entry: "failAlways", expect: 1 },
  { dir: "318-error-subclass-side-effect-ctor-reject", entry: "failCoded", expect: 1 },
  { dir: "319-error-subclass-options-arg-reject", entry: "failWithCause", expect: 1 },
  { dir: "320-prefer-let-table-and-destructure-equiv", entry: "totalPoints", expect: 0 },
  { dir: "321-let-destructure-mutated-equiv", entry: "computeTotal", expect: 0 },
  { dir: "322-top-level-let-mutated-in-importer-reject", entry: "touchAndCount", expect: 1 },
  { dir: "323-in-operator-object-primitive-union-equiv", entry: "isGlobalRule", expect: 0 },
  { dir: "324-in-operator-null-unguarded-reject", entry: "hasLabel", expect: 1 },
  { dir: "325-in-operator-primitive-unguarded-reject", entry: "hasLabel", expect: 1 },
  { dir: "326-in-operator-bare-optional-field-reject", entry: "hasScopeKey", expect: 1 },
  { dir: "327-replaceall-string-and-regex-equiv", entry: "normalizeGlob", expect: 0 },
  { dir: "328-replaceall-dollar-pattern-reject", entry: "wrapMatches", expect: 1 },
  { dir: "329-replaceall-nonglobal-regex-reject", entry: "collapseSpaces", expect: 1 },
  { dir: "330-default-param-const-and-expr-equiv", entry: "renderList", expect: 0 },
  { dir: "331-default-param-mismatch-refute", entry: "computeScore", expect: 2 },
  { dir: "332-default-param-ambiguous-array-reject", entry: "countItems", expect: 1 },
  { dir: "333-default-param-null-or-impure-reject", entry: "pickLabel", expect: 1 },
  { dir: "334-default-param-mutable-let-reject", entry: "withFallback", expect: 1 },
  { dir: "335-object-destructure-defaults-equiv", entry: "buildSummary", expect: 0 },
  { dir: "336-object-destructure-nullable-undef-only-equiv", entry: "resolveValue", expect: 0 },
  { dir: "337-object-destructure-default-mismatch-refute", entry: "getLimit", expect: 2 },
  { dir: "338-object-destructure-null-vs-undef-refute", entry: "resolveValue", expect: 2 },
  { dir: "339-object-destructure-default-null-only-reject", entry: "getOrDefault", expect: 1 },
  { dir: "340-object-destructure-default-tdz-reject", entry: "pairSum", expect: 1 },
  { dir: "341-default-param-impure-call-reject", entry: "stamp", expect: 1 },
  { dir: "342-param-object-destructure-defaults-equiv", entry: "formatQuery", expect: 0 },
];

const distCli = join(repoRoot, "dist", "cli.js");
const useBuiltCli = existsSync(distCli);

function runCase(c) {
  let before = join("examples", c.dir, "before.ts");
  let after = join("examples", c.dir, "after.ts");
  if (c.mockPkg) {
    const stageDir = join(repoRoot, "generated", "dts-fixtures", c.dir);
    rmSync(stageDir, { recursive: true, force: true });
    mkdirSync(join(stageDir, "node_modules"), { recursive: true });
    cpSync(join(repoRoot, "examples", c.dir), stageDir, { recursive: true });
    cpSync(join(repoRoot, "examples", "fixtures", c.mockPkg), join(stageDir, "node_modules", c.mockPkg), { recursive: true });
    before = join("generated", "dts-fixtures", c.dir, "before.ts");
    after = join("generated", "dts-fixtures", c.dir, "after.ts");
  }
  const cliArgs = [
    before,
    after,
    "--entry",
    c.entry,
    "--timeout",
    "20",
    "--out",
    join("generated", `${c.dir}.lean`),
    ...(c.bound ? ["--bound", c.bound] : []),
  ];
  const [cmd, args] = useBuiltCli
    ? [process.execPath, [distCli, ...cliArgs]]
    : ["npm", ["run", "--silent", "prove", "--", ...cliArgs]];

  return new Promise((resolve) => {
    const startedAt = performance.now();
    const child = spawn(cmd, args, { cwd: repoRoot, stdio: ["ignore", "pipe", "pipe"] });
    const chunks = [];
    let timedOut = false;
    let settled = false;

    const finish = (result) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      resolve(result);
    };

    const timer = setTimeout(() => {
      timedOut = true;
      child.kill("SIGTERM");
    }, CASE_TIMEOUT_MS);

    child.stdout.on("data", (chunk) => chunks.push(chunk));
    child.stderr.on("data", (chunk) => chunks.push(chunk));
    child.on("error", (err) => {
      finish({
        c,
        status: null,
        out: Buffer.concat(chunks).toString("utf8"),
        error: err,
        elapsedMs: performance.now() - startedAt,
      });
    });
    child.on("close", (code, signal) => {
      finish({
        c,
        status: timedOut ? null : code,
        out: Buffer.concat(chunks).toString("utf8"),
        error: timedOut ? new Error(`Timed out after ${CASE_TIMEOUT_MS}ms (signal=${signal ?? "SIGTERM"})`) : null,
        elapsedMs: performance.now() - startedAt,
      });
    });
  });
}

const jobs = parseJobs(process.argv.slice(2), process.env);
const concurrency = Math.min(jobs, cases.length);
mkdirSync(join(repoRoot, "generated"), { recursive: true });

// Ensure every example writes to a unique generated/<dir>.lean path so parallel workers cannot collide.
const seenDirs = new Set();
for (const c of cases) {
  if (seenDirs.has(c.dir)) {
    console.error(`Duplicate example directory '${c.dir}' in cases list.`);
    process.exit(1);
  }
  seenDirs.add(c.dir);
}

console.log(`Running ${cases.length} examples with concurrency=${concurrency} (${useBuiltCli ? "dist/cli.js" : "npm run prove"})...`);
const suiteStart = performance.now();

let nextIndex = 0;
let failures = 0;
const failedDirs = [];

async function worker() {
  while (true) {
    const index = nextIndex++;
    if (index >= cases.length) return;
    const { c, status, out, error, elapsedMs } = await runCase(cases[index]);
    const tail = out.trim().split("\n").slice(-4).join("\n");
    const duration = `${(elapsedMs / 1000).toFixed(1)}s`;
    const lines = [`\n=== ${c.dir} (entry: ${c.entry}, expected exit ${c.expect}) ===`];
    if (tail) lines.push(tail);
    if (status === c.expect) {
      lines.push(`PASS (${c.dir}) [${duration}]`);
    } else {
      failures += 1;
      failedDirs.push(c.dir);
      lines.push(`FAIL (${c.dir}): expected exit ${c.expect}, got ${status} [${duration}]`);
      if (error) lines.push(String(error));
    }
    console.log(lines.join("\n"));
  }
}

await Promise.all(Array.from({ length: concurrency }, () => worker()));

const totalSec = ((performance.now() - suiteStart) / 1000).toFixed(1);
if (failures === 0) {
  console.log(`\nAll ${cases.length}/${cases.length} examples passed in ${totalSec}s (jobs=${concurrency}).`);
} else {
  console.log(`\n${failures}/${cases.length} example(s) FAILED in ${totalSec}s (jobs=${concurrency}): ${failedDirs.join(", ")}`);
}
process.exit(failures === 0 ? 0 : 1);
