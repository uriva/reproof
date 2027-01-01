// `reproof diff`: git-diff assurance audit mode.
//
// Audits every changed TypeScript function / method across a git diff range
// (or working tree against a base ref) and classifies each change into one of:
//   - `proven`          : Lean kernel proof with 0 custom axioms + JS fuzz clean
//                         (or TypeScript type-erasure with 0 runtime tokens changed)
//   - `semantic-change` : disproven with a concrete counterexample (Lean, JS
//                         adversarial differential fuzzing, signature change,
//                         or breaking export/API change)
//   - `unverified`      : itemized list of ALL exact reasons Reproof could not
//                         decide (multi-diagnostic AST walk of both versions +
//                         translator / proof-search / fuzz diagnostics)
//
// Exit codes:
//   0 = no semantic changes (and no unverified entries if --strict is set)
//   2 = one or more semantic changes detected
//   3 = no semantic changes, but --strict was set and unverified entries exist
//   1 = usage, git, or runtime error
import { writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { formatValue } from "./counterexample.js";
import { collectUnverifiedDiagnostics, type UnverifiedReason } from "./diagnostics.js";
import {
  computeCongruentUnchangedCallers,
  computeCrossFileCoveredAddedCallables,
  createGitFileReader,
  extractChangedCallables,
  filterAuditableChangedFiles,
  getChangedTsFiles,
  isTestFilePath,
  listRepoTsFiles,
  resolveCrossFileImportReplacements,
  resolveDiffSpec,
  type ChangedCallablePair,
} from "./diff-extract.js";
import { isPythonPath } from "./frontend.js";
import { extractPythonChangedCallables } from "./frontends/python/py-diff-extract.js";
import { fuzzPythonSourcePair } from "./frontends/python/py-fuzz.js";
import { fuzzSourcePair, type FuzzResult, type VirtualFileReader } from "./fuzz.js";
import { findLeanCwd, provePair } from "./prove.js";

export type AssuranceVerdict = "proven" | "semantic-change" | "unverified";

export interface CounterexampleInfo {
  source: "lean" | "fuzz" | "signature" | "export-surface" | "api-change";
  summary: string;
  input?: string;
  before?: string;
  after?: string;
}

export interface FuzzAuditInfo {
  status: "passed" | "discrepancy" | "skipped" | "error";
  tried: number;
  detail?: string;
}

export interface DiffFunctionReport {
  file: string;
  name: string;
  displayName: string;
  changeKind: ChangedCallablePair["changeKind"];
  exported: boolean;
  verdict: AssuranceVerdict;
  proofMethod?: "lean" | "type-erasure";
  leanProof?: string;
  customAxioms?: number;
  axioms?: string[];
  fuzz: FuzzAuditInfo;
  counterexample?: CounterexampleInfo;
  reasons: UnverifiedReason[];
  summary: string;
}

export interface DiffAuditReport {
  version: 1;
  range: string;
  base: string;
  head: string;
  counts: {
    total: number;
    proven: number;
    semanticChange: number;
    unverified: number;
  };
  entries: DiffFunctionReport[];
}

export interface AuditPairOptions {
  cwd: string;
  leanCwd: string;
  timeoutMs: number;
  fuzzTimeoutMs: number;
  noFuzz: boolean;
  beforeReadFile?: VirtualFileReader;
  afterReadFile?: VirtualFileReader;
}

export interface DiffAuditOptions {
  cwd: string;
  range?: string;
  base?: string;
  head?: string;
  timeoutSec?: number;
  fuzzTimeoutMs?: number;
  noFuzz?: boolean;
}

const DIFF_USAGE =
  "usage: reproof diff [RANGE] [--base <ref>] [--head <ref>] [--cwd <dir>]\n" +
  "                    [--timeout <seconds>] [--fuzz-timeout-ms <ms>]\n" +
  "                    [--no-fuzz] [--strict] [--json] [--markdown|--md] [--out <path>]";

export async function auditChangedPair(
  pair: ChangedCallablePair,
  opts: AuditPairOptions,
): Promise<DiffFunctionReport> {
  const name = pair.afterName ?? pair.beforeName ?? pair.displayName;

  if (pair.changeKind === "removed") {
    const summary = pair.exported
      ? `exported function '${pair.displayName}' was removed`
      : `function '${pair.displayName}' was removed`;
    return {
      file: pair.file,
      name,
      displayName: pair.displayName,
      changeKind: pair.changeKind,
      exported: pair.exported,
      verdict: "semantic-change",
      fuzz: { status: "skipped", tried: 0 },
      counterexample: { source: "api-change", summary },
      reasons: [],
      summary,
    };
  }

  if (pair.changeKind === "added") {
    const construct = pair.exported ? "added exported function" : "added function";
    const message = pair.exported
      ? `newly added exported function '${pair.displayName}' (no prior version to compare; verify callers and public API surface via tests)`
      : `new non-exported function '${pair.displayName}' has no baseline implementation or modified in-file caller`;
    const reasons: UnverifiedReason[] = [
      {
        side: "after",
        category: "dependency",
        construct,
        message,
      },
    ];
    return {
      file: pair.file,
      name,
      displayName: pair.displayName,
      changeKind: pair.changeKind,
      exported: pair.exported,
      verdict: "unverified",
      fuzz: { status: "skipped", tried: 0 },
      reasons,
      summary: message,
    };
  }

  const isPy = isPythonPath(pair.file) || isPythonPath(pair.beforeFile) || isPythonPath(pair.afterFile);
  const fuzzLabel = isPy ? "Python" : "JS";

  if (pair.changeKind === "top-level") {
    const reasons: UnverifiedReason[] = isPy
      ? []
      : collectUnverifiedDiagnostics(
          pair.beforeText,
          pair.afterText,
          pair.beforeFile,
          pair.afterFile,
          "<module-top-level>",
          "<module-top-level>",
        );
    reasons.unshift({
      side: "both",
      category: "effect",
      construct: "module top-level statements",
      message: "runtime statements outside functions changed; top-level module initialization is not proven by Reproof",
    });
    return {
      file: pair.file,
      name: "<module-top-level>",
      displayName: "<module-top-level>",
      changeKind: "top-level",
      exported: true,
      verdict: "unverified",
      fuzz: { status: "skipped", tried: 0 },
      reasons,
      summary: `${reasons.length} blocker(s): ${reasons.map((r) => r.construct).join(", ")}`,
    };
  }

  const beforeText = pair.beforeText ?? "";
  const afterText = pair.afterText ?? "";
  const beforeName = pair.beforeName!;
  const afterName = pair.afterName ?? beforeName;
  const beforeAbs = resolve(opts.cwd, pair.beforeFile);
  const afterAbs = resolve(opts.cwd, pair.afterFile);

  // An exported rename breaks callers importing the old name even if the body is equivalent.
  if (pair.changeKind === "renamed" && pair.exported) {
    const summary = `exported symbol renamed (${pair.displayName}): callers importing '${beforeName}' will break`;
    return {
      file: pair.file,
      name: `${beforeName}->${afterName}`,
      displayName: pair.displayName,
      changeKind: "renamed",
      exported: true,
      verdict: "semantic-change",
      fuzz: { status: "skipped", tried: 0 },
      counterexample: { source: "export-surface", summary },
      reasons: [],
      summary,
    };
  }

  const isCrossFileReplacement = Boolean(pair.importedFromFile);
  const proveResult = provePair(beforeText, afterText, beforeAbs, afterAbs, beforeName, {
    timeoutMs: opts.timeoutMs,
    leanCwd: opts.leanCwd,
    counterexample: true,
    afterEntry: afterName,
    beforeReadFile: opts.beforeReadFile,
    afterReadFile: opts.afterReadFile,
    ...(isCrossFileReplacement ? { allowTypeErasure: false, skipExportCheck: true } : {}),
  });

  if (proveResult.verdict === "refuted") {
    let cxInfo: CounterexampleInfo;
    if (proveResult.counterexample) {
      const cx = proveResult.counterexample;
      const input = `${beforeName}(${cx.args.map(formatValue).join(", ")})`;
      const beforeVal = formatValue(cx.oldValue);
      const afterVal = formatValue(cx.newValue);
      cxInfo = {
        source: "lean",
        summary: `${input}: before = ${beforeVal}, after = ${afterVal}`,
        input,
        before: beforeVal,
        after: afterVal,
      };
    } else if (proveResult.detail.includes("signature")) {
      cxInfo = { source: "signature", summary: proveResult.detail.replace(/\s+/g, " ") };
    } else {
      cxInfo = { source: "export-surface", summary: proveResult.detail.replace(/\s+/g, " ") };
    }
    return {
      file: pair.file,
      name,
      displayName: pair.displayName,
      changeKind: pair.changeKind,
      exported: pair.exported,
      verdict: "semantic-change",
      fuzz: { status: "skipped", tried: 0 },
      counterexample: cxInfo,
      reasons: [],
      summary: `refuted (${cxInfo.source}): ${cxInfo.summary}`,
    };
  }

  // Run differential fuzzing (both to confirm Lean-proven functions against runtime
  // edge cases and to catch semantic regressions outside the Lean subset).
  let fuzzRes: FuzzResult | undefined;
  let fuzzInfo: FuzzAuditInfo = { status: "skipped", tried: 0 };
  if (!opts.noFuzz) {
    fuzzRes = isPy
      ? await fuzzPythonSourcePair(beforeText, afterText, beforeName, Math.max(1500, opts.fuzzTimeoutMs), afterName)
      : await fuzzSourcePair(
          beforeText,
          afterText,
          beforeAbs,
          afterAbs,
          beforeName,
          opts.fuzzTimeoutMs,
          afterName,
          undefined,
          {
            beforeReadFile: opts.beforeReadFile,
            afterReadFile: opts.afterReadFile,
          },
        );
    if (fuzzRes.discrepancy) {
      const d = fuzzRes.discrepancy;
      fuzzInfo = {
        status: "discrepancy",
        tried: fuzzRes.tried,
        detail: `${d.label}: before=${d.before}, after=${d.after}`,
      };
      const cxInfo: CounterexampleInfo = {
        source: "fuzz",
        summary: `${d.label}: before = ${d.before}, after = ${d.after}`,
        input: d.label,
        before: d.before,
        after: d.after,
      };
      return {
        file: pair.file,
        name,
        displayName: pair.displayName,
        changeKind: pair.changeKind,
        exported: pair.exported,
        verdict: "semantic-change",
        fuzz: fuzzInfo,
        counterexample: cxInfo,
        reasons: [],
        summary: `${fuzzLabel} differential counterexample after ${d.tried} probe(s): ${cxInfo.summary}`,
      };
    } else if (fuzzRes.error) {
      fuzzInfo = { status: "error", tried: fuzzRes.tried, detail: fuzzRes.error };
    } else {
      fuzzInfo = { status: "passed", tried: fuzzRes.tried };
    }
  }

  if (proveResult.verdict === "proven") {
    const customAxioms = proveResult.customAxioms?.length ?? 0;
    const isTypeErasure = proveResult.proofMethod === "type-erasure";
    const fuzzClean = opts.noFuzz || isTypeErasure || fuzzInfo.status === "passed";
    if (customAxioms === 0 && fuzzClean) {
      const proofDesc = isTypeErasure
        ? "type-erasure (0 runtime tokens changed)"
        : `Lean proof (0 custom axioms; ${proveResult.proofBody ?? "verified"})`;
      const fuzzDesc =
        fuzzInfo.status === "passed"
          ? ` + ${fuzzLabel} fuzz clean (${fuzzInfo.tried} probes)`
          : fuzzInfo.status === "skipped"
            ? " (fuzz skipped)"
            : "";
      return {
        file: pair.file,
        name,
        displayName: pair.displayName,
        changeKind: pair.changeKind,
        exported: pair.exported,
        verdict: "proven",
        proofMethod: proveResult.proofMethod ?? "lean",
        leanProof: proveResult.proofBody,
        customAxioms: 0,
        axioms: proveResult.axioms ?? [],
        fuzz: fuzzInfo,
        reasons: [],
        summary: `${proofDesc}${fuzzDesc}`,
      };
    }
    const reasons: UnverifiedReason[] = [];
    if (customAxioms > 0) {
      reasons.push({
        side: "both",
        category: "proof-search",
        construct: "custom Lean axioms",
        message: `Lean proof depended on non-standard axiom(s): ${proveResult.customAxioms!.join(", ")}`,
      });
    }
    if (!fuzzClean && fuzzInfo.detail) {
      reasons.push({
        side: "both",
        category: "fuzz",
        construct: "JS differential fuzzing",
        message: `Lean proof succeeded (0 custom axioms), but JS differential fuzzer could not run: ${fuzzInfo.detail}`,
      });
    }
    return {
      file: pair.file,
      name,
      displayName: pair.displayName,
      changeKind: pair.changeKind,
      exported: pair.exported,
      verdict: "unverified",
      proofMethod: proveResult.proofMethod,
      leanProof: proveResult.proofBody,
      customAxioms,
      axioms: proveResult.axioms ?? [],
      fuzz: fuzzInfo,
      reasons,
      summary: reasons.map((r) => r.message).join("; "),
    };
  }

  // Unsupported or inconclusive (and differential fuzz did not find a counterexample):
  // collect ALL itemized blockers across both versions.
  const reasons: UnverifiedReason[] = isPy
    ? [
        ...(proveResult.beforeTranslateError
          ? [{ side: "before" as const, category: "syntax" as const, construct: "Python subset", message: proveResult.beforeTranslateError }]
          : []),
        ...(proveResult.afterTranslateError && proveResult.afterTranslateError !== proveResult.beforeTranslateError
          ? [{ side: "after" as const, category: "syntax" as const, construct: "Python subset", message: proveResult.afterTranslateError }]
          : []),
        ...(proveResult.verdict === "inconclusive"
          ? [
              {
                side: "both" as const,
                category: "proof-search" as const,
                construct: "proof search",
                message: `Lean tactics could not close equivalence goal within ${proveResult.totalAttempts ?? 0} attempt(s)`,
              },
            ]
          : []),
      ]
    : collectUnverifiedDiagnostics(
        beforeText,
        afterText,
        pair.beforeFile,
        pair.afterFile,
        beforeName,
        afterName,
        {
          beforeTranslateError: proveResult.beforeTranslateError,
          afterTranslateError: proveResult.afterTranslateError,
          proofNote:
            proveResult.verdict === "inconclusive"
              ? `Lean tactics could not close equivalence goal within ${proveResult.totalAttempts ?? 0} attempt(s) (no counterexample in bounded search)`
              : undefined,
          fuzzError: fuzzInfo.status === "error" ? fuzzInfo.detail : undefined,
        },
      );
  if (reasons.length === 0) {
    reasons.push({
      side: "both",
      category: "proof-search",
      construct: "unverified",
      message: proveResult.detail || "could not verify equivalence in Lean",
    });
  }

  const fuzzNote = fuzzInfo.status === "passed" ? ` (${fuzzLabel} fuzz: ${fuzzInfo.tried} probes clean, not a proof)` : "";
  return {
    file: pair.file,
    name,
    displayName: pair.displayName,
    changeKind: pair.changeKind,
    exported: pair.exported,
    verdict: "unverified",
    fuzz: fuzzInfo,
    reasons,
    summary: `${reasons.length} blocker(s): ${reasons.map((r) => r.construct).join(", ")}${fuzzNote}`,
  };
}

export async function auditGitDiff(opts: DiffAuditOptions): Promise<DiffAuditReport> {
  const spec = resolveDiffSpec(opts.cwd, opts.range, opts.base, opts.head);
  const rawChangedFiles = getChangedTsFiles(spec);
  const leanCwd = findLeanCwd(opts.cwd);
  const pairOpts: AuditPairOptions = {
    cwd: spec.cwd,
    leanCwd,
    timeoutMs: (opts.timeoutSec ?? 20) * 1000,
    fuzzTimeoutMs: opts.fuzzTimeoutMs ?? 150,
    noFuzz: opts.noFuzz ?? false,
    beforeReadFile: createGitFileReader(spec.cwd, spec.base),
    afterReadFile: spec.head ? createGitFileReader(spec.cwd, spec.head) : undefined,
  };
  let cachedRepoTsFiles: string[] | undefined;
  const getRepoTsFiles = (): string[] => {
    if (!cachedRepoTsFiles) cachedRepoTsFiles = listRepoTsFiles(spec.cwd, spec.head);
    return cachedRepoTsFiles;
  };
  const hasTestCandidate = rawChangedFiles.some(
    (f) => isTestFilePath(f.beforePath) && isTestFilePath(f.afterPath),
  );
  const changedFiles = hasTestCandidate
    ? filterAuditableChangedFiles(rawChangedFiles, spec.cwd, {
        beforeReadFile: pairOpts.beforeReadFile,
        afterReadFile: pairOpts.afterReadFile,
        repoTsFiles: getRepoTsFiles(),
        beforeRepoTsFiles: listRepoTsFiles(spec.cwd, spec.base),
      })
    : rawChangedFiles;

  const rawNonAddedPairs: ChangedCallablePair[] = [];
  const addedPairs: ChangedCallablePair[] = [];
  const tsChangedFiles = changedFiles.filter((f) => !isPythonPath(f.afterPath || f.beforePath));
  const pyChangedFiles = changedFiles.filter((f) => isPythonPath(f.afterPath || f.beforePath));
  for (const file of tsChangedFiles) {
    const pairs = extractChangedCallables(file);
    for (const pair of pairs) {
      if (pair.changeKind === "added") addedPairs.push(pair);
      else rawNonAddedPairs.push(pair);
    }
  }
  for (const file of pyChangedFiles) {
    const pairs = extractPythonChangedCallables(file);
    for (const pair of pairs) {
      if (pair.changeKind === "added") addedPairs.push(pair);
      else rawNonAddedPairs.push(pair);
    }
  }
  const tsNonAdded = rawNonAddedPairs.filter((p) => !isPythonPath(p.file));
  const pyNonAdded = rawNonAddedPairs.filter((p) => isPythonPath(p.file));
  const nonAddedPairs = [
    ...resolveCrossFileImportReplacements(tsChangedFiles, tsNonAdded, spec.cwd, {
      beforeReadFile: pairOpts.beforeReadFile,
      afterReadFile: pairOpts.afterReadFile,
    }),
    ...pyNonAdded,
  ];

  const entries: DiffFunctionReport[] = [];
  const importedFromByIdx: Array<string | undefined> = [];
  for (const pair of nonAddedPairs) {
    entries.push(await auditChangedPair(pair, pairOpts));
    importedFromByIdx.push(pair.importedFromFile);
  }

  const toAuditedOutcomes = (congruentSet?: ReadonlyMap<string, unknown>) =>
    entries.map((e, i) => ({
      file: e.file,
      name: e.name,
      displayName: e.displayName,
      changeKind: e.changeKind,
      verdict: e.verdict,
      proofMethod: e.proofMethod,
      customAxioms: e.customAxioms,
      axioms: e.axioms,
      fuzzStatus: e.fuzz.status,
      ...(importedFromByIdx[i] ? { importedFromFile: importedFromByIdx[i] } : {}),
      ...(congruentSet?.has(`${e.file}::${e.name}`) ? { congruent: true } : {}),
    }));

  // Upgrade unchanged transitive callers whose directly-modified callees are all proven
  // equivalent (with zero changed imports/non-fn decls/shadowing in their reachable closure).
  const congruentCallers =
    tsChangedFiles.length > 0
      ? computeCongruentUnchangedCallers(
          tsChangedFiles,
          toAuditedOutcomes(),
          spec.cwd,
          { beforeReadFile: pairOpts.beforeReadFile, afterReadFile: pairOpts.afterReadFile },
        )
      : new Map();
  for (const entry of entries) {
    const cong = congruentCallers.get(`${entry.file}::${entry.name}`);
    if (!cong) continue;
    const fuzzDesc =
      entry.fuzz.status === "passed"
        ? ` + JS fuzz clean (${entry.fuzz.tried} probes)`
        : entry.fuzz.status === "skipped"
          ? " (fuzz skipped)"
          : "";
    entry.verdict = "proven";
    entry.proofMethod = cong.proofMethod;
    entry.customAxioms = 0;
    entry.axioms = cong.axioms;
    entry.reasons = [];
    entry.summary =
      cong.provenCallees.length > 0
        ? `congruence: unchanged body; all modified callees proven (${cong.provenCallees.join(", ")})${fuzzDesc}`
        : `congruence: unchanged body; only type declarations changed${fuzzDesc}`;
  }

  if (addedPairs.length > 0) {
    const tsAdded = addedPairs.filter((p) => !isPythonPath(p.afterFile));
    const coveredAdded =
      tsAdded.length > 0
        ? computeCrossFileCoveredAddedCallables(
            tsChangedFiles,
            tsAdded,
            toAuditedOutcomes(congruentCallers),
            spec.cwd,
            { afterReadFile: pairOpts.afterReadFile, repoTsFiles: getRepoTsFiles() },
          )
        : new Set<string>();
    for (const pair of addedPairs) {
      const key = `${pair.afterFile}::${pair.afterName ?? ""}`;
      if (coveredAdded.has(key)) continue;
      entries.push(await auditChangedPair(pair, pairOpts));
    }
  }

  let proven = 0;
  let semanticChange = 0;
  let unverified = 0;
  for (const e of entries) {
    if (e.verdict === "proven") proven += 1;
    else if (e.verdict === "semantic-change") semanticChange += 1;
    else unverified += 1;
  }

  return {
    version: 1,
    range: spec.rangeLabel,
    base: spec.base,
    head: spec.head ?? "WORKTREE",
    counts: {
      total: entries.length,
      proven,
      semanticChange,
      unverified,
    },
    entries,
  };
}

function escapeMdCell(text: string): string {
  return text.replace(/\|/g, "\\|").replace(/\r?\n/g, " ");
}

function verdictBadge(verdict: AssuranceVerdict): string {
  if (verdict === "proven") return "✅ `proven`";
  if (verdict === "semantic-change") return "❌ `semantic-change`";
  return "⚠️ `unverified`";
}

export function formatDiffMarkdown(report: DiffAuditReport): string {
  const lines: string[] = [];
  lines.push(`## Reproof Diff Assurance Report (\`${report.range}\`)`);
  lines.push("");
  lines.push(
    `**Summary:** ${report.counts.total} changed function(s) — ` +
      `**${report.counts.proven}** proven, ` +
      `**${report.counts.semanticChange}** semantic-change, ` +
      `**${report.counts.unverified}** unverified`,
  );
  lines.push("");

  if (report.entries.length === 0) {
    lines.push("_No changed TypeScript or Python functions or methods detected in this diff._");
    return lines.join("\n");
  }

  lines.push("| File | Function | Change | Verdict | Details |");
  lines.push("|------|----------|--------|---------|---------|");
  for (const e of report.entries) {
    let details: string;
    if (e.verdict === "proven") {
      details = e.summary;
    } else if (e.verdict === "semantic-change") {
      details = e.counterexample ? `Counterexample (${e.counterexample.source}): \`${e.counterexample.summary}\`` : e.summary;
    } else {
      details = e.reasons.map((r) => `\`${r.construct}\``).join(", ");
    }
    lines.push(
      `| \`${escapeMdCell(e.file)}\` | \`${escapeMdCell(e.displayName)}\` | ${e.changeKind} | ${verdictBadge(e.verdict)} | ${escapeMdCell(details)} |`,
    );
  }

  const semanticEntries = report.entries.filter((e) => e.verdict === "semantic-change");
  if (semanticEntries.length > 0) {
    lines.push("");
    lines.push("### Semantic Changes Detected");
    for (const e of semanticEntries) {
      lines.push(`- **\`${e.file}\` → \`${e.displayName}\`**: ${e.summary}`);
      if (e.counterexample?.input) {
        lines.push(`  - Input: \`${e.counterexample.input}\``);
        if (e.counterexample.before !== undefined) lines.push(`  - Before: \`${e.counterexample.before}\``);
        if (e.counterexample.after !== undefined) lines.push(`  - After: \`${e.counterexample.after}\``);
      }
    }
  }

  const unverifiedEntries = report.entries.filter((e) => e.verdict === "unverified");
  if (unverifiedEntries.length > 0) {
    lines.push("");
    lines.push("### Unverified Functions — Itemized Reasons");
    for (const e of unverifiedEntries) {
      lines.push(`- **\`${e.file}\` → \`${e.displayName}\`** (${e.reasons.length} reason${e.reasons.length === 1 ? "" : "s"}):`);
      for (const r of e.reasons) {
        const loc = r.location ? ` (${r.location})` : "";
        const sideTag = r.side === "both" ? "" : ` [${r.side}]`;
        lines.push(`  - **[${r.category}]** \`${r.construct}\`${sideTag}: ${r.message}${loc}`);
      }
      if (e.fuzz.status === "passed") {
        lines.push(`  - _Note: JS differential fuzzing ran ${e.fuzz.tried} adversarial probe(s) with no discrepancy (not a formal proof)._`);
      }
    }
  }

  return lines.join("\n");
}

export function formatDiffTerminal(report: DiffAuditReport): string {
  const lines: string[] = [];
  lines.push(`reproof diff (${report.range}): ${report.counts.total} changed function(s)`);
  if (report.entries.length === 0) {
    lines.push("  (no changed TypeScript functions or methods detected)");
    return lines.join("\n");
  }
  for (const e of report.entries) {
    const icon = e.verdict === "proven" ? "✓" : e.verdict === "semantic-change" ? "✗" : "?";
    lines.push(`${icon} [${e.verdict}] ${e.file} :: ${e.displayName} (${e.changeKind})`);
    if (e.verdict === "proven") {
      lines.push(`    ${e.summary}`);
    } else if (e.verdict === "semantic-change") {
      lines.push(`    ${e.summary}`);
      if (e.counterexample?.input) {
        lines.push(`    input:  ${e.counterexample.input}`);
        if (e.counterexample.before !== undefined) lines.push(`    before: ${e.counterexample.before}`);
        if (e.counterexample.after !== undefined) lines.push(`    after:  ${e.counterexample.after}`);
      }
    } else {
      lines.push(`    could not verify (${e.reasons.length} reason${e.reasons.length === 1 ? "" : "s"}):`);
      for (const r of e.reasons) {
        const sideTag = r.side === "both" ? "" : ` [${r.side}]`;
        const loc = r.location ? ` @ ${r.location}` : "";
        lines.push(`      - [${r.category}] ${r.construct}${sideTag}: ${r.message}${loc}`);
      }
      if (e.fuzz.status === "passed") {
        lines.push(`      (JS differential fuzz: ${e.fuzz.tried} probe(s) clean; not a formal proof)`);
      }
    }
  }
  lines.push(
    `\nSummary: ${report.counts.proven} proven, ${report.counts.semanticChange} semantic-change, ${report.counts.unverified} unverified`,
  );
  return lines.join("\n");
}

export async function diffMain(argv: string[]): Promise<number> {
  let range: string | undefined;
  let base: string | undefined;
  let head: string | undefined;
  let cwd = process.cwd();
  let timeoutSec = 20;
  let fuzzTimeoutMs = 150;
  let noFuzz = false;
  let strict = false;
  let json = false;
  let markdown = false;
  let outPath: string | undefined;

  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i]!;
    if (a === "--help" || a === "-h") {
      console.log(DIFF_USAGE);
      return 0;
    } else if (a === "--base") base = argv[++i];
    else if (a === "--head") head = argv[++i];
    else if (a === "--cwd") cwd = argv[++i] ?? cwd;
    else if (a === "--timeout") timeoutSec = Number(argv[++i]);
    else if (a === "--fuzz-timeout-ms") fuzzTimeoutMs = Number(argv[++i]);
    else if (a === "--no-fuzz") noFuzz = true;
    else if (a === "--strict") strict = true;
    else if (a === "--json") json = true;
    else if (a === "--markdown" || a === "--md") markdown = true;
    else if (a === "--out") outPath = argv[++i];
    else if (!a.startsWith("-") && !range) range = a;
    else {
      console.error(`reproof diff: unknown argument '${a}'\n${DIFF_USAGE}`);
      return 1;
    }
  }

  if (!Number.isFinite(timeoutSec) || timeoutSec <= 0) {
    console.error("reproof diff: --timeout must be a positive number of seconds");
    return 1;
  }
  if (!Number.isFinite(fuzzTimeoutMs) || fuzzTimeoutMs <= 0) {
    console.error("reproof diff: --fuzz-timeout-ms must be a positive number of milliseconds");
    return 1;
  }
  if (json && markdown) {
    console.error("reproof diff: --json and --markdown cannot be combined");
    return 1;
  }

  let report: DiffAuditReport;
  try {
    report = await auditGitDiff({ cwd, range, base, head, timeoutSec, fuzzTimeoutMs, noFuzz });
  } catch (e) {
    console.error(`reproof diff: ${e instanceof Error ? e.message : String(e)}`);
    return 1;
  }

  const formatted = json
    ? JSON.stringify(report, null, 2)
    : markdown
      ? formatDiffMarkdown(report)
      : formatDiffTerminal(report);

  if (outPath) {
    const fileContent = json ? JSON.stringify(report, null, 2) : formatDiffMarkdown(report);
    writeFileSync(resolve(outPath), fileContent + "\n", "utf8");
  }
  console.log(formatted);

  if (report.counts.semanticChange > 0) return 2;
  if (strict && report.counts.unverified > 0) return 3;
  return 0;
}
