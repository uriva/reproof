// Export-surface diff + untyped-caller guard.
//
// When a refactor removes or changes the kind of a runtime export (e.g.
// dissolving `export class Validator` into plain exported functions), `tsc`
// catches unmigrated TypeScript callers, but cannot see untyped files
// (.cjs, .mjs, .js, <script> blocks in .html) that dynamically import or
// require the built output. This check runs automatically on every `reproof`
// invocation whenever a runtime export is removed or changes kind.
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { dirname, extname, join, relative, resolve } from "node:path";
import ts from "typescript";

export type RuntimeExportKind = "class" | "function" | "value" | "enum" | "reexport";

export interface RuntimeExport {
  name: string;
  kind: RuntimeExportKind;
}

export interface BreakingExportChange {
  name: string;
  beforeKind: RuntimeExportKind;
  afterKind: RuntimeExportKind | null;
}

export interface UntypedCallerHit {
  change: BreakingExportChange;
  file: string;
  line: number;
  snippet: string;
}

const SKIP_DIRS = new Set([
  "node_modules",
  "build",
  "dist",
  ".git",
  ".lake",
  "generated",
  "coverage",
  ".next",
  "out",
  "target",
  "native-build",
]);

const UNTYPED_JS_EXTS = new Set([".js", ".cjs", ".mjs"]);
const HTML_EXTS = new Set([".html", ".htm"]);

/** Collect all non-type-only runtime exports declared in a TS/JS source file. */
export function extractRuntimeExports(sourceText: string, fileName = "file.ts"): Map<string, RuntimeExportKind> {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const exports = new Map<string, RuntimeExportKind>();

  const hasModifier = (node: ts.Node, kind: ts.SyntaxKind): boolean => {
    if (!ts.canHaveModifiers(node)) return false;
    const mods = ts.getModifiers(node);
    return !!mods && mods.some((m) => m.kind === kind);
  };

  sf.forEachChild((node) => {
    if (hasModifier(node, ts.SyntaxKind.DeclareKeyword)) return;

    if (ts.isExportDeclaration(node)) {
      if (node.isTypeOnly || !node.exportClause || !ts.isNamedExports(node.exportClause)) return;
      for (const spec of node.exportClause.elements) {
        if (spec.isTypeOnly) continue;
        exports.set(spec.name.text, "reexport");
      }
      return;
    }

    if (!hasModifier(node, ts.SyntaxKind.ExportKeyword)) return;

    if (ts.isClassDeclaration(node) && node.name) {
      exports.set(node.name.text, "class");
    } else if (ts.isFunctionDeclaration(node) && node.name) {
      exports.set(node.name.text, "function");
    } else if (ts.isEnumDeclaration(node)) {
      exports.set(node.name.text, "enum");
    } else if (ts.isVariableStatement(node)) {
      for (const decl of node.declarationList.declarations) {
        if (ts.isIdentifier(decl.name)) {
          const init = decl.initializer;
          const kind: RuntimeExportKind =
            init && (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) ? "function" : "value";
          exports.set(decl.name.text, kind);
        }
      }
    }
  });

  return exports;
}

/** Return runtime exports that were removed or changed incompatibly (e.g. class <-> non-class). */
export function diffRuntimeExports(
  beforeText: string,
  afterText: string,
  beforeName = "before.ts",
  afterName = "after.ts",
): BreakingExportChange[] {
  const before = extractRuntimeExports(beforeText, beforeName);
  const after = extractRuntimeExports(afterText, afterName);
  const changes: BreakingExportChange[] = [];

  for (const [name, beforeKind] of before.entries()) {
    const afterKind = after.get(name) ?? null;
    if (afterKind === null) {
      changes.push({ name, beforeKind, afterKind: null });
    } else if ((beforeKind === "class") !== (afterKind === "class")) {
      changes.push({ name, beforeKind, afterKind });
    }
  }
  return changes;
}

function findScanRoot(afterFilePath: string): string | null {
  const startDir = dirname(resolve(afterFilePath));
  if (!existsSync(startDir)) return null;
  let dir = startDir;
  for (;;) {
    if (existsSync(join(dir, ".git"))) return dir;
    const parent = dirname(dir);
    if (parent === dir) return null;
    dir = parent;
  }
}

function collectUntypedFiles(rootDir: string, skipPaths: Set<string>): string[] {
  const out: string[] = [];
  const walk = (dir: string): void => {
    let entries;
    try {
      entries = readdirSync(dir, { withFileTypes: true });
    } catch {
      return;
    }
    for (const entry of entries) {
      if (entry.isDirectory()) {
        if (!SKIP_DIRS.has(entry.name)) walk(join(dir, entry.name));
        continue;
      }
      if (!entry.isFile()) continue;
      if (entry.name.endsWith(".min.js")) continue;
      const ext = extname(entry.name).toLowerCase();
      if (!UNTYPED_JS_EXTS.has(ext) && !HTML_EXTS.has(ext)) continue;
      const full = resolve(dir, entry.name);
      if (skipPaths.has(full)) continue;
      try {
        if (statSync(full).size > 2 * 1024 * 1024) continue;
      } catch {
        continue;
      }
      out.push(full);
    }
  };
  walk(rootDir);
  return out;
}

function extractSearchableLines(filePath: string, text: string): Array<{ line: number; text: string }> {
  const ext = extname(filePath).toLowerCase();
  const lines = text.split(/\r?\n/);
  if (!HTML_EXTS.has(ext)) {
    return lines.map((l, idx) => ({ line: idx + 1, text: l }));
  }
  const result: Array<{ line: number; text: string }> = [];
  let inScript = false;
  for (let i = 0; i < lines.length; i++) {
    const l = lines[i]!;
    if (/<script\b/i.test(l)) inScript = true;
    if (inScript) result.push({ line: i + 1, text: l });
    if (/<\/script>/i.test(l)) inScript = false;
  }
  return result;
}

function stripLineComment(line: string): string {
  // Simple heuristic: ignore full-line // comments (avoid breaking URLs like https://).
  const trimmed = line.trimStart();
  if (trimmed.startsWith("//") || trimmed.startsWith("*")) return "";
  return line;
}

/**
 * Check whether any untyped file (.js/.cjs/.mjs/.html) in the enclosing git
 * repository still references a runtime export that was removed or changed
 * incompatibly between `beforeText` and `afterText`.
 */
export function checkUntypedCallers(
  beforeText: string,
  afterText: string,
  beforeName: string,
  afterName: string,
  scanRootOverride?: string,
): UntypedCallerHit[] {
  const changes = diffRuntimeExports(beforeText, afterText, beforeName, afterName);
  if (changes.length === 0) return [];

  const root = scanRootOverride ? resolve(scanRootOverride) : findScanRoot(afterName);
  if (!root) return [];

  const skipPaths = new Set([resolve(beforeName), resolve(afterName)]);
  const files = collectUntypedFiles(root, skipPaths);
  const patterns = changes.map((change) => ({
    change,
    regex: new RegExp(`\\b${change.name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`),
  }));

  const hits: UntypedCallerHit[] = [];
  for (const file of files) {
    let text: string;
    try {
      text = readFileSync(file, "utf8");
    } catch {
      continue;
    }
    // Fast pre-check before splitting lines
    const matching = patterns.filter((p) => p.regex.test(text));
    if (matching.length === 0) continue;

    const relFile = relative(root, file);
    for (const { line, text: lineText } of extractSearchableLines(file, text)) {
      const code = stripLineComment(lineText);
      if (!code) continue;
      for (const { change, regex } of matching) {
        if (regex.test(code)) {
          hits.push({ change, file: relFile, line, snippet: lineText.trim() });
        }
      }
    }
  }
  return hits;
}

export function formatUntypedCallerRefutation(hits: UntypedCallerHit[]): string {
  const byName = new Map<string, { change: BreakingExportChange; refs: UntypedCallerHit[] }>();
  for (const hit of hits) {
    const existing = byName.get(hit.change.name);
    if (existing) existing.refs.push(hit);
    else byName.set(hit.change.name, { change: hit.change, refs: [hit] });
  }
  const lines: string[] = [];
  for (const { change, refs } of byName.values()) {
    const what = change.afterKind
      ? `runtime export '${change.name}' changed kind (${change.beforeKind} → ${change.afterKind})`
      : `removed runtime export '${change.name}' (${change.beforeKind})`;
    lines.push(`${what} is still referenced by untyped file(s):`);
    for (const r of refs.slice(0, 10)) {
      lines.push(`  ${r.file}:${r.line}: ${r.snippet}`);
    }
    if (refs.length > 10) lines.push(`  ... and ${refs.length - 10} more reference(s)`);
  }
  return lines.join("\n");
}
