// Python git-diff callable extractor for `reproof diff`.
//
// Extracts modified, added, removed, and renamed Python top-level functions and
// class methods from `.py` files, producing the exact same `ChangedCallablePair[]`
// consumed by `diff.ts`.

import type { ChangedCallablePair, ChangedFile } from "../../diff-extract.js";
import { erasedPyAstEqual, parsePythonAst, type PyAstNode } from "./py-ast.js";

interface PyCallableInfo {
  name: string;
  displayName: string;
  exported: boolean;
  startLine: number;
  endLine: number;
  bodyDump: string;
  fullDump: string;
}

function asNodes(v: unknown): PyAstNode[] {
  return Array.isArray(v) ? (v as PyAstNode[]) : [];
}

function stripAttrs(node: unknown): unknown {
  if (Array.isArray(node)) return node.map(stripAttrs);
  if (!node || typeof node !== "object") return node;
  const out: Record<string, unknown> = {};
  for (const [k, v] of Object.entries(node as Record<string, unknown>)) {
    if (k === "lineno" || k === "end_lineno") continue;
    out[k] = stripAttrs(v);
  }
  return out;
}

function stripDocstring(body: PyAstNode[]): PyAstNode[] {
  if (
    body.length > 0 &&
    body[0]!._type === "Expr" &&
    body[0]!.value &&
    typeof body[0]!.value === "object" &&
    (body[0]!.value as PyAstNode)._type === "Constant" &&
    typeof (body[0]!.value as PyAstNode).value === "string"
  ) {
    return body.slice(1);
  }
  return body;
}

function extractModuleAll(mod: PyAstNode): Set<string> | null {
  for (const stmt of asNodes(mod.body)) {
    if (stmt._type === "Assign") {
      const tgts = asNodes(stmt.targets);
      if (tgts.length === 1 && tgts[0]!._type === "Name" && tgts[0]!.id === "__all__") {
        const val = stmt.value as PyAstNode | undefined;
        if (val && (val._type === "List" || val._type === "Tuple")) {
          const names = new Set<string>();
          for (const e of asNodes(val.elts)) {
            if (e._type === "Constant" && typeof e.value === "string") names.add(e.value);
          }
          return names;
        }
      }
    }
  }
  return null;
}

function extractPyCallables(source: string): {
  callables: Map<string, PyCallableInfo>;
  topLevelSig: string;
} {
  const callables = new Map<string, PyCallableInfo>();
  const mod = parsePythonAst(source);
  const allExports = extractModuleAll(mod);
  const nonCallableStmts: unknown[] = [];

  for (const stmt of stripDocstring(asNodes(mod.body))) {
    if ((stmt._type === "FunctionDef" || stmt._type === "AsyncFunctionDef") && typeof stmt.name === "string") {
      const fnName = stmt.name;
      const exported = allExports ? allExports.has(fnName) : !fnName.startsWith("_");
      const cleanBody = stripDocstring(asNodes(stmt.body));
      callables.set(fnName, {
        name: fnName,
        displayName: fnName,
        exported,
        startLine: stmt.lineno ?? 1,
        endLine: stmt.end_lineno ?? stmt.lineno ?? 1,
        bodyDump: JSON.stringify(stripAttrs(cleanBody)),
        fullDump: JSON.stringify(stripAttrs({ ...stmt, body: cleanBody })),
      });
    } else if (stmt._type === "ClassDef" && typeof stmt.name === "string") {
      const clsName = stmt.name;
      const clsExported = allExports ? allExports.has(clsName) : !clsName.startsWith("_");
      for (const m of stripDocstring(asNodes(stmt.body))) {
        if ((m._type === "FunctionDef" || m._type === "AsyncFunctionDef") && typeof m.name === "string") {
          const key = `${clsName}.${m.name}`;
          const exported = clsExported && (!m.name.startsWith("_") || (m.name.startsWith("__") && m.name.endsWith("__")));
          const cleanBody = stripDocstring(asNodes(m.body));
          callables.set(key, {
            name: key,
            displayName: key,
            exported,
            startLine: m.lineno ?? 1,
            endLine: m.end_lineno ?? m.lineno ?? 1,
            bodyDump: JSON.stringify(stripAttrs(cleanBody)),
            fullDump: JSON.stringify(stripAttrs({ ...m, body: cleanBody })),
          });
        }
      }
    } else if (stmt._type !== "Import" && stmt._type !== "ImportFrom") {
      nonCallableStmts.push(stripAttrs(stmt));
    }
  }

  return { callables, topLevelSig: JSON.stringify(nonCallableStmts) };
}

export function isPythonTestFilePath(filePath: string): boolean {
  const norm = filePath.replace(/\\/g, "/");
  return (
    /(?:^|\/)test_[^/]+\.py$/i.test(norm) ||
    /_test\.py$/i.test(norm) ||
    /(?:^|\/)conftest\.py$/i.test(norm) ||
    /(?:^|\/)(?:tests?|__tests__|fixtures?|examples?|benchmarks?)\//i.test(norm)
  );
}

export function extractPythonChangedCallables(file: ChangedFile): ChangedCallablePair[] {
  const beforeText = file.beforeText;
  const afterText = file.afterText;
  const targetPath = file.afterPath || file.beforePath;

  if (beforeText !== null && afterText !== null && erasedPyAstEqual(beforeText, afterText)) {
    return [];
  }

  let beforeInfo: { callables: Map<string, PyCallableInfo>; topLevelSig: string } = {
    callables: new Map(),
    topLevelSig: "[]",
  };
  let afterInfo: { callables: Map<string, PyCallableInfo>; topLevelSig: string } = {
    callables: new Map(),
    topLevelSig: "[]",
  };

  try {
    if (beforeText !== null) beforeInfo = extractPyCallables(beforeText);
    if (afterText !== null) afterInfo = extractPyCallables(afterText);
  } catch {
    return [
      {
        file: targetPath,
        beforeFile: file.beforePath,
        afterFile: file.afterPath,
        changeKind: "top-level",
        displayName: "<module-top-level>",
        exported: true,
        beforeText,
        afterText,
      },
    ];
  }

  const pairs: ChangedCallablePair[] = [];
  const removedOnly: PyCallableInfo[] = [];
  const addedOnly: PyCallableInfo[] = [];

  for (const [name, b] of beforeInfo.callables.entries()) {
    const a = afterInfo.callables.get(name);
    if (!a) {
      removedOnly.push(b);
      continue;
    }
    if (b.fullDump !== a.fullDump) {
      pairs.push({
        file: targetPath,
        beforeFile: file.beforePath,
        afterFile: file.afterPath,
        changeKind: "modified",
        beforeName: b.name,
        afterName: a.name,
        displayName: a.displayName,
        exported: b.exported || a.exported,
        beforeText,
        afterText,
        beforeLine: b.startLine,
        afterLine: a.startLine,
      });
    }
  }

  for (const [name, a] of afterInfo.callables.entries()) {
    if (!beforeInfo.callables.has(name)) {
      addedOnly.push(a);
    }
  }

  // Pair identical-body renames
  const matchedAdded = new Set<string>();
  const remainingRemoved: PyCallableInfo[] = [];
  for (const rem of removedOnly) {
    const match = addedOnly.find((add) => !matchedAdded.has(add.name) && add.bodyDump === rem.bodyDump);
    if (match) {
      matchedAdded.add(match.name);
      pairs.push({
        file: targetPath,
        beforeFile: file.beforePath,
        afterFile: file.afterPath,
        changeKind: "renamed",
        beforeName: rem.name,
        afterName: match.name,
        displayName: `${rem.displayName} -> ${match.displayName}`,
        exported: rem.exported || match.exported,
        beforeText,
        afterText,
        beforeLine: rem.startLine,
        afterLine: match.startLine,
      });
    } else {
      remainingRemoved.push(rem);
    }
  }

  for (const rem of remainingRemoved) {
    pairs.push({
      file: targetPath,
      beforeFile: file.beforePath,
      afterFile: file.afterPath,
      changeKind: "removed",
      beforeName: rem.name,
      displayName: rem.displayName,
      exported: rem.exported,
      beforeText,
      afterText,
      beforeLine: rem.startLine,
    });
  }

  for (const add of addedOnly) {
    if (matchedAdded.has(add.name)) continue;
    pairs.push({
      file: targetPath,
      beforeFile: file.beforePath,
      afterFile: file.afterPath,
      changeKind: "added",
      afterName: add.name,
      displayName: add.displayName,
      exported: add.exported,
      beforeText,
      afterText,
      afterLine: add.startLine,
    });
  }

  if (pairs.length === 0 && beforeInfo.topLevelSig !== afterInfo.topLevelSig) {
    pairs.push({
      file: targetPath,
      beforeFile: file.beforePath,
      afterFile: file.afterPath,
      changeKind: "top-level",
      displayName: "<module-top-level>",
      exported: true,
      beforeText,
      afterText,
    });
  }

  return pairs;
}
