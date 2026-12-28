// On-demand cross-file TypeScript type/interface/class-member loader for reproof.
// Resolves relative imports (including .js -> .ts ESM specifiers, extensionless
// paths, /index.ts, and barrel re-exports) using an optional virtual file reader
// so git-ref diffs never leak working-tree edits.
import { readFileSync, statSync } from "node:fs";
import { dirname, resolve } from "node:path";
import ts from "typescript";

/** Virtual file reader returning file contents at `absPath`, or `null` if absent. */
export type VirtualFileReader = (absPath: string) => string | null;

export interface ImportedSymbol {
  spec: string;
  exportedName: string;
}

export interface ModuleTypeEnv {
  dir: string;
  sf: ts.SourceFile;
  typeAliases: Map<string, ts.TypeNode>;
  interfaces: Map<string, ts.InterfaceDeclaration>;
  classes: Map<string, ts.ClassDeclaration>;
  importedFrom: Map<string, ImportedSymbol>;
  reexports: Map<string, ImportedSymbol>;
  starReexports: string[];
}

export function readDiskTsFile(absPath: string): string | null {
  try {
    if (!statSync(absPath).isFile()) return null;
    return readFileSync(absPath, "utf8");
  } catch {
    return null;
  }
}

export function isRelativeSpecifier(spec: string): boolean {
  return spec.startsWith("./") || spec.startsWith("../") || spec === "." || spec === "..";
}

const isDeclFile = (p: string): boolean => /\.d\.[cm]?ts$/i.test(p);
const isTsSourceFile = (p: string): boolean => /\.[cm]?tsx?$/i.test(p) && !isDeclFile(p);

/** Resolve a relative TypeScript specifier (supporting ESM `.js`/`.mjs`/`.cjs` -> `.ts`/`.tsx`/`.mts`/`.cts`,
 *  extensionless imports, and `/index.ts`) via `readFile` (defaulting to disk `fs`). */
export function resolveRelativeTsFile(
  searchDirs: readonly string[],
  spec: string,
  readFile: VirtualFileReader = readDiskTsFile,
): { filePath: string; text: string } | undefined {
  if (!isRelativeSpecifier(spec)) return undefined;
  const stripped =
    spec.endsWith(".js")
      ? spec.slice(0, -3)
      : spec.endsWith(".mjs") || spec.endsWith(".cjs")
        ? spec.slice(0, -4)
        : undefined;
  const stem = stripped ?? spec;
  const candidates: string[] = [];
  if (isTsSourceFile(spec)) {
    candidates.push(spec);
  }
  candidates.push(
    `${stem}.ts`,
    `${stem}.tsx`,
    `${stem}.mts`,
    `${stem}.cts`,
    `${stem}/index.ts`,
    `${stem}/index.tsx`,
  );
  const seen = new Set<string>();
  for (const dir of searchDirs) {
    if (!dir) continue;
    for (const rel of candidates) {
      const full = resolve(dir, rel);
      if (seen.has(full) || !isTsSourceFile(full)) continue;
      seen.add(full);
      const text = readFile(full);
      if (text !== null) return { filePath: full, text };
    }
  }
  return undefined;
}

export function collectModuleTypes(sf: ts.SourceFile, dir: string): ModuleTypeEnv {
  const typeAliases = new Map<string, ts.TypeNode>();
  const interfaces = new Map<string, ts.InterfaceDeclaration>();
  const classes = new Map<string, ts.ClassDeclaration>();
  const importedFrom = new Map<string, ImportedSymbol>();
  const reexports = new Map<string, ImportedSymbol>();
  const starReexports: string[] = [];

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt)) {
      const spec = ts.isStringLiteral(stmt.moduleSpecifier) ? stmt.moduleSpecifier.text : "";
      const clause = stmt.importClause;
      if (!spec || !clause) continue;
      if (clause.name) {
        importedFrom.set(clause.name.text, { spec, exportedName: "default" });
      }
      if (clause.namedBindings && ts.isNamedImports(clause.namedBindings)) {
        for (const el of clause.namedBindings.elements) {
          const local = el.name.text;
          const exportedName = el.propertyName ? el.propertyName.text : local;
          importedFrom.set(local, { spec, exportedName });
        }
      }
    } else if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const spec = stmt.moduleSpecifier.text;
      if (!stmt.exportClause) {
        starReexports.push(spec);
      } else if (ts.isNamedExports(stmt.exportClause)) {
        for (const el of stmt.exportClause.elements) {
          const exported = el.name.text;
          const sourceName = el.propertyName ? el.propertyName.text : exported;
          reexports.set(exported, { spec, exportedName: sourceName });
        }
      }
    } else if (ts.isTypeAliasDeclaration(stmt) && !stmt.typeParameters?.length) {
      typeAliases.set(stmt.name.text, stmt.type);
    } else if (ts.isInterfaceDeclaration(stmt) && !stmt.typeParameters?.length) {
      interfaces.set(stmt.name.text, stmt);
    } else if (ts.isClassDeclaration(stmt) && stmt.name && !stmt.typeParameters?.length) {
      classes.set(stmt.name.text, stmt);
    }
  }

  return { dir, sf, typeAliases, interfaces, classes, importedFrom, reexports, starReexports };
}

export class CrossFileTypeLoader {
  private readonly cache = new Map<string, ModuleTypeEnv>();

  constructor(
    private readonly fallbackDirs: readonly string[],
    private readonly readFile: VirtualFileReader = readDiskTsFile,
  ) {}

  loadModule(fromDir: string, spec: string): ModuleTypeEnv | undefined {
    const dirs = fromDir ? [fromDir, ...this.fallbackDirs] : this.fallbackDirs;
    const hit = resolveRelativeTsFile(dirs, spec, this.readFile);
    if (!hit) return undefined;
    const cached = this.cache.get(hit.filePath);
    if (cached) return cached;
    const sf = ts.createSourceFile(hit.filePath, hit.text, ts.ScriptTarget.Latest, true);
    const env = collectModuleTypes(sf, dirname(hit.filePath));
    this.cache.set(hit.filePath, env);
    return env;
  }
}

/** Extract string-literal keys from a Pick/Omit key type (e.g. `'a' | 'b'`). */
export function extractStringKeys(node: ts.TypeNode): string[] | undefined {
  if (ts.isParenthesizedTypeNode(node)) return extractStringKeys(node.type);
  if (ts.isLiteralTypeNode(node) && ts.isStringLiteral(node.literal)) return [node.literal.text];
  if (ts.isUnionTypeNode(node)) {
    const out: string[] = [];
    for (const m of node.types) {
      const sub = extractStringKeys(m);
      if (!sub) return undefined;
      out.push(...sub);
    }
    return out;
  }
  return undefined;
}
