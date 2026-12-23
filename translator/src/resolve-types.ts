// On-demand cross-file TypeScript type/interface/class-member loader for reproof.
// Resolves relative imports (including .js -> .ts ESM specifiers) so Pick<Class, K>,
// Omit<T, K>, and imported interfaces/type aliases work across files without
// translating unrelated runtime code in imported modules.
import { existsSync, readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import ts from "typescript";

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
}

export function collectModuleTypes(sf: ts.SourceFile, dir: string): ModuleTypeEnv {
  const typeAliases = new Map<string, ts.TypeNode>();
  const interfaces = new Map<string, ts.InterfaceDeclaration>();
  const classes = new Map<string, ts.ClassDeclaration>();
  const importedFrom = new Map<string, ImportedSymbol>();

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt)) {
      const spec = ts.isStringLiteral(stmt.moduleSpecifier) ? stmt.moduleSpecifier.text : "";
      const clause = stmt.importClause;
      if (!spec || !clause) continue;
      if (clause.namedBindings && ts.isNamedImports(clause.namedBindings)) {
        for (const el of clause.namedBindings.elements) {
          const local = el.name.text;
          const exportedName = el.propertyName ? el.propertyName.text : local;
          importedFrom.set(local, { spec, exportedName });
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

  return { dir, sf, typeAliases, interfaces, classes, importedFrom };
}

function resolveTsFile(searchDirs: readonly string[], spec: string): string | undefined {
  if (!spec.startsWith(".")) return undefined;
  const stem = spec.replace(/\.(mjs|cjs|js)$/i, "");
  const candidates = [
    `${stem}.ts`,
    `${stem}.tsx`,
    `${stem}/index.ts`,
    spec,
  ];
  for (const dir of searchDirs) {
    for (const rel of candidates) {
      const full = resolve(dir, rel);
      if (existsSync(full)) return full;
    }
  }
  return undefined;
}

export class CrossFileTypeLoader {
  private readonly cache = new Map<string, ModuleTypeEnv>();

  constructor(private readonly fallbackDirs: readonly string[]) {}

  loadModule(fromDir: string, spec: string): ModuleTypeEnv | undefined {
    const dirs = fromDir ? [fromDir, ...this.fallbackDirs] : this.fallbackDirs;
    const filePath = resolveTsFile(dirs, spec);
    if (!filePath) return undefined;
    const cached = this.cache.get(filePath);
    if (cached) return cached;
    const text = readFileSync(filePath, "utf8");
    const sf = ts.createSourceFile(filePath, text, ts.ScriptTarget.Latest, true);
    const env = collectModuleTypes(sf, dirname(filePath));
    this.cache.set(filePath, env);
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
