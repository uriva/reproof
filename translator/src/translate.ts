// TS-subset -> Lean translator.
//
// Deliberately strict: anything outside the modelled subset is a loud
// TranslateError, never a silent mistranslation.
//
// Supported subset:
//   - top-level function declarations, const arrow functions, type aliases,
//     interfaces, literal const tables, and named value imports (inferred
//     by executing real library code via inferlib.ts)
//   - types: number (Int), boolean (Bool), string (String), tuples [A, B],
//     arrays T[] / Array<T> / readonly T[], records { a: T; b: U },
//     nullable T | null | undefined (Option T), Promise<T> / T | Promise<T>
//     (algebraic TsAsync T), and function types
//   - statements: const/let (incl. object/array destructuring), local
//     reassignments (=, +=, -=, *=, ++, --, local arr.push), return,
//     if/else (with Option null/undefined narrowing), blocks, structured
//     for-of and indexed for-loops (compiled to List.foldl / tsRange), and
//     async/await statements
//   - expressions: literals (incl. typed [] and null/undefined), operators,
//     ternary, ?? nullish coalescing, records & spread updates, tuple/list/
//     record access, array methods (map, filter, find, reduce, some, every,
//     flatMap, concat, includes, slice), string methods (toString, padStart,
//     slice), Math.min/max, Promise.resolve/reject/all, .then/.catch, isPromise
import { createHash } from "node:crypto";
import { dirname, relative, resolve } from "node:path";
import ts from "typescript";
import {
  analyzeForLoop,
  analyzeWhileLoop,
  collectReassignedParams,
  exprReferencesAny,
  hasLoopBreak,
  stmtsReferenceIdent,
  type BoundCondInfo,
  type CounterFlowOk,
  type LoopDir,
} from "./loops.js";
import { InferError, inferLibraryFunction, type RuntimeTypePredKind, type Term } from "./inferlib.js";
import { collectReferencedIds, desugarClasses } from "./desugar-classes.js";
import {
  buildTypeArgSubst,
  collectModuleTypes,
  CrossFileTypeLoader,
  extractStringKeys,
  isRelativeSpecifier,
  resolveConstDeclCrossFile,
  resolveConstInitCrossFile,
  resolvePackageDtsExport,
  resolveReturnTypeNode,
  resolveTsModuleFile,
  typeNodeRefsAny,
  unwrapSubstTypeNode,
  type ModuleTypeEnv,
  type TypeArgSubst,
  type VirtualFileReader,
} from "./resolve-types.js";
import {
  asyncType,
  charCodeType,
  exceptType,
  flattenProd,
  funType,
  funTypeOfSig,
  isAsyncType,
  isCharCodeType,
  isExceptType,
  isFunType,
  isJsSetType,
  isListType,
  isNeverType,
  isNullishType,
  isOpaqueType,
  isOptionType,
  isOutcomeType,
  isProdType,
  isRecordType,
  isTaggedUnionType,
  isTryExceptType,
  isTypeofUnionType,
  jsSetType,
  leanTypeCode,
  listType,
  neverType,
  nullishType,
  optionType,
  opaqueType,
  outcomeType,
  prodType,
  recordType,
  sameLeanType,
  taggedUnionInj,
  taggedUnionPat,
  taggedUnionType,
  tryExceptType,
  tupleExpr,
  tupleProj,
  tupleType,
  typeKey,
  typeofUnionType,
  type ExceptLeanType,
  type FunLeanType,
  type LeanType,
  type OpaqueLeanType,
  type RecordField,
  type RecordLeanType,
  type TaggedBranch,
  type TaggedUnionLeanType,
  type TypeofBranch,
  type TypeofTag,
  type TypeofUnionLeanType,
} from "./types.js";

export { leanTypeCode, sameLeanType, type LeanType } from "./types.js";

export interface ParamMeta {
  tsName: string;
  leanName: string;
  type: LeanType;
}

export interface FnMeta {
  tsName: string;
  /** Full Lean name, including the old_/new_ prefix. */
  leanName: string;
  /** Universally-quantified abstract helper parameters (e.g. opaque truthiness/cast predicates), in canonical sorted order. */
  abstractParams?: ParamMeta[];
  params: ParamMeta[];
  returnType: LeanType;
}

export interface TranslatedUnit {
  prefix: string;
  /** Functions in dependency (callee-first) emission order. */
  functions: FnMeta[];
  /** Lean names of top-level literal tables (consts), in declaration order. */
  consts: string[];
  entry: FnMeta;
  defsCode: string;
}

export class TranslateError extends Error {}

const LEAN_KEYWORDS = new Set([
  "def", "let", "in", "match", "if", "then", "else", "type", "theorem",
  "example", "lemma", "instance", "class", "structure", "inductive",
  "namespace", "open", "variable", "variables", "axiom", "constant",
  "opaque", "partial", "mutual", "where", "with", "do", "for", "return",
  "try", "catch", "throw", "unfold", "simp", "intro", "exact", "apply",
  "some", "none", "end", "prefix", "infix", "infixl", "infixr", "postfix",
  "syntax", "macro", "notation", "fun", "by", "have", "show", "from",
  "import", "section", "attribute", "deriving",
  // Lean prelude identifiers that would shadow emitted operators, types, or tactics.
  "min", "max", "Int", "Nat", "Bool", "String", "List", "Option", "Except",
  "Unit", "Char", "Prod", "Sum", "Type", "Prop", "true", "false",
  "id", "not", "and", "or", "decide", "abs",
]);

export function leanIdent(tsName: string): string {
  let name = tsName.replace(/[^A-Za-z0-9_']/g, "_");
  if (/^[0-9]/.test(name) || name.startsWith("_")) name = `v_${name}`;
  if (LEAN_KEYWORDS.has(name)) name = `${name}_ts`;
  return name;
}

const OBJECT_PROTO_KEYS = new Set([
  "constructor",
  "__defineGetter__",
  "__defineSetter__",
  "hasOwnProperty",
  "__lookupGetter__",
  "__lookupSetter__",
  "isPrototypeOf",
  "propertyIsEnumerable",
  "toString",
  "valueOf",
  "__proto__",
  "toLocaleString",
]);

interface StaticMapInfo {
  keyType: "Int" | "String";
  /** Deduplicated Lean literal codes (e.g. `"ok"`, `1`) present in the literal. */
  keyCodes: string[];
  /** Raw JS string keys (for exact literal checks and prototype-key analysis). */
  rawKeys: Set<string>;
  /** True when created via `Object.assign(Object.create(null), { ... })` or `Object.create(null)`. */
  nullProto: boolean;
  /** Exact key/value code pairs for sound Option-returning lookups on finite static maps. */
  entries?: { keyCode: string; valCode: string }[];
  /** Value Lean type of map entries (unwrapped from Option). */
  valType?: LeanType;
  /** True when every literal value in the map is a string not in `OBJECT_PROTO_KEYS`. */
  allValuesProtoFree?: boolean;
}

interface StaticRecordInfo {
  /** Exact own keys of a closed object literal (no spread from a non-static record). */
  ownKeys: Set<string>;
  nullProto: boolean;
}

interface StaticRegexInfo {
  pattern: string;
  flags: string;
  key: string;
  hasGlobal: boolean;
  hasSticky: boolean;
  node: ts.RegularExpressionLiteral;
}

interface JsMapInfo {
  keyType: LeanType;
  valType: LeanType;
  valUndefOnly: boolean;
  leanCode: string;
}

interface TypedExpr {
  code: string;
  type: LeanType;
  staticMap?: StaticMapInfo;
  staticRecord?: StaticRecordInfo;
  staticRegex?: StaticRegexInfo;
  /** True when `type` is `Option T` (or `Except TsErr (Option T)`) and `none` is provably `undefined` (never `null`). */
  undefOnly?: boolean;
  /** True when `type` is `Option T` (or `WorldVal (Option T)`) and `none` is provably `null` (never `undefined`). */
  nullOnly?: boolean;
  /** True when the expression comes from an unchecked `as` cast from `unknown`/`any` (blocks constant-folding `Array.isArray`/`typeof`). */
  fromUncheckedCast?: boolean;
}

type EnumInfo =
  | { kind: "string"; members: Map<string, string> }
  | { kind: "int"; members: Map<string, number> };

function evalEnumDecl(decl: ts.EnumDeclaration): EnumInfo | undefined {
  if (decl.members.length === 0) return undefined;
  let kind: "string" | "int" | undefined;
  const strMembers = new Map<string, string>();
  const intMembers = new Map<string, number>();
  let nextInt: number | undefined = 0;

  const evalIntExpr = (e: ts.Expression): number | undefined => {
    let cur = e;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    if (ts.isNumericLiteral(cur)) {
      const n = Number(cur.text);
      return Number.isSafeInteger(n) ? n : undefined;
    }
    if (ts.isIdentifier(cur)) {
      return intMembers.get(cur.text);
    }
    if (ts.isPropertyAccessExpression(cur) && ts.isIdentifier(cur.expression) && cur.expression.text === decl.name.text) {
      return intMembers.get(cur.name.text);
    }
    if (ts.isPrefixUnaryExpression(cur)) {
      const inner = evalIntExpr(cur.operand);
      if (inner === undefined) return undefined;
      if (cur.operator === ts.SyntaxKind.PlusToken) return inner;
      if (cur.operator === ts.SyntaxKind.MinusToken) return Number.isSafeInteger(-inner) ? -inner : undefined;
      if (cur.operator === ts.SyntaxKind.TildeToken) return ~inner;
      return undefined;
    }
    if (ts.isBinaryExpression(cur)) {
      const l = evalIntExpr(cur.left);
      const r = evalIntExpr(cur.right);
      if (l === undefined || r === undefined) return undefined;
      let v: number;
      switch (cur.operatorToken.kind) {
        case ts.SyntaxKind.PlusToken: v = l + r; break;
        case ts.SyntaxKind.MinusToken: v = l - r; break;
        case ts.SyntaxKind.AsteriskToken: v = l * r; break;
        case ts.SyntaxKind.BarToken: v = l | r; break;
        case ts.SyntaxKind.AmpersandToken: v = l & r; break;
        case ts.SyntaxKind.CaretToken: v = l ^ r; break;
        case ts.SyntaxKind.LessThanLessThanToken: v = l << r; break;
        case ts.SyntaxKind.GreaterThanGreaterThanToken: v = l >> r; break;
        case ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken: v = l >>> r; break;
        default: return undefined;
      }
      return Number.isSafeInteger(v) ? v : undefined;
    }
    return undefined;
  };

  for (const m of decl.members) {
    const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
    if (!mName) return undefined;
    if (!m.initializer) {
      if (kind === "string" || nextInt === undefined || !Number.isSafeInteger(nextInt)) return undefined;
      kind = "int";
      intMembers.set(mName, nextInt);
      nextInt = nextInt + 1;
      continue;
    }
    let init = m.initializer;
    while (ts.isParenthesizedExpression(init)) init = init.expression;
    if (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) {
      if (kind === "int") return undefined;
      kind = "string";
      strMembers.set(mName, init.text);
      nextInt = undefined;
      continue;
    }
    const numVal = evalIntExpr(init);
    if (numVal !== undefined) {
      if (kind === "string") return undefined;
      kind = "int";
      intMembers.set(mName, numVal);
      nextInt = numVal + 1;
      continue;
    }
    return undefined;
  }
  if (kind === "string") return { kind: "string", members: strMembers };
  if (kind === "int") return { kind: "int", members: intMembers };
  return undefined;
}

type ExportTarget =
  | { kind: "local"; localName: string }
  | { kind: "reexport"; spec: string; exportedName: string };

interface GlobalDeclInfo {
  name: string;
  localName: string;
  mod: LoadedModule;
  init: ts.Expression;
  typeNode: ts.TypeNode | undefined;
  node: ts.Node;
  isConst: boolean;
  isLet: boolean;
}

interface ErrorSubclassInfo {
  className: string;
  ctorTag: string;
  mod: LoadedModule;
  cls: ts.ClassDeclaration;
  base:
    | { kind: "builtin"; name: string }
    | { kind: "subclass"; info: ErrorSubclassInfo };
  ctor?: ts.ConstructorDeclaration;
  superCall?: ts.CallExpression;
  /** Name override from `this.name = ...` or `name = "..."` field initializer. */
  nameOverride?: { kind: "expr"; expr: ts.Expression } | { kind: "selfClassName" };
  /** Ancestor ctorTags including self (e.g. ["class::SubB", "class::SubA", "Error"]). */
  ancestorTags: string[];
}

interface LoadedModule {
  id: string;
  filePath: string;
  dir: string;
  sf: ts.SourceFile;
  rawSf: ts.SourceFile;
  typeEnv: ModuleTypeEnv;
  fnLikes: Map<string, FnLike>;
  globalDecls: Map<string, GlobalDeclInfo>;
  enums: Map<string, EnumInfo>;
  errorClasses: Map<string, ts.ClassDeclaration>;
  imports: Map<string, { spec: string; exportedName: string }>;
  namespaceImports: Map<string, string>;
  typeImports: Set<string>;
  exports: Map<string, ExportTarget>;
  starReexports: string[];
  skippedDecls: Map<string, string>;
  ignoredTopLevelStmts: ts.Statement[];
  mutatedIds: Set<string>;
  reassignedIds: Set<string>;
  hasEval: boolean;
}

interface FnLike {
  name: string;
  localName: string;
  mod: LoadedModule;
  params: readonly ts.ParameterDeclaration[];
  typeParameters: readonly ts.TypeParameterDeclaration[] | undefined;
  body: ts.Block | ts.Expression;
  returnTypeNode: ts.TypeNode | undefined;
  isAsync: boolean;
  node: ts.Node;
}

interface TryTargetCtx {
  mode: "direct" | "fallOnly" | "outcome";
  stateVars: string[];
  stateType: LeanType;
  retType: LeanType;
}

interface NarrowedUnionInfo {
  unionType: TaggedUnionLeanType;
  branchIdx: number;
  payloadVar: string;
}

interface StmtCtx {
  /** Local `let` variables that may be reassigned via =, +=, ++, etc. */
  mutVars: Set<string>;
  /** Local freshly-allocated arrays that may be mutated via .push(). */
  mutArrays: Set<string>;
  /** Subset of `mutArrays` known to have no aliases or closure captures (safe for in-place `.sort()`). */
  unaliasedArrays?: Set<string>;
  /** Local freshly-allocated maps (`{}` / `Object.create(null)`) that may be mutated via `m[k] = v`. */
  mutMaps?: Set<string>;
  /** Local maps created with `Object.create(null)` (safe against `__proto__` writes). */
  nullProtoMaps?: Set<string>;
  /** Active property narrowings by `"varName.propName"` (e.g. after `if (!isObject(x.prop)) return ...`). */
  narrowedProps?: Map<string, { code: string; type: LeanType }>;
  /** Non-mutable Option identifiers whose `some` values are statically known not to be `Object.prototype` keys. */
  protoFreeOptionVars?: Set<string>;
  /** Parameter names annotated `: never` in an active Error subclass constructor `super(...)` call. */
  errorCtorNeverParams?: ReadonlySet<string>;
  /** Inside an `async` function body (allows `await`, wraps returns in TsAsync). */
  inAsync: boolean;
  /** Inside a `void`-returning function body (threads opaque TsWorld through void calls). */
  inVoidEffect?: boolean;
  /** Non-async, non-except, non-void context where `tsWorld_st : TsOpaque_TsWorld` is in scope
   *  for world-threaded abstractions (imported local helpers and `TsOpaque_any[str]`). */
  canUseWorldState?: boolean;
  /** Inside a function or block that evaluates in `Except TsErr` exception mode. */
  inExcept?: boolean;
  /** Inside a `try { ... }` block; directs `return`, `throw`, and fallthrough lowering. */
  tryTarget?: TryTargetCtx;
  /** Active discriminated-union branch narrowings by variable name. */
  narrowedUnion?: Map<string, NarrowedUnionInfo>;
  /** Allow materializing narrowed discriminated-union bindings to branch records / sub-unions (disabled on external .d.ts calls). */
  allowNarrowedUnionMat?: boolean;
  /** Expected return type of the enclosing function/lambda, if annotated. */
  expectedReturn?: LeanType;
  /** Enclosing function/lambda return type AST node for tag-literal compatibility validation. */
  expectedReturnNode?: { node: ts.TypeNode; env: ModuleTypeEnv };
  /** Sound structural width projection allowed when coercing arguments to a
   *  translated (non-abstracted, non-reflection) helper function. */
  allowWidthProj?: boolean;
  /** When translating a loop body, `xs[i]` replacement: { arrName, idxName, elemVar, elemType }. */
  indexSub?: { arrName: string; idxName: string; elemVar: string; elemType: LeanType };
  /** Inside a loop lowered with early-return support. */
  earlyReturn?: { retVar: string; retType: LeanType; directOption: boolean };
  /** Inside a loop lowered with `break` support. */
  loopBreak?: { brkVar: string };
  /** Inside a `switch` clause with nested `break;` statements; `break;` exits to `rest` under `parentCtx`. */
  switchBreakRest?: { rest: readonly ts.Statement[]; parentCtx: StmtCtx; allowFalloff: boolean; at: ts.Node };
  /** Extra counter update applied on every continuing iteration (fallthrough / `continue`) for prior-init `for (; cond; step)`. */
  loopContinueStep?: { varName: string; delta: 1 | -1 };
  /** Static finite-map metadata for non-mutable local `const` bindings. */
  localStaticMaps?: Map<string, StaticMapInfo>;
  /** Static structural-record metadata for non-mutable local `const` bindings. */
  localStaticRecords?: Map<string, StaticRecordInfo>;
  /** Non-mutable string identifiers whose values are statically known not to be `Object.prototype` keys. */
  protoFreeStrings?: Set<string>;
  /** Non-mutable Option identifiers whose `none` case is strictly `undefined` (never `null`,
   *  e.g. `arr[i]` on a non-nullish array or a `T | undefined` parameter/field). */
  undefOnlyVars?: Set<string>;
  /** Non-mutable Option identifiers whose `none` case is strictly `null` (never `undefined`,
   *  e.g. a `T | null` parameter or `.d.ts` return). */
  nullOnlyVars?: Set<string>;
  /** Non-mutable local `const` RegExp literals for sound stateless `.test()`/`.match()`/`.replace()`. */
  localRegexes?: Map<string, StaticRegexInfo>;
  /** Non-mutable local `const` read-only `new Map(...)` bindings (only `.get()`, `.has()`, `.size` allowed). */
  localJsMaps?: Map<string, JsMapInfo>;
  /** Non-mutable string identifiers whose values belong to a statically known closed string-literal union. */
  closedStringSets?: Map<string, ReadonlySet<string>>;
  /** Identifiers bound from an unchecked `as` cast from `unknown`/`any` (blocks constant-folding `Array.isArray`/`typeof`). */
  uncheckedCastVars?: Set<string>;
  /** True inside a `return` statement of an unannotated function (allows `null`/`undefined` unification). */
  inferringReturn?: boolean;
  /** True when the enclosing function's explicit return annotation allows `undefined` (and not `null`). */
  returnUndefOnly?: boolean;
}

export interface TranslateOptions {
  /** Force exception-monad (`Except TsErr`) modeling for the entry and function parameters,
   *  used when comparing a pair where either `before` or `after` contains `try`/`throw`. */
  enableExceptions?: boolean;
  /** Optional virtual file reader (e.g. git-ref reader in `reproof diff`) used to resolve
   *  relative TypeScript imports and cross-file types without leaking working-tree edits. */
  readFile?: VirtualFileReader;
}

function hasAsyncModifier(node: ts.HasModifiers): boolean {
  return Boolean(ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword));
}

function hasExportModifier(node: ts.HasModifiers): boolean {
  return Boolean(ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword));
}

function hasDefaultModifier(node: ts.HasModifiers): boolean {
  return Boolean(ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword));
}

function nodeContainsTryOrThrow(node: ts.Node): boolean {
  let found = false;
  const walk = (n: ts.Node): void => {
    if (found) return;
    if (ts.isTryStatement(n) || ts.isThrowStatement(n)) {
      found = true;
      return;
    }
    n.forEachChild(walk);
  };
  walk(node);
  return found;
}

/** Fast AST check: does `entryName` (or any transitively reachable declaration
 *  in the root module) contain a `try` or `throw` statement?
 *  Scoped to the root module so imported non-root helpers that fail body
 *  translation (e.g. throwing `UnreachableCaseError` or using recursion) can
 *  still be abstracted via content-hashed `TsWorld` when no translated code
 *  contains `try`/`catch`/`throw`. */
export function sourceHasTryOrThrow(
  sourceText: string,
  fileName: string,
  entryName: string,
  resolveDirs: readonly string[] = [],
  readFile?: VirtualFileReader,
): boolean {
  let effectiveSource = sourceText;
  if (entryName.includes("__")) {
    try {
      effectiveSource = desugarClasses(
        sourceText,
        fileName,
        entryName,
        () => {
          throw new Error("skip");
        },
        { resolveDirs, readFile },
      ).source;
    } catch {
      effectiveSource = sourceText;
    }
  }
  const sf = ts.createSourceFile(fileName, effectiveSource, ts.ScriptTarget.Latest, true);
  const declsByName = new Map<string, ts.Node[]>();
  const addDecl = (name: string, n: ts.Node) => {
    const arr = declsByName.get(name);
    if (arr) arr.push(n);
    else declsByName.set(name, [n]);
  };
  for (const stmt of sf.statements) {
    if (ts.isExportAssignment(stmt) && !stmt.isExportEquals) {
      addDecl("default", stmt.expression);
    } else if (ts.isFunctionDeclaration(stmt) && stmt.body) {
      addDecl(stmt.name?.text ?? "default", stmt);
    } else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name)) addDecl(d.name.text, d);
      }
    }
  }
  const visited = new Set<string>([entryName]);
  const queue: ts.Node[] = [...(declsByName.get(entryName) ?? [])];
  while (queue.length > 0) {
    const node = queue.pop()!;
    if (nodeContainsTryOrThrow(node)) return true;
    for (const ref of collectReferencedIds(node)) {
      if (visited.has(ref) || !declsByName.has(ref)) continue;
      visited.add(ref);
      for (const d of declsByName.get(ref)!) queue.push(d);
    }
  }
  return false;
}

export function translateSource(
  sourceText: string,
  fileName: string,
  prefix: "old_" | "new_",
  entryName: string,
  resolveDirs: readonly string[] = [],
  opts: TranslateOptions = {},
): TranslatedUnit {
  const preSf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const preFail = (node: ts.Node, msg: string): never => {
    const { line, character } = preSf.getLineAndCharacterOfPosition(node.getStart(preSf));
    throw new TranslateError(
      `${fileName}:${line + 1}:${character + 1}: ${msg} [${ts.SyntaxKind[node.kind]}]`,
    );
  };
  const { source: effectiveSource, skippedClasses } = desugarClasses(sourceText, fileName, entryName, preFail, {
    resolveDirs,
    readFile: opts.readFile,
  });
  const sf = ts.createSourceFile(fileName, effectiveSource, ts.ScriptTarget.Latest, true);
  const preTypeEnv = collectModuleTypes(preSf, dirname(resolve(fileName)));
  const rootTypeEnv: ModuleTypeEnv = { ...collectModuleTypes(sf, dirname(resolve(fileName))), classes: preTypeEnv.classes };
  const typeLoader = new CrossFileTypeLoader([rootTypeEnv.dir, ...resolveDirs], opts.readFile);

  let currentMod!: LoadedModule;
  const fail = (node: ts.Node, msg: string): never => {
    const activeSf = currentMod?.sf ?? sf;
    const activeFile = currentMod?.filePath ?? fileName;
    const pos = node.getStart(activeSf);
    const { line, character } = activeSf.getLineAndCharacterOfPosition(pos);
    throw new TranslateError(
      `${activeFile}:${line + 1}:${character + 1}: ${msg} [${ts.SyntaxKind[node.kind]}]`,
    );
  };
  const asIdent = (node: ts.Node, at: ts.Node, msg: string): ts.Identifier => {
    if (!ts.isIdentifier(node)) return fail(at, msg);
    return node;
  };
  const collectBindingNames = (b: ts.BindingName, out: Set<string>): void => {
    if (ts.isIdentifier(b)) out.add(b.text);
    else if (ts.isObjectBindingPattern(b)) {
      for (const el of b.elements) collectBindingNames(el.name, out);
    } else if (ts.isArrayBindingPattern(b)) {
      for (const el of b.elements) if (ts.isBindingElement(el)) collectBindingNames(el.name, out);
    }
  };

  const canonName = (mod: LoadedModule, localName: string): string =>
    mod.id ? `${mod.id}__${localName}` : localName;

  // ---- module parser & relative TS module linker --------------------------
  const fnLikes = new Map<string, FnLike>();
  const globalDeclMap = new Map<string, GlobalDeclInfo>();
  const globalDeclOrder: string[] = [];
  type ConstIntTree = number | ReadonlyMap<string, ConstIntTree>;
  const globals = new Map<
    string,
    {
      type: LeanType;
      staticMap?: StaticMapInfo;
      staticRecord?: StaticRecordInfo;
      abstractParams?: ParamMeta[];
      constIntTree?: ConstIntTree;
    }
  >();
  let inConstTableInit = false;
  const mapOpaqueRegExpToStateless = (t: LeanType): LeanType => {
    if (typeof t === "string") return t;
    switch (t.kind) {
      case "opaque":
        return t.name === "RegExp" ? "TsStatelessRegex" : t;
      case "list":
        return listType(mapOpaqueRegExpToStateless(t.elem));
      case "option":
        return optionType(mapOpaqueRegExpToStateless(t.elem));
      case "nullish":
        return nullishType(mapOpaqueRegExpToStateless(t.elem));
      case "prod":
        return { kind: "prod", fst: mapOpaqueRegExpToStateless(t.fst), snd: mapOpaqueRegExpToStateless(t.snd), ...(t.arity !== undefined ? { arity: t.arity } : {}) };
      case "record":
        return recordType(t.fields.map((f) => ({ ...f, type: mapOpaqueRegExpToStateless(f.type) })));
      case "taggedUnion":
        return taggedUnionType(
          t.tagField,
          t.tagType,
          t.branches.map((b) => ({
            ...b,
            payload: recordType(b.payload.fields.map((f) => ({ ...f, type: mapOpaqueRegExpToStateless(f.type) }))),
          })),
        );
      case "typeofUnion":
        return typeofUnionType(t.branches.map((b) => ({ tag: b.tag, type: mapOpaqueRegExpToStateless(b.type) })));
      case "fun":
        return funType(mapOpaqueRegExpToStateless(t.dom), mapOpaqueRegExpToStateless(t.cod));
      default:
        return t;
    }
  };
  const typeContainsStatelessRegex = (t: LeanType): boolean => {
    if (t === "TsStatelessRegex") return true;
    if (typeof t === "string") return false;
    switch (t.kind) {
      case "list":
      case "jsSet":
      case "option":
      case "nullish":
      case "async":
      case "except":
        return typeContainsStatelessRegex(t.elem);
      case "prod":
        return typeContainsStatelessRegex(t.fst) || typeContainsStatelessRegex(t.snd);
      case "fun":
        return typeContainsStatelessRegex(t.dom) || typeContainsStatelessRegex(t.cod);
      case "record":
        return t.fields.some((f) => typeContainsStatelessRegex(f.type));
      case "taggedUnion":
        return t.branches.some((b) => typeContainsStatelessRegex(b.payload));
      case "typeofUnion":
        return t.branches.some((b) => typeContainsStatelessRegex(b.type));
      case "outcome":
        return typeContainsStatelessRegex(t.state) || typeContainsStatelessRegex(t.ret);
      case "tryExcept":
        return typeContainsStatelessRegex(t.state) || typeContainsStatelessRegex(t.ok);
      default:
        return false;
    }
  };
  const globalJsMaps = new Map<string, JsMapInfo>();
  const protoFreeGlobals = new Set<string>();
  const loadedModules = new Map<string, LoadedModule>();
  let nextModId = 1;

  const ASSIGNMENT_OP_KINDS = new Set<ts.SyntaxKind>([
    ts.SyntaxKind.EqualsToken,
    ts.SyntaxKind.PlusEqualsToken,
    ts.SyntaxKind.MinusEqualsToken,
    ts.SyntaxKind.AsteriskEqualsToken,
    ts.SyntaxKind.AsteriskAsteriskEqualsToken,
    ts.SyntaxKind.SlashEqualsToken,
    ts.SyntaxKind.PercentEqualsToken,
    ts.SyntaxKind.LessThanLessThanEqualsToken,
    ts.SyntaxKind.GreaterThanGreaterThanEqualsToken,
    ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken,
    ts.SyntaxKind.AmpersandEqualsToken,
    ts.SyntaxKind.BarEqualsToken,
    ts.SyntaxKind.CaretEqualsToken,
    ts.SyntaxKind.AmpersandAmpersandEqualsToken,
    ts.SyntaxKind.BarBarEqualsToken,
    ts.SyntaxKind.QuestionQuestionEqualsToken,
  ]);
  const MUTATING_METHOD_NAMES = new Set([
    "push", "pop", "splice", "shift", "unshift", "sort", "reverse", "fill", "copyWithin",
    "set", "add", "delete", "clear",
  ]);
  /** Conservative whole-module AST scan collecting every identifier that is
   *  reassigned, incremented/decremented, destructuring-assigned, mutated via
   *  property/element write or mutating method, or exposed to `eval`. */
  const collectModuleMutationInfo = (
    modSf: ts.SourceFile,
  ): { mutatedIds: Set<string>; reassignedIds: Set<string>; hasEval: boolean } => {
    const mutatedIds = new Set<string>();
    const reassignedIds = new Set<string>();
    let hasEval = false;
    const recordTarget = (node: ts.Node, isDirectBindingWrite = true): void => {
      if (ts.isIdentifier(node)) {
        mutatedIds.add(node.text);
        if (isDirectBindingWrite) reassignedIds.add(node.text);
      } else if (ts.isParenthesizedExpression(node) || ts.isNonNullExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
        recordTarget(node.expression, isDirectBindingWrite);
      } else if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
        recordTarget(node.expression, false);
      } else if (ts.isArrayLiteralExpression(node)) {
        for (const el of node.elements) {
          if (ts.isSpreadElement(el)) recordTarget(el.expression, isDirectBindingWrite);
          else if (ts.isBinaryExpression(el) && el.operatorToken.kind === ts.SyntaxKind.EqualsToken) recordTarget(el.left, isDirectBindingWrite);
          else recordTarget(el, isDirectBindingWrite);
        }
      } else if (ts.isObjectLiteralExpression(node)) {
        for (const p of node.properties) {
          if (ts.isShorthandPropertyAssignment(p)) {
            mutatedIds.add(p.name.text);
            if (isDirectBindingWrite) reassignedIds.add(p.name.text);
          } else if (ts.isPropertyAssignment(p)) {
            if (ts.isBinaryExpression(p.initializer) && p.initializer.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
              recordTarget(p.initializer.left, isDirectBindingWrite);
            } else {
              recordTarget(p.initializer, isDirectBindingWrite);
            }
          } else if (ts.isSpreadAssignment(p)) {
            recordTarget(p.expression, isDirectBindingWrite);
          }
        }
      }
    };
    const recordReceiverTarget = (node: ts.Node): void => {
      if (ts.isIdentifier(node)) {
        mutatedIds.add(node.text);
      } else if (ts.isParenthesizedExpression(node) || ts.isNonNullExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
        recordReceiverTarget(node.expression);
      } else if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
        recordReceiverTarget(node.expression);
      }
    };
    const walk = (n: ts.Node): void => {
      if (ts.isCallExpression(n)) {
        if (ts.isIdentifier(n.expression) && n.expression.text === "eval") {
          hasEval = true;
        } else if (ts.isPropertyAccessExpression(n.expression)) {
          const prop = n.expression.name.text;
          if (MUTATING_METHOD_NAMES.has(prop)) {
            recordReceiverTarget(n.expression.expression);
          } else if (
            ts.isIdentifier(n.expression.expression) &&
            ((n.expression.expression.text === "Object" &&
              (prop === "assign" || prop === "defineProperty" || prop === "defineProperties" || prop === "setPrototypeOf")) ||
              (n.expression.expression.text === "Reflect" &&
                (prop === "set" || prop === "deleteProperty" || prop === "defineProperty" || prop === "setPrototypeOf"))) &&
            n.arguments.length >= 1
          ) {
            recordTarget(n.arguments[0]!, false);
          }
        }
      } else if (ts.isBinaryExpression(n) && ASSIGNMENT_OP_KINDS.has(n.operatorToken.kind)) {
        recordTarget(n.left, true);
      } else if (
        (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) &&
        (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
      ) {
        recordTarget(n.operand, true);
      } else if (ts.isDeleteExpression(n)) {
        recordTarget(n.expression, false);
      } else if ((ts.isForInStatement(n) || ts.isForOfStatement(n)) && !ts.isVariableDeclarationList(n.initializer)) {
        recordTarget(n.initializer, true);
      }
      ts.forEachChild(n, walk);
    };
    walk(modSf);
    return { mutatedIds, reassignedIds, hasEval };
  };
  const isGlobalCollectionReadOnly = (
    mod: LoadedModule,
    localName: string,
    allowedCallProps: ReadonlySet<string>,
    allowedReadProps: ReadonlySet<string>,
  ): boolean => {
    if (mod.hasEval || mod.mutatedIds.has(localName)) return false;
    for (const target of mod.exports.values()) {
      if (target.kind === "local" && target.localName === localName) return false;
    }
    let ok = true;
    const isTopLevelDeclName = (id: ts.Identifier): boolean => {
      const p = id.parent;
      if (!p || !ts.isVariableDeclaration(p) || p.name !== id) return false;
      const list = p.parent;
      const stmt = list?.parent;
      return Boolean(stmt && ts.isVariableStatement(stmt) && stmt.parent === mod.rawSf);
    };
    const walkBindingExprs = (name: ts.BindingName, shadowed: ReadonlySet<string>): void => {
      if (!ok || ts.isIdentifier(name)) return;
      for (const el of name.elements) {
        if (ts.isOmittedExpression(el)) continue;
        if (el.propertyName && ts.isComputedPropertyName(el.propertyName)) {
          walk(el.propertyName.expression, shadowed);
        }
        if (el.initializer) walk(el.initializer, shadowed);
        walkBindingExprs(el.name, shadowed);
      }
    };
    const walk = (n: ts.Node, shadowed: ReadonlySet<string>): void => {
      if (!ok) return;
      if (ts.isTypeNode(n)) return;
      if (ts.isWithStatement(n)) {
        ok = false;
        return;
      }
      if (ts.isFunctionLike(n)) {
        const inner = new Set(shadowed);
        if ((ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n)) && n.name) inner.add(n.name.text);
        for (const p of n.parameters) {
          if (p.initializer) walk(p.initializer, inner);
          walkBindingExprs(p.name, inner);
          collectBindingNames(p.name, inner);
        }
        const fnBody = (n as ts.FunctionLikeDeclarationBase).body;
        if (fnBody) walk(fnBody, inner);
        return;
      }
      if (ts.isBlock(n)) {
        const inner = new Set(shadowed);
        for (const st of n.statements) {
          if (ts.isVariableStatement(st) && (st.declarationList.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)) !== 0) {
            for (const d of st.declarationList.declarations) {
              if (d.initializer) walk(d.initializer, inner);
              walkBindingExprs(d.name, inner);
              collectBindingNames(d.name, inner);
            }
          } else {
            walk(st, inner);
          }
        }
        return;
      }
      if (ts.isCatchClause(n)) {
        const inner = new Set(shadowed);
        if (n.variableDeclaration) {
          walkBindingExprs(n.variableDeclaration.name, inner);
          collectBindingNames(n.variableDeclaration.name, inner);
        }
        walk(n.block, inner);
        return;
      }
      if (ts.isForStatement(n) || ts.isForOfStatement(n) || ts.isForInStatement(n)) {
        const inner = new Set(shadowed);
        if (n.initializer && ts.isVariableDeclarationList(n.initializer)) {
          const isLex = (n.initializer.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)) !== 0;
          for (const d of n.initializer.declarations) {
            if (d.initializer) walk(d.initializer, inner);
            walkBindingExprs(d.name, inner);
            if (isLex) collectBindingNames(d.name, inner);
          }
        } else if (n.initializer) {
          walk(n.initializer, inner);
        }
        if (ts.isForStatement(n)) {
          if (n.condition) walk(n.condition, inner);
          if (n.incrementor) walk(n.incrementor, inner);
        } else {
          walk(n.expression, inner);
        }
        walk(n.statement, inner);
        return;
      }
      if (ts.isIdentifier(n) && n.text === localName && !shadowed.has(localName)) {
        const p = n.parent;
        if (!p) return;
        if (isTopLevelDeclName(n)) return;
        if (ts.isPropertyAccessExpression(p) && p.name === n) return;
        if (ts.isPropertyAssignment(p) && p.name === n) return;
        if (ts.isMethodDeclaration(p) && p.name === n) return;
        if (ts.isPropertyDeclaration(p) && p.name === n) return;
        if (ts.isGetAccessorDeclaration(p) && p.name === n) return;
        if (ts.isSetAccessorDeclaration(p) && p.name === n) return;
        if (ts.isBindingElement(p) && p.propertyName === n) return;
        if (ts.isImportSpecifier(p)) return;
        if (ts.isPropertyAccessExpression(p) && p.expression === n && !p.questionDotToken) {
          const prop = p.name.text;
          const gp = p.parent;
          if (allowedCallProps.has(prop)) {
            if (gp && ts.isCallExpression(gp) && gp.expression === p && !gp.questionDotToken) {
              return;
            }
            ok = false;
            return;
          }
          if (allowedReadProps.has(prop)) {
            if (
              gp &&
              ((ts.isBinaryExpression(gp) && ASSIGNMENT_OP_KINDS.has(gp.operatorToken.kind) && gp.left === p) ||
                ts.isDeleteExpression(gp) ||
                ((ts.isPrefixUnaryExpression(gp) || ts.isPostfixUnaryExpression(gp)) &&
                  (gp.operator === ts.SyntaxKind.PlusPlusToken || gp.operator === ts.SyntaxKind.MinusMinusToken)))
            ) {
              ok = false;
              return;
            }
            return;
          }
        }
        ok = false;
        return;
      }
      ts.forEachChild(n, (child) => walk(child, shadowed));
    };
    walk(mod.rawSf, new Set());
    return ok;
  };
  const isStaticFiniteIntExpr = (e: ts.Expression, mod: LoadedModule, seen: Set<string> = new Set()): boolean => {
    let cur = e;
    while (
      ts.isParenthesizedExpression(cur) ||
      ts.isAsExpression(cur) ||
      ts.isTypeAssertionExpression(cur) ||
      ts.isNonNullExpression(cur) ||
      ts.isSatisfiesExpression(cur)
    ) {
      cur = cur.expression;
    }
    if (ts.isNumericLiteral(cur)) {
      const v = Number(cur.text);
      return Number.isInteger(v) && Number.isSafeInteger(v);
    }
    if (ts.isBigIntLiteral(cur)) return true;
    if (
      ts.isPrefixUnaryExpression(cur) &&
      (cur.operator === ts.SyntaxKind.MinusToken ||
        cur.operator === ts.SyntaxKind.PlusToken ||
        cur.operator === ts.SyntaxKind.TildeToken)
    ) {
      return isStaticFiniteIntExpr(cur.operand, mod, seen);
    }
    if (ts.isBinaryExpression(cur)) {
      const op = cur.operatorToken.kind;
      if (
        op === ts.SyntaxKind.PlusToken ||
        op === ts.SyntaxKind.MinusToken ||
        op === ts.SyntaxKind.AsteriskToken ||
        op === ts.SyntaxKind.AmpersandToken ||
        op === ts.SyntaxKind.BarToken ||
        op === ts.SyntaxKind.CaretToken ||
        op === ts.SyntaxKind.LessThanLessThanToken ||
        op === ts.SyntaxKind.GreaterThanGreaterThanToken ||
        op === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken
      ) {
        return isStaticFiniteIntExpr(cur.left, mod, seen) && isStaticFiniteIntExpr(cur.right, mod, seen);
      }
      return false;
    }
    if (ts.isPropertyAccessExpression(cur) && !cur.questionDotToken) {
      if (ts.isIdentifier(cur.expression)) {
        const eInfo = mod.enums.get(cur.expression.text);
        if (eInfo?.kind === "int" && eInfo.members.has(cur.name.text)) return true;
        const res = resolveIdentInMod(mod, cur.expression.text, cur.expression);
        if (res?.kind === "enum" && res.info.kind === "int" && res.info.members.has(cur.name.text)) return true;
      }
      const tree = evalConstIntTree(cur, mod);
      if (typeof tree === "number") return true;
    }
    if (ts.isIdentifier(cur)) {
      const key = `${mod.filePath}:${cur.text}`;
      if (seen.has(key)) return false;
      const res = resolveIdentInMod(mod, cur.text, cur);
      if (res?.kind === "global") {
        const gd = globalDeclMap.get(res.canon);
        if (gd && isImmutableGlobal(gd)) {
          const nextSeen = new Set(seen);
          nextSeen.add(key);
          return isStaticFiniteIntExpr(gd.init, gd.mod, nextSeen);
        }
      }
    }
    return false;
  };
  const unwrapNewCtorExpr = (e: ts.Expression, ctorName: string): ts.NewExpression | undefined => {
    let cur = e;
    while (
      ts.isParenthesizedExpression(cur) ||
      ts.isSatisfiesExpression(cur) ||
      (ts.isAsExpression(cur) && ts.isTypeReferenceNode(cur.type) && ts.isIdentifier(cur.type.typeName) && cur.type.typeName.text === "const")
    ) {
      cur = cur.expression;
    }
    if (ts.isNewExpression(cur) && ts.isIdentifier(cur.expression) && cur.expression.text === ctorName) {
      return cur;
    }
    return undefined;
  };
  const isImmutableGlobal = (gd: GlobalDeclInfo): boolean => {
    if (gd.isConst) return true;
    if (!gd.isLet) return false;
    return !gd.mod.hasEval && !gd.mod.mutatedIds.has(gd.localName);
  };
  const unwrapPureAliasIdent = (expr: ts.Expression): string | undefined => {
    let cur = expr;
    while (ts.isParenthesizedExpression(cur) || ts.isSatisfiesExpression(cur)) {
      cur = cur.expression;
    }
    return ts.isIdentifier(cur) ? cur.text : undefined;
  };

  const parseModuleUnit = (
    modId: string,
    modFilePath: string,
    modSf: ts.SourceFile,
    modTypeEnv: ModuleTypeEnv,
    initialSkipped: ReadonlyMap<string, string> = new Map(),
    rawSf: ts.SourceFile = modSf,
  ): LoadedModule => {
    const { mutatedIds, reassignedIds, hasEval } = collectModuleMutationInfo(rawSf);
    const mod: LoadedModule = {
      id: modId,
      filePath: modFilePath,
      dir: dirname(resolve(modFilePath)),
      sf: modSf,
      rawSf,
      typeEnv: modTypeEnv,
      fnLikes: new Map(),
      globalDecls: new Map(),
      enums: new Map(),
      errorClasses: new Map(),
      imports: new Map(),
      namespaceImports: new Map(),
      typeImports: new Set(),
      exports: new Map(),
      starReexports: [],
      skippedDecls: new Map(initialSkipped),
      ignoredTopLevelStmts: [],
      mutatedIds,
      reassignedIds,
      hasEval,
    };
    const modFail = (node: ts.Node, msg: string): never => {
      const { line, character } = modSf.getLineAndCharacterOfPosition(node.getStart(modSf));
      throw new TranslateError(`${modFilePath}:${line + 1}:${character + 1}: ${msg} [${ts.SyntaxKind[node.kind]}]`);
    };
    const bodylessFns = new Map<string, string>();
    const recordPatternSkips = (b: ts.BindingName, reason: string): void => {
      const names = new Set<string>();
      collectBindingNames(b, names);
      for (const n of names) mod.skippedDecls.set(n, reason);
    };

    for (const stmt of modSf.statements) {
      if (ts.canHaveModifiers(stmt) && ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)) {
        continue;
      }
      if (ts.isImportDeclaration(stmt)) {
        const spec = ts.isStringLiteral(stmt.moduleSpecifier) ? stmt.moduleSpecifier.text : "";
        if (!spec) modFail(stmt, "import specifier must be a string literal");
        const clause = stmt.importClause;
        if (!clause) continue;
        if (clause.isTypeOnly) {
          if (clause.name) mod.typeImports.add(clause.name.text);
          if (clause.namedBindings && ts.isNamedImports(clause.namedBindings)) {
            for (const el of clause.namedBindings.elements) mod.typeImports.add(el.name.text);
          }
          continue;
        }
        if (clause.name) {
          const defLocal = clause.name.text;
          mod.typeImports.add(defLocal);
          mod.imports.set(defLocal, { spec, exportedName: "default" });
        }
        const bindings = clause.namedBindings;
        if (!bindings) continue;
        if (ts.isNamespaceImport(bindings)) {
          mod.namespaceImports.set(bindings.name.text, spec);
          continue;
        }
        if (!ts.isNamedImports(bindings)) continue;
        for (const el of bindings.elements) {
          if (el.isTypeOnly) {
            mod.typeImports.add(el.name.text);
            continue;
          }
          const localName = el.name.text;
          const exportedName = el.propertyName ? el.propertyName.text : localName;
          const prev = mod.imports.get(localName);
          if (prev !== undefined && (prev.spec !== spec || prev.exportedName !== exportedName)) {
            modFail(el, `'${localName}' is imported from both '${prev.spec}' and '${spec}'`);
          }
          mod.imports.set(localName, { spec, exportedName });
        }
      } else if (ts.isExportDeclaration(stmt)) {
        if (stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
          const spec = stmt.moduleSpecifier.text;
          if (!stmt.exportClause) {
            mod.starReexports.push(spec);
          } else if (ts.isNamedExports(stmt.exportClause)) {
            for (const el of stmt.exportClause.elements) {
              const expName = el.name.text;
              const srcName = el.propertyName ? el.propertyName.text : expName;
              mod.exports.set(expName, { kind: "reexport", spec, exportedName: srcName });
            }
          }
        } else if (stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
          for (const el of stmt.exportClause.elements) {
            const expName = el.name.text;
            const localName = el.propertyName ? el.propertyName.text : expName;
            mod.exports.set(expName, { kind: "local", localName });
          }
        }
      } else if (ts.isExportAssignment(stmt) && !stmt.isExportEquals) {
        const expr = stmt.expression;
        if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) {
          register(
            mod.fnLikes,
            "default",
            canonName(mod, "default"),
            mod,
            expr.parameters,
            expr.typeParameters,
            expr.body,
            expr.type,
            hasAsyncModifier(expr),
            stmt,
            modFail,
          );
          mod.exports.set("default", { kind: "local", localName: "default" });
        } else if (ts.isIdentifier(expr)) {
          mod.exports.set("default", { kind: "local", localName: expr.text });
        } else {
          mod.globalDecls.set("default", {
            name: canonName(mod, "default"),
            localName: "default",
            mod,
            init: expr,
            typeNode: undefined,
            node: stmt,
            isConst: true,
            isLet: false,
          });
          mod.exports.set("default", { kind: "local", localName: "default" });
        }
      } else if (ts.isTypeAliasDeclaration(stmt)) {
        if (stmt.typeParameters?.length) {
          mod.skippedDecls.set(stmt.name.text, "generic type aliases are not supported");
        }
      } else if (ts.isInterfaceDeclaration(stmt)) {
        if (stmt.typeParameters?.length) {
          mod.skippedDecls.set(stmt.name.text, "generic interfaces are not supported");
        }
      } else if (ts.isFunctionDeclaration(stmt)) {
        const isDef = hasDefaultModifier(stmt);
        const fname = stmt.name;
        if (!fname && !isDef) {
          mod.ignoredTopLevelStmts.push(stmt);
          continue;
        }
        const localName = fname ? fname.text : "default";
        const fbody = stmt.body;
        if (!fbody) {
          bodylessFns.set(localName, "function without a body");
          continue;
        }
        register(
          mod.fnLikes,
          localName,
          canonName(mod, localName),
          mod,
          stmt.parameters,
          stmt.typeParameters,
          fbody,
          stmt.type,
          hasAsyncModifier(stmt),
          stmt,
          modFail,
        );
        if (hasExportModifier(stmt)) {
          if (isDef) mod.exports.set("default", { kind: "local", localName });
          else mod.exports.set(localName, { kind: "local", localName });
        }
      } else if (ts.isVariableStatement(stmt)) {
        const isExp = hasExportModifier(stmt);
        const isConst = (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0;
        const isLet = (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0;
        for (const decl of stmt.declarationList.declarations) {
          if (!ts.isIdentifier(decl.name)) {
            recordPatternSkips(decl.name, "destructuring declarations are not supported at top level");
            mod.ignoredTopLevelStmts.push(stmt);
            continue;
          }
          const dname = decl.name.text;
          const init = decl.initializer;
          if (!init) {
            mod.skippedDecls.set(dname, "top-level variables need an initializer (a function or a literal table)");
            if (isExp) mod.exports.set(dname, { kind: "local", localName: dname });
            continue;
          }
          if (!ts.isArrowFunction(init) && !ts.isFunctionExpression(init)) {
            if (mod.globalDecls.has(dname)) {
              mod.mutatedIds.add(dname);
            }
            mod.globalDecls.set(dname, {
              name: canonName(mod, dname),
              localName: dname,
              mod,
              init,
              typeNode: decl.type,
              node: decl,
              isConst,
              isLet,
            });
            if (isExp) mod.exports.set(dname, { kind: "local", localName: dname });
            continue;
          }
          if (!isConst && (!isLet || mod.hasEval || mod.mutatedIds.has(dname))) {
            mod.skippedDecls.set(
              dname,
              `top-level function binding '${dname}' is mutable ('let'/'var'); only 'const' or unmodified 'let' bindings are supported`,
            );
            if (isExp) mod.exports.set(dname, { kind: "local", localName: dname });
            continue;
          }
          register(
            mod.fnLikes,
            dname,
            canonName(mod, dname),
            mod,
            init.parameters,
            init.typeParameters,
            init.body,
            init.type,
            hasAsyncModifier(init),
            decl,
            modFail,
          );
          if (isExp) mod.exports.set(dname, { kind: "local", localName: dname });
        }
      } else if (stmt.kind !== ts.SyntaxKind.EmptyStatement) {
        if (ts.isClassDeclaration(stmt) && stmt.name) {
          const cName = stmt.name.text;
          const hasExtends = Boolean(stmt.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword));
          if (hasExtends) {
            mod.errorClasses.set(cName, stmt);
          } else if (!mod.skippedDecls.has(cName)) {
            mod.skippedDecls.set(cName, `class '${cName}' is not supported in the reproof subset`);
          }
          if (hasExportModifier(stmt)) {
            if (hasDefaultModifier(stmt)) mod.exports.set("default", { kind: "local", localName: cName });
            else mod.exports.set(cName, { kind: "local", localName: cName });
          }
        } else if (ts.isEnumDeclaration(stmt)) {
          const evaluated = evalEnumDecl(stmt);
          if (evaluated) {
            mod.enums.set(stmt.name.text, evaluated);
          } else {
            mod.skippedDecls.set(stmt.name.text, `enum '${stmt.name.text}' has unsupported or mixed member initializers`);
          }
          if (hasExportModifier(stmt)) mod.exports.set(stmt.name.text, { kind: "local", localName: stmt.name.text });
        } else if (ts.isModuleDeclaration(stmt) && ts.isIdentifier(stmt.name)) {
          mod.skippedDecls.set(stmt.name.text, "namespaces are not supported in the reproof subset");
          if (hasExportModifier(stmt)) mod.exports.set(stmt.name.text, { kind: "local", localName: stmt.name.text });
        }
        mod.ignoredTopLevelStmts.push(stmt);
      }
    }
    for (const [name, reason] of bodylessFns) {
      if (!mod.fnLikes.has(name)) mod.skippedDecls.set(name, reason);
    }
    for (const b of mod.imports.keys()) {
      if (mod.fnLikes.has(b)) {
        modFail(mod.fnLikes.get(b)!.node, `'${b}' is both an imported library function and a locally defined function`);
      }
    }
    return mod;
  };

  const rootMod = parseModuleUnit("", resolve(fileName), sf, rootTypeEnv, skippedClasses, preSf);
  currentMod = rootMod;
  loadedModules.set(rootMod.filePath, rootMod);
  for (const fn of rootMod.fnLikes.values()) fnLikes.set(fn.name, fn);
  for (const gd of rootMod.globalDecls.values()) {
    globalDeclMap.set(gd.name, gd);
    globalDeclOrder.push(gd.name);
  }
  const typeAliases = rootTypeEnv.typeAliases;
  const interfaces = rootTypeEnv.interfaces;
  const typeImports = rootMod.typeImports;
  const skippedDecls = rootMod.skippedDecls;

  const loadLinkedModule = (fromMod: LoadedModule, spec: string): LoadedModule | undefined => {
    const dirs = fromMod.dir ? [fromMod.dir, ...resolveDirs] : resolveDirs;
    const hit = resolveTsModuleFile(dirs, spec, opts.readFile);
    if (!hit) return undefined;
    const existing = loadedModules.get(hit.filePath);
    if (existing) return existing;
    const modSf = ts.createSourceFile(hit.filePath, hit.text, ts.ScriptTarget.Latest, true);
    const modTypeEnv = collectModuleTypes(modSf, dirname(hit.filePath));
    let modId = `__reproof_mod${nextModId++}`;
    while (
      [...rootMod.fnLikes.keys(), ...rootMod.globalDecls.keys()].some((k) => k.startsWith(`${modId}__`))
    ) {
      modId = `__reproof_mod${nextModId++}`;
    }
    const mod = parseModuleUnit(modId, hit.filePath, modSf, modTypeEnv);
    loadedModules.set(hit.filePath, mod);
    return mod;
  };

  const resolveModuleExport = (
    mod: LoadedModule,
    exportedName: string,
    at: ts.Node,
    seen: Set<string>,
  ): { mod: LoadedModule; localName: string } | undefined => {
    const key = `${mod.filePath}#${exportedName}`;
    if (seen.has(key)) {
      return fail(at, `cyclic re-export involving '${exportedName}' in '${mod.filePath}'`);
    }
    seen.add(key);
    const hit = mod.exports.get(exportedName);
    if (hit) {
      if (hit.kind === "local") {
        // An `export { x }` may re-export a symbol imported into `mod`.
        if (!mod.fnLikes.has(hit.localName) && !mod.globalDecls.has(hit.localName) && !mod.skippedDecls.has(hit.localName)) {
          const imp = mod.imports.get(hit.localName);
          if (imp) {
            const next = loadLinkedModule(mod, imp.spec);
            if (next) return resolveModuleExport(next, imp.exportedName, at, seen);
          }
        }
        return { mod, localName: hit.localName };
      }
      const next = loadLinkedModule(mod, hit.spec);
      if (!next) return undefined;
      return resolveModuleExport(next, hit.exportedName, at, seen);
    }
    for (const starSpec of mod.starReexports) {
      const next = loadLinkedModule(mod, starSpec);
      if (!next) continue;
      const found = resolveModuleExport(next, exportedName, at, seen);
      if (found) return found;
    }
    return undefined;
  };

  const BUILTIN_ERROR_CTORS = new Set(["Error", "TypeError", "RangeError", "SyntaxError"]);
  const validatedErrorClasses = new Map<string, ErrorSubclassInfo>();
  const errorClassValidationCache = new Map<string, { ok: true; info: ErrorSubclassInfo } | { ok: false; reason: string }>();

  const isPureErrorCtorParamModifier = (p: ts.ParameterDeclaration): boolean => {
    const mods = ts.canHaveModifiers(p) ? ts.getModifiers(p) : undefined;
    if (!mods) return false;
    return mods.some(
      (m) =>
        m.kind === ts.SyntaxKind.PublicKeyword ||
        m.kind === ts.SyntaxKind.PrivateKeyword ||
        m.kind === ts.SyntaxKind.ProtectedKeyword ||
        m.kind === ts.SyntaxKind.ReadonlyKeyword ||
        ts.isDecorator(m),
    );
  };

  const validateErrorSubclass = (
    mod: LoadedModule,
    localName: string,
    at: ts.Node,
    seen: Set<string> = new Set(),
  ): { ok: true; info: ErrorSubclassInfo } | { ok: false; reason: string } => {
    const cacheKey = `${mod.filePath}:${localName}`;
    const cached = errorClassValidationCache.get(cacheKey);
    if (cached) return cached;
    const reject = (reason: string): { ok: false; reason: string } => {
      const r = { ok: false as const, reason };
      errorClassValidationCache.set(cacheKey, r);
      return r;
    };
    const cls = mod.errorClasses.get(localName);
    if (!cls) return reject(`class '${localName}' is not supported in the reproof subset`);
    if (seen.has(cacheKey)) return reject(`Error subclass '${localName}' has a cyclic extends chain`);
    const nextSeen = new Set(seen);
    nextSeen.add(cacheKey);

    const clsMods = ts.canHaveModifiers(cls) ? ts.getModifiers(cls) : undefined;
    if (clsMods?.some((m) => ts.isDecorator(m))) {
      return reject(`Error subclass '${localName}' with decorators is not supported`);
    }
    if (clsMods?.some((m) => m.kind === ts.SyntaxKind.AbstractKeyword)) {
      return reject(`abstract Error subclass '${localName}' is not supported`);
    }
    if (cls.typeParameters?.length) {
      return reject(`generic Error subclass '${localName}' is not supported`);
    }
    const extClause = cls.heritageClauses?.find((h) => h.token === ts.SyntaxKind.ExtendsKeyword);
    if (!extClause || extClause.types.length !== 1) {
      return reject(`class '${localName}' is not supported in the reproof subset`);
    }
    const baseExpr = extClause.types[0]!.expression;
    if (!ts.isIdentifier(baseExpr)) {
      return reject(`class '${localName}' extends a non-identifier base expression, which is not supported`);
    }
    const baseName = baseExpr.text;
    let base: ErrorSubclassInfo["base"];
    const baseShadowedLocally =
      mod.fnLikes.has(baseName) ||
      mod.globalDecls.has(baseName) ||
      mod.enums.has(baseName) ||
      mod.errorClasses.has(baseName) ||
      mod.imports.has(baseName) ||
      mod.skippedDecls.has(baseName);
    if (!baseShadowedLocally && BUILTIN_ERROR_CTORS.has(baseName)) {
      base = { kind: "builtin", name: baseName };
    } else {
      let baseMod = mod;
      let baseLocal = baseName;
      if (!mod.errorClasses.has(baseName) && mod.imports.has(baseName)) {
        const imp = mod.imports.get(baseName)!;
        const tMod = loadLinkedModule(mod, imp.spec);
        if (!tMod) return reject(`class '${localName}' extends unsupported base '${baseName}'`);
        const exp = resolveModuleExport(tMod, imp.exportedName, at, new Set());
        if (!exp) return reject(`class '${localName}' extends unresolved base '${baseName}'`);
        baseMod = exp.mod;
        baseLocal = exp.localName;
      }
      if (!baseMod.errorClasses.has(baseLocal)) {
        return reject(`class '${localName}' extends '${baseName}', which is not Error or a supported Error subclass`);
      }
      const baseRes = validateErrorSubclass(baseMod, baseLocal, at, nextSeen);
      if (!baseRes.ok) return reject(baseRes.reason);
      base = { kind: "subclass", info: baseRes.info };
    }

    let ctor: ts.ConstructorDeclaration | undefined;
    let superCall: ts.CallExpression | undefined;
    let nameOverride: ErrorSubclassInfo["nameOverride"] | undefined;
    let fieldNameOverride: ErrorSubclassInfo["nameOverride"] | undefined;

    for (const member of cls.members) {
      if (ts.isSemicolonClassElement(member)) continue;
      const mMods = ts.canHaveModifiers(member) ? ts.getModifiers(member) : undefined;
      if (mMods?.some((m) => ts.isDecorator(m))) {
        return reject(`Error subclass '${localName}' with member decorators is not supported`);
      }
      if (mMods?.some((m) => m.kind === ts.SyntaxKind.StaticKeyword)) {
        return reject(`Error subclass '${localName}' with static fields/methods is not supported`);
      }
      if (ts.isPropertyDeclaration(member)) {
        if (mMods?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword || m.kind === ts.SyntaxKind.AccessorKeyword)) {
          return reject(`Error subclass '${localName}' has unsupported property modifier`);
        }
        const propName =
          ts.isIdentifier(member.name) || ts.isStringLiteral(member.name) || ts.isNoSubstitutionTemplateLiteral(member.name)
            ? member.name.text
            : undefined;
        if (propName !== "name") {
          return reject(`Error subclass '${localName}' with custom field '${propName ?? "<computed>"}' is not supported (only Error .name and .message are modelled)`);
        }
        if (!member.initializer) {
          return reject(`Error subclass '${localName}' field 'name' must have a static string literal initializer`);
        }
        let initCur = member.initializer;
        while (ts.isParenthesizedExpression(initCur) || ts.isAsExpression(initCur)) initCur = initCur.expression;
        if (!ts.isStringLiteral(initCur) && !ts.isNoSubstitutionTemplateLiteral(initCur)) {
          return reject(`Error subclass '${localName}' field 'name' initializer must be a string literal`);
        }
        fieldNameOverride = { kind: "expr", expr: initCur };
        continue;
      }
      if (ts.isConstructorDeclaration(member)) {
        if (!member.body) {
          return reject(`Error subclass '${localName}' constructor overloads are not supported`);
        }
        if (ctor) {
          return reject(`Error subclass '${localName}' cannot declare multiple constructors`);
        }
        ctor = member;
        for (const p of member.parameters) {
          if (p.dotDotDotToken) {
            return reject(`Error subclass '${localName}' rest constructor parameters are not supported`);
          }
          if (!ts.isIdentifier(p.name)) {
            return reject(`Error subclass '${localName}' destructured constructor parameters are not supported`);
          }
          if (isPureErrorCtorParamModifier(p)) {
            return reject(`Error subclass '${localName}' constructor parameter properties (e.g. 'public'/'readonly') attach extra fields and are not supported`);
          }
        }
        const stmts = member.body.statements;
        if (stmts.length === 0) {
          return reject(`Error subclass '${localName}' constructor must call super(...)`);
        }
        const s0 = stmts[0]!;
        if (
          !ts.isExpressionStatement(s0) ||
          !ts.isCallExpression(s0.expression) ||
          s0.expression.expression.kind !== ts.SyntaxKind.SuperKeyword
        ) {
          return reject(`Error subclass '${localName}' constructor must start directly with super(...)`);
        }
        superCall = s0.expression;
        const containsThisOrSuper = (n: ts.Node): boolean => {
          let found = false;
          const scan = (x: ts.Node): void => {
            if (found) return;
            if (x.kind === ts.SyntaxKind.ThisKeyword || x.kind === ts.SyntaxKind.SuperKeyword) {
              found = true;
              return;
            }
            ts.forEachChild(x, scan);
          };
          scan(n);
          return found;
        };
        for (const sa of superCall.arguments) {
          if (containsThisOrSuper(sa)) {
            return reject(`Error subclass '${localName}' super(...) argument cannot reference 'this' or 'super'`);
          }
        }
        let sawNameAssign = false;
        for (let si = 1; si < stmts.length; si++) {
          const st = stmts[si]!;
          if (ts.isEmptyStatement(st)) continue;
          if (!ts.isExpressionStatement(st)) {
            return reject(`Error subclass '${localName}' constructor contains unsupported control flow or side effects`);
          }
          const e = st.expression;
          // Allow `this.name = ...` (at most once)
          if (
            ts.isBinaryExpression(e) &&
            e.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
            ts.isPropertyAccessExpression(e.left) &&
            e.left.expression.kind === ts.SyntaxKind.ThisKeyword &&
            e.left.name.text === "name"
          ) {
            if (sawNameAssign) {
              return reject(`Error subclass '${localName}' constructor assigns this.name multiple times`);
            }
            sawNameAssign = true;
            let rhs = e.right;
            while (ts.isParenthesizedExpression(rhs)) rhs = rhs.expression;
            if (
              ts.isPropertyAccessExpression(rhs) &&
              rhs.name.text === "name" &&
              ((ts.isMetaProperty(rhs.expression) && rhs.expression.keywordToken === ts.SyntaxKind.NewKeyword && rhs.expression.name.text === "target") ||
                (ts.isPropertyAccessExpression(rhs.expression) &&
                  rhs.expression.expression.kind === ts.SyntaxKind.ThisKeyword &&
                  rhs.expression.name.text === "constructor"))
            ) {
              nameOverride = { kind: "selfClassName" };
              continue;
            }
            if (containsThisOrSuper(rhs)) {
              return reject(`Error subclass '${localName}' this.name assignment cannot reference 'this' or 'super'`);
            }
            nameOverride = { kind: "expr", expr: rhs };
            continue;
          }
          // Allow `Object.setPrototypeOf(this, new.target.prototype)` or `Object.setPrototypeOf(this, ClassName.prototype)`
          if (
            ts.isCallExpression(e) &&
            ts.isPropertyAccessExpression(e.expression) &&
            ts.isIdentifier(e.expression.expression) &&
            e.expression.expression.text === "Object" &&
            isUnshadowedBuiltinInMod(mod, "Object") &&
            e.expression.name.text === "setPrototypeOf" &&
            e.arguments.length === 2 &&
            e.arguments[0]!.kind === ts.SyntaxKind.ThisKeyword &&
            ts.isPropertyAccessExpression(e.arguments[1]!) &&
            e.arguments[1]!.name.text === "prototype" &&
            ((ts.isMetaProperty(e.arguments[1]!.expression) &&
              e.arguments[1]!.expression.keywordToken === ts.SyntaxKind.NewKeyword &&
              e.arguments[1]!.expression.name.text === "target") ||
              (ts.isIdentifier(e.arguments[1]!.expression) && e.arguments[1]!.expression.text === localName))
          ) {
            continue;
          }
          return reject(`Error subclass '${localName}' constructor contains unsupported statement (only super(...), this.name = ..., and Object.setPrototypeOf(this, ...) are supported)`);
        }
        continue;
      }
      return reject(`Error subclass '${localName}' with methods, getters, setters, or static blocks is not supported`);
    }

    const modTag = mod === rootMod ? "" : relative(rootMod.dir, mod.filePath).replace(/\\/g, "/");
    const ctorTag = `class:${modTag}:${localName}`;
    const parentAncestors = base.kind === "builtin" ? [base.name] : base.info.ancestorTags;
    const info: ErrorSubclassInfo = {
      className: localName,
      ctorTag,
      mod,
      cls,
      base,
      ctor,
      superCall,
      nameOverride: nameOverride ?? fieldNameOverride,
      ancestorTags: [ctorTag, ...parentAncestors],
    };
    const okRes = { ok: true as const, info };
    errorClassValidationCache.set(cacheKey, okRes);
    validatedErrorClasses.set(ctorTag, info);
    return okRes;
  };

  type ResolvedIdent =
    | { kind: "fn"; canon: string }
    | { kind: "global"; canon: string }
    | { kind: "enum"; info: EnumInfo }
    | { kind: "errorClass"; info: ErrorSubclassInfo }
    | { kind: "library"; spec: string; exportedName: string }
    | { kind: "skipped"; reason: string };

  const resolveIdentInMod = (
    mod: LoadedModule,
    localName: string,
    at: ts.Node,
    aliasSeen: Set<string> = new Set(),
  ): ResolvedIdent | undefined => {
    if (mod.fnLikes.has(localName)) {
      const fn = mod.fnLikes.get(localName)!;
      if (!fnLikes.has(fn.name)) fnLikes.set(fn.name, fn);
      return { kind: "fn", canon: fn.name };
    }
    if (mod.enums.has(localName)) {
      return { kind: "enum", info: mod.enums.get(localName)! };
    }
    if (mod.errorClasses.has(localName)) {
      const res = validateErrorSubclass(mod, localName, at);
      return res.ok ? { kind: "errorClass", info: res.info } : { kind: "skipped", reason: res.reason };
    }
    if (mod.globalDecls.has(localName)) {
      const gd = mod.globalDecls.get(localName)!;
      if (isImmutableGlobal(gd)) {
        const aliasTarget = unwrapPureAliasIdent(gd.init);
        if (aliasTarget) {
          const aliasKey = `${mod.filePath}:${localName}`;
          if (!aliasSeen.has(aliasKey)) {
            const nextSeen = new Set(aliasSeen);
            nextSeen.add(aliasKey);
            const targetRes = resolveIdentInMod(mod, aliasTarget, at, nextSeen);
            if (targetRes && (targetRes.kind === "fn" || targetRes.kind === "library")) {
              return targetRes;
            }
          }
        }
      }
      if (!globalDeclMap.has(gd.name)) {
        globalDeclMap.set(gd.name, gd);
        globalDeclOrder.push(gd.name);
      }
      return { kind: "global", canon: gd.name };
    }
    if (mod.skippedDecls.has(localName)) {
      return { kind: "skipped", reason: mod.skippedDecls.get(localName)! };
    }
    const imp = mod.imports.get(localName);
    if (!imp) return undefined;
    const targetMod = loadLinkedModule(mod, imp.spec);
    if (targetMod) {
      const resolved = resolveModuleExport(targetMod, imp.exportedName, at, new Set());
      if (!resolved) {
        return fail(at, `imported symbol '${imp.exportedName}' not found in '${targetMod.filePath}'`);
      }
      const { mod: tMod, localName: tLocal } = resolved;
      if (tMod.fnLikes.has(tLocal)) {
        const fn = tMod.fnLikes.get(tLocal)!;
        if (!fnLikes.has(fn.name)) fnLikes.set(fn.name, fn);
        return { kind: "fn", canon: fn.name };
      }
      if (tMod.enums.has(tLocal)) {
        return { kind: "enum", info: tMod.enums.get(tLocal)! };
      }
      if (tMod.errorClasses.has(tLocal)) {
        const res = validateErrorSubclass(tMod, tLocal, at);
        return res.ok ? { kind: "errorClass", info: res.info } : { kind: "skipped", reason: `${tMod.filePath}: ${res.reason}` };
      }
      if (tMod.globalDecls.has(tLocal)) {
        const gd = tMod.globalDecls.get(tLocal)!;
        if (!isImmutableGlobal(gd)) {
          return fail(at, `imported binding '${imp.exportedName}' from '${tMod.filePath}' is mutable ('let'/'var'); only 'const' or unmodified 'let' bindings are supported`);
        }
        const aliasTarget = unwrapPureAliasIdent(gd.init);
        if (aliasTarget) {
          const aliasKey = `${tMod.filePath}:${tLocal}`;
          if (!aliasSeen.has(aliasKey)) {
            const nextSeen = new Set(aliasSeen);
            nextSeen.add(aliasKey);
            const targetRes = resolveIdentInMod(tMod, aliasTarget, at, nextSeen);
            if (targetRes && (targetRes.kind === "fn" || targetRes.kind === "library")) {
              return targetRes;
            }
          }
        }
        if (!globalDeclMap.has(gd.name)) {
          globalDeclMap.set(gd.name, gd);
          globalDeclOrder.push(gd.name);
        }
        return { kind: "global", canon: gd.name };
      }
      if (tMod.skippedDecls.has(tLocal)) {
        return { kind: "skipped", reason: `${tMod.filePath}: ${tMod.skippedDecls.get(tLocal)!}` };
      }
      return fail(at, `imported symbol '${imp.exportedName}' from '${tMod.filePath}' is not a supported pure function or const`);
    }
    if (isRelativeSpecifier(imp.spec)) {
      const declExt = typeLoader.loadModule(mod.typeEnv.dir, imp.spec);
      if (declExt) {
        const declHit = resolveCrossFileTypeDecl(declExt, imp.exportedName, new Set());
        if (declHit?.kind === "enum" && isDeclareEnumDecl(declHit.node, declHit.env)) {
          return { kind: "library", spec: imp.spec, exportedName: imp.exportedName };
        }
      }
      return fail(at, `cannot resolve relative TypeScript module '${imp.spec}' from '${mod.filePath}'`);
    }
    return { kind: "library", spec: imp.spec, exportedName: imp.exportedName };
  };

  const withModule = <T>(mod: LoadedModule, f: () => T): T => {
    const prev = currentMod;
    currentMod = mod;
    try {
      return f();
    } finally {
      currentMod = prev;
    }
  };

  let currentTypeParams = new Map<string, LeanType>();
  const withTypeParams = <T>(tps: Map<string, LeanType>, f: () => T): T => {
    const prev = currentTypeParams;
    currentTypeParams = tps;
    try {
      return f();
    } finally {
      currentTypeParams = prev;
    }
  };

  const nodeContainsTry = (node: ts.Node): boolean => {
    let found = false;
    const walk = (n: ts.Node): void => {
      if (found) return;
      if (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) {
        if (n !== node) return;
      }
      if (ts.isTryStatement(n)) {
        found = true;
        return;
      }
      n.forEachChild(walk);
    };
    walk(node);
    return found;
  };

  const objectOpaqueTypes = new Set<string>();
  /** Strictly narrower than `objectOpaqueTypes`: ONLY opaque types provably guaranteed to satisfy
   *  `typeof x === "object"` (excludes callable/function types like `EventListener`, callable/all-optional
   *  interfaces, and generic `TParam_*` variables). */
  const typeofObjectOpaqueTypes = new Set<string>();
  const genericTypeParamOpaques = new Set<string>();
  let currentAbstracts: Map<string, ParamMeta> | undefined;
  const requireTruthyParam = (opaqueName: string): string => {
    const pname = leanIdent(`tsTruthy_${opaqueName}`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(opaqueType(opaqueName), "Bool"),
    });
    return pname;
  };
  const requireTypePredParam = (pred: RuntimeTypePredKind, opaqueName: string): string => {
    const tag = pred.charAt(0).toUpperCase() + pred.slice(1);
    const pname = leanIdent(`tsIs${tag}_${opaqueName}`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(opaqueType(opaqueName), "Bool"),
    });
    return pname;
  };
  const requireTypeOfParam = (opaqueName: string): string => {
    const pname = leanIdent(`tsTypeOf_${opaqueName}`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(opaqueType(opaqueName), "String"),
    });
    return pname;
  };
  const requireObjectEntriesParam = (
    recType: RecordLeanType,
  ): { fnName: string; entryValType: OpaqueLeanType } => {
    const entryValType = opaqueType("any");
    const pname = leanIdent(`tsObjectEntries_${typeKey(recType)}`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(recType, listType(prodType("String", entryValType))),
    });
    return { fnName: pname, entryValType };
  };
  const requireOpaquePropParam = (opaqueName: string, propName: string, propType: LeanType): string => {
    const pname = leanIdent(`tsProp_${opaqueName}_${propName}`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(opaqueType(opaqueName), propType),
    });
    return pname;
  };
  const requireCastParam = (src: LeanType, dst: OpaqueLeanType): string => {
    const pname = leanIdent(`tsCast_${typeKey(src)}_to_${dst.name}`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(src, dst),
    });
    return pname;
  };
  const requireNumberIsFiniteParam = (): string => {
    const pname = "tsNumberIsFinite";
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType("Int", "Bool"),
    });
    return pname;
  };
  const requireNumberIsIntegerParam = (): string => {
    const pname = "tsNumberIsInteger";
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType("Int", "Bool"),
    });
    return pname;
  };
  const requireSortImplParam = (elemType: LeanType, at: ts.Node): string => {
    if (!currentAbstracts) {
      return fail(at, ".sort()/.toSorted() is only supported inside functions");
    }
    const pname = leanIdent(`tsImplSort_${typeKey(elemType)}`);
    currentAbstracts.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(listType(listType("Int")), funType(listType(elemType), listType(elemType))),
    });
    return pname;
  };
  const canSortElemBeUndefined = (t: LeanType): boolean => {
    if (t === "Unit") return true;
    if (isOptionType(t) || isNullishType(t)) return true;
    if (isAsyncType(t) || isExceptType(t) || isWorldValType(t)) return true;
    if (isOpaqueType(t) && (t.name === "any" || t.name === "unknown")) return true;
    return false;
  };
  const isFreshArrayExpr = (expr: ts.Expression, type: LeanType, env: Map<string, LeanType>): boolean => {
    if (!isListType(type)) return false;
    let cur = expr;
    while (
      ts.isParenthesizedExpression(cur) ||
      ts.isAsExpression(cur) ||
      ts.isTypeAssertionExpression(cur) ||
      ts.isNonNullExpression(cur)
    ) {
      cur = cur.expression;
    }
    if (ts.isArrayLiteralExpression(cur)) return true;
    if (ts.isConditionalExpression(cur)) {
      return isFreshArrayExpr(cur.whenTrue, type, env) && isFreshArrayExpr(cur.whenFalse, type, env);
    }
    if (
      ts.isCallExpression(cur) &&
      ts.isPropertyAccessExpression(cur.expression) &&
      !cur.expression.questionDotToken
    ) {
      const m = cur.expression.name.text;
      if (
        m === "slice" ||
        m === "filter" ||
        m === "map" ||
        m === "flatMap" ||
        m === "concat" ||
        m === "split" ||
        m === "toSorted"
      ) {
        return true;
      }
      if (m === "sort") {
        return isFreshArrayExpr(cur.expression.expression, type, env);
      }
      if (
        ts.isIdentifier(cur.expression.expression) &&
        cur.expression.expression.text === "Object" &&
        !env.has("Object") &&
        (m === "keys" || m === "values" || m === "entries")
      ) {
        return true;
      }
      if (
        ts.isIdentifier(cur.expression.expression) &&
        cur.expression.expression.text === "Array" &&
        !env.has("Array") &&
        m === "from"
      ) {
        return true;
      }
    }
    return false;
  };
  const NON_ESCAPING_ARRAY_METHODS = new Set([
    "slice", "map", "filter", "flatMap", "reduce", "find", "findIndex", "indexOf",
    "includes", "some", "every", "join", "concat", "at", "toSorted", "push", "splice", "sort",
  ]);
  /** Collect any candidate local array names that appear in a potentially-escaping
   *  (aliasing or closure-capturing) position within `nodes`. */
  const collectEscapedArrays = (
    nodes: ts.Node | readonly ts.Node[],
    candidates: ReadonlySet<string> | undefined,
  ): Set<string> => {
    const escaped = new Set<string>();
    if (!candidates || candidates.size === 0) return escaped;
    const isNonEscapingUse = (id: ts.Identifier): boolean => {
      let cur: ts.Node = id;
      while (cur.parent && (ts.isParenthesizedExpression(cur.parent) || ts.isNonNullExpression(cur.parent))) {
        cur = cur.parent;
      }
      const p = cur.parent;
      if (!p) return false;
      if (ts.isSpreadElement(p) && p.expression === cur) return true;
      if (ts.isForOfStatement(p) && p.expression === cur) return true;
      if (ts.isElementAccessExpression(p) && p.expression === cur) return true;
      if (ts.isTypeOfExpression(p) && p.expression === cur) return true;
      if (ts.isPropertyAccessExpression(p) && p.expression === cur) {
        if (p.name.text === "length") return true;
        if (
          p.parent &&
          ts.isCallExpression(p.parent) &&
          p.parent.expression === p &&
          NON_ESCAPING_ARRAY_METHODS.has(p.name.text)
        ) {
          return true;
        }
      }
      if (
        ts.isCallExpression(p) &&
        p.arguments.includes(cur as ts.Expression) &&
        ts.isPropertyAccessExpression(p.expression) &&
        ts.isIdentifier(p.expression.expression) &&
        p.expression.expression.text === "Array" &&
        p.expression.name.text === "isArray"
      ) {
        return true;
      }
      return false;
    };
    const walk = (n: ts.Node, inClosure: boolean): void => {
      const nextClosure =
        inClosure ||
        ts.isFunctionDeclaration(n) ||
        ts.isArrowFunction(n) ||
        ts.isFunctionExpression(n);
      if (ts.isIdentifier(n) && candidates.has(n.text)) {
        const p = n.parent;
        const isPropNameOnly =
          p &&
          ((ts.isPropertyAccessExpression(p) && p.name === n) ||
            (ts.isPropertyAssignment(p) && p.name === n) ||
            (ts.isBindingElement(p) && p.propertyName === n) ||
            (ts.isVariableDeclaration(p) && p.name === n));
        if (!isPropNameOnly) {
          if (nextClosure || !isNonEscapingUse(n)) {
            escaped.add(n.text);
          }
        }
      }
      ts.forEachChild(n, (c) => walk(c, nextClosure));
    };
    if (Array.isArray(nodes)) {
      for (const n of nodes) walk(n, false);
    } else {
      walk(nodes as ts.Node, false);
    }
    return escaped;
  };
  const dropEscapedUnaliased = (ctx: StmtCtx, nodes: ts.Node | readonly ts.Node[]): StmtCtx => {
    if (!ctx.unaliasedArrays || ctx.unaliasedArrays.size === 0) return ctx;
    const escaped = collectEscapedArrays(nodes, ctx.unaliasedArrays);
    if (escaped.size === 0) return ctx;
    const next = new Set(ctx.unaliasedArrays);
    for (const v of escaped) next.delete(v);
    return { ...ctx, unaliasedArrays: next };
  };
  const NULL_LIT_TYPE: LeanType = opaqueType("__reproof_null_placeholder__");
  const UNDEF_LIT_TYPE: LeanType = opaqueType("__reproof_undef_placeholder__");
  const isNullLitType = (t: LeanType): boolean => isOpaqueType(t) && t.name === "__reproof_null_placeholder__";
  const isUndefLitType = (t: LeanType): boolean => isOpaqueType(t) && t.name === "__reproof_undef_placeholder__";
  const isNullishLitType = (t: LeanType): boolean => isNullLitType(t) || isUndefLitType(t);
  const stripShadowedFromCtx = (ctx: StmtCtx, names: ReadonlySet<string>): StmtCtx => {
    if (names.size === 0) return ctx;
    const nextMutVars = new Set(ctx.mutVars);
    const nextMutArrays = new Set(ctx.mutArrays);
    const nextUnaliasedArrays = new Set(ctx.unaliasedArrays ?? []);
    const nextMutMaps = new Set(ctx.mutMaps ?? []);
    const nextNullProtoMaps = new Set(ctx.nullProtoMaps ?? []);
    const nextStaticMaps = new Map(ctx.localStaticMaps ?? []);
    const nextStaticRecords = new Map(ctx.localStaticRecords ?? []);
    const nextProtoFree = new Set(ctx.protoFreeStrings ?? []);
    const nextProtoFreeOpt = new Set(ctx.protoFreeOptionVars ?? []);
    const nextUndefOnly = new Set(ctx.undefOnlyVars ?? []);
    const nextNullOnly = new Set(ctx.nullOnlyVars ?? []);
    const nextLocalRegexes = new Map(ctx.localRegexes ?? []);
    const nextLocalJsMaps = new Map(ctx.localJsMaps ?? []);
    const nextClosedStrings = new Map(ctx.closedStringSets ?? []);
    const nextUncheckedCast = new Set(ctx.uncheckedCastVars ?? []);
    const nextNarrowedProps = new Map(ctx.narrowedProps ?? []);
    const nextNarrowedUnion = new Map(ctx.narrowedUnion ?? []);
    for (const n of names) {
      nextMutVars.delete(n);
      nextMutArrays.delete(n);
      nextUnaliasedArrays.delete(n);
      nextMutMaps.delete(n);
      nextNullProtoMaps.delete(n);
      nextStaticMaps.delete(n);
      nextStaticRecords.delete(n);
      nextProtoFree.delete(n);
      nextProtoFreeOpt.delete(n);
      nextUndefOnly.delete(n);
      nextNullOnly.delete(n);
      nextLocalRegexes.delete(n);
      nextLocalJsMaps.delete(n);
      nextClosedStrings.delete(n);
      nextUncheckedCast.delete(n);
      nextNarrowedUnion.delete(n);
      for (const k of [...nextNarrowedProps.keys()]) {
        if (k === n || k.startsWith(`${n}.`) || k.startsWith(`${n}[`)) nextNarrowedProps.delete(k);
      }
    }
    return {
      ...ctx,
      mutVars: nextMutVars,
      mutArrays: nextMutArrays,
      unaliasedArrays: nextUnaliasedArrays,
      mutMaps: nextMutMaps,
      nullProtoMaps: nextNullProtoMaps,
      localStaticMaps: nextStaticMaps,
      localStaticRecords: nextStaticRecords,
      protoFreeStrings: nextProtoFree,
      protoFreeOptionVars: nextProtoFreeOpt,
      undefOnlyVars: nextUndefOnly,
      nullOnlyVars: nextNullOnly,
      localRegexes: nextLocalRegexes,
      localJsMaps: nextLocalJsMaps,
      closedStringSets: nextClosedStrings,
      uncheckedCastVars: nextUncheckedCast,
      narrowedProps: nextNarrowedProps,
      narrowedUnion: nextNarrowedUnion,
    };
  };
  const JS_NUM_TYPE: LeanType = opaqueType("JsNumber");
  const isJsNumType = (t: LeanType): boolean => isOpaqueType(t) && t.name === "JsNumber";
  const requireToJsNumParam = (src: LeanType, tag: string): string => {
    const pname = leanIdent(`tsToJsNum_${tag}`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(src, JS_NUM_TYPE),
    });
    return pname;
  };
  const requireJsNumCmpParam = (opTag: string): string => {
    const pname = leanIdent(`tsJsNum_${opTag}`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funTypeOfSig([JS_NUM_TYPE, JS_NUM_TYPE], "Bool"),
    });
    return pname;
  };
  const regexGlobals = new Map<string, StaticRegexInfo>();
  const parseRegexLiteral = (node: ts.RegularExpressionLiteral): StaticRegexInfo => {
    const raw = node.text;
    const lastSlash = raw.lastIndexOf("/");
    if (lastSlash <= 0 || raw[0] !== "/") return fail(node, `invalid regular expression literal '${raw}'`);
    const pattern = raw.slice(1, lastSlash);
    const rawFlags = raw.slice(lastSlash + 1);
    const flags = [...rawFlags].sort().join("");
    const key = createHash("sha256").update(`${pattern}\0${flags}`).digest("hex").slice(0, 16);
    return {
      pattern,
      flags,
      key,
      hasGlobal: flags.includes("g"),
      hasSticky: flags.includes("y"),
      node,
    };
  };
  const resolveStaticRegex = (
    expr: ts.Expression,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
  ): StaticRegexInfo | undefined => {
    let cur = expr;
    while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isTypeAssertionExpression(cur) || ts.isNonNullExpression(cur)) {
      cur = cur.expression;
    }
    if (ts.isRegularExpressionLiteral(cur)) return parseRegexLiteral(cur);
    if (ts.isIdentifier(cur)) {
      const envT = env.get(cur.text);
      if ((!envT || sameLeanType(envT, opaqueType("RegExp"))) && !sctx.mutVars.has(cur.text) && sctx.localRegexes?.has(cur.text)) {
        return sctx.localRegexes.get(cur.text);
      }
      if (!envT) {
        const res = resolveIdentInMod(currentMod, cur.text, cur);
        if (res?.kind === "global" && regexGlobals.has(res.canon)) {
          return regexGlobals.get(res.canon);
        }
      }
    }
    return undefined;
  };
  const requireRegexTestParam = (info: StaticRegexInfo): string => {
    const pname = leanIdent(`tsRegexTest_${info.key}`);
    currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType("String", "Bool") });
    return pname;
  };
  const requireRegexMatchParam = (info: StaticRegexInfo): string => {
    const pname = leanIdent(`tsRegexMatch_${info.key}`);
    currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType("String", optionType("TsRegExpMatch")) });
    return pname;
  };
  const requireRegexMatchGlobalParam = (info: StaticRegexInfo): string => {
    const pname = leanIdent(`tsRegexMatchG_${info.key}`);
    currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType("String", optionType(listType("String"))) });
    return pname;
  };
  const requireRegexReplaceParam = (info: StaticRegexInfo): string => {
    const pname = leanIdent(`tsRegexReplace_${info.key}`);
    currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funTypeOfSig(["String", "String"], "String") });
    return pname;
  };
  const requireRegexValParam = (info: StaticRegexInfo): string => {
    if (info.hasGlobal || info.hasSticky) {
      fail(
        info.node,
        `stateful RegExp flag '${info.hasSticky ? "y" : "g"}' cannot be evaluated as a first-class RegExp value because JS mutates lastIndex across calls`,
      );
    }
    const pname = leanIdent(`tsRegexVal_${info.key}`);
    currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: opaqueType("RegExp") });
    return pname;
  };
  /** Soundness predicate: can a value of type `t` be soundly boxed into `TsOpaque_unknown`?
   *  MUST reject Option/nullish, TsErr, Except, TsWorld, TsAsync, JsNumber, any, and open records so
   *  null/undefined conflation or effect erasure can never sneak through `Record<string, unknown>`. */
  const canBoxToUnknown = (t: LeanType): boolean => {
    if (t === "String" || t === "Int" || t === "Bool") return true;
    if (isOpaqueType(t)) {
      return (
        t.name !== "any" &&
        t.name !== "unknown" &&
        t.name !== "TsWorld" &&
        !isJsNumType(t) &&
        !isNullishLitType(t)
      );
    }
    if (isRecordType(t)) return !isOpenRecordType(t) && t.fields.every((f) => canBoxToUnknown(f.type));
    if (isListType(t)) return canBoxToUnknown(t.elem);
    if (isProdType(t)) return !sameLeanType(t.fst, WORLD_TYPE) && canBoxToUnknown(t.fst) && canBoxToUnknown(t.snd);
    return false;
  };
  const requireBoxUnknownParam = (src: LeanType): string => {
    const pname = leanIdent(`tsBox_${typeKey(src)}_to_unknown`);
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funType(src, opaqueType("unknown")),
    });
    return pname;
  };
  const mergeAbstracts = (params: readonly ParamMeta[] | undefined): void => {
    if (!params || !currentAbstracts) return;
    for (const p of params) currentAbstracts.set(p.leanName, p);
  };

  if (!fnLikes.has(entryName) && rootMod.globalDecls.has(entryName)) {
    const entryGd = rootMod.globalDecls.get(entryName)!;
    if (isImmutableGlobal(entryGd)) {
      const resolvedEntry = resolveIdentInMod(rootMod, entryName, entryGd.node);
      if (resolvedEntry?.kind === "fn" && fnLikes.has(resolvedEntry.canon)) {
        const targetFn = fnLikes.get(resolvedEntry.canon)!;
        if (!(targetFn.typeParameters?.length && entryGd.typeNode)) {
          fnLikes.set(entryName, { ...targetFn, name: entryName, localName: entryName });
        }
      }
    }
  }
  if (!fnLikes.has(entryName)) {
    const skipReason = skippedDecls.get(entryName);
    if (skipReason) {
      throw new TranslateError(`${fileName}: entry '${entryName}' is not supported: ${skipReason}`);
    }
    throw new TranslateError(
      `${fileName}: entry function '${entryName}' not found (defined: ${[...fnLikes.keys()].join(", ") || "none"})`,
    );
  }

  const WORLD_TYPE: LeanType = opaqueType("TsWorld");
  const WORLD_VAR = "tsWorld_st";
  const worldValType = (elem: LeanType): LeanType => prodType(WORLD_TYPE, elem);
  const isWorldValType = (t: LeanType): t is Extract<LeanType, { kind: "prod" }> =>
    isProdType(t) && sameLeanType(t.fst, WORLD_TYPE);
  const isWorldTransformer = (t: LeanType): boolean =>
    isFunType(t) && sameLeanType(t.dom, WORLD_TYPE) && sameLeanType(t.cod, WORLD_TYPE);
  let useExceptions = Boolean(opts.enableExceptions);
  let currentWorldUsedRef: { used: boolean } | undefined;
  const markWorldUsed = (): void => {
    if (currentWorldUsedRef) currentWorldUsedRef.used = true;
  };
  const requireAnyIdxParam = (): string => {
    const pname = leanIdent("tsIdx_any");
    currentAbstracts?.set(pname, {
      tsName: pname,
      leanName: pname,
      type: funTypeOfSig([WORLD_TYPE, opaqueType("any"), "String"], worldValType(opaqueType("any"))),
    });
    return pname;
  };

  /** Compute a content SHA-256 over an imported local helper's defining module and the full
   *  transitive closure of all non-type-only local/alias TS modules it imports or re-exports.
   *  Returns undefined if a relative local dependency cannot be resolved or dynamic require/import is present. */
  const computeImportedHelperHash = (fn: FnLike): string | undefined => {
    const hash = createHash("sha256");
    hash.update(`fn:${fn.localName}\0`);
    const rootDir = dirname(resolve(rootMod.filePath));
    const visited = new Set<string>();
    const visitMod = (filePath: string, modText: string, modSf: ts.SourceFile): boolean => {
      const abs = resolve(filePath);
      const rel = relative(rootDir, abs).replace(/\\/g, "/");
      if (visited.has(abs)) {
        hash.update(`cycle:${rel}\0`);
        return true;
      }
      visited.add(abs);
      const norm = modText.replace(/\r\n/g, "\n");
      hash.update(`rel:${rel}\0len:${norm.length}\0${norm}\0`);
      const specs: string[] = [];
      let hasDynamicImport = false;
      for (const stmt of modSf.statements) {
        if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) {
          const cl = stmt.importClause;
          if (cl?.isTypeOnly) continue;
          if (
            cl &&
            !cl.name &&
            cl.namedBindings &&
            ts.isNamedImports(cl.namedBindings) &&
            cl.namedBindings.elements.length > 0 &&
            cl.namedBindings.elements.every((el) => el.isTypeOnly)
          ) {
            continue;
          }
          specs.push(stmt.moduleSpecifier.text);
        } else if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) {
          if (stmt.isTypeOnly) continue;
          if (
            stmt.exportClause &&
            ts.isNamedExports(stmt.exportClause) &&
            stmt.exportClause.elements.length > 0 &&
            stmt.exportClause.elements.every((el) => el.isTypeOnly)
          ) {
            continue;
          }
          specs.push(stmt.moduleSpecifier.text);
        }
      }
      const scanDynamic = (n: ts.Node): void => {
        if (hasDynamicImport) return;
        if (ts.isCallExpression(n)) {
          if (n.expression.kind === ts.SyntaxKind.ImportKeyword) {
            if (n.arguments.length === 1 && ts.isStringLiteral(n.arguments[0]!)) {
              specs.push(n.arguments[0]!.text);
            } else {
              hasDynamicImport = true;
            }
          } else if (ts.isIdentifier(n.expression) && n.expression.text === "require") {
            if (n.arguments.length === 1 && ts.isStringLiteral(n.arguments[0]!)) {
              specs.push(n.arguments[0]!.text);
            } else {
              hasDynamicImport = true;
            }
          }
        }
        ts.forEachChild(n, scanDynamic);
      };
      scanDynamic(modSf);
      if (hasDynamicImport) return false;
      specs.sort();
      const modDir = dirname(abs);
      for (const spec of specs) {
        hash.update(`imp:${spec}\0`);
        const hit = resolveTsModuleFile([modDir, ...resolveDirs], spec, opts.readFile);
        if (hit) {
          const hitSf =
            loadedModules.get(hit.filePath)?.sf ??
            ts.createSourceFile(hit.filePath, hit.text, ts.ScriptTarget.Latest, true);
          if (!visitMod(hit.filePath, hit.text, hitSf)) return false;
        } else if (isRelativeSpecifier(spec)) {
          return false;
        }
      }
      return true;
    };
    if (!visitMod(fn.mod.filePath, fn.mod.sf.getFullText(), fn.mod.sf)) return undefined;
    return hash.digest("hex").slice(0, 16);
  };

  /** Parse a flagless, non-empty, metacharacter-free, capture-free literal RegExp (e.g. `/\./`)
   *  into its exact literal separator string for `.split()`. Returns undefined for any RegExp
   *  with flags, metacharacters, character classes, quantifiers, anchors, alternation, captures, or empty body. */
  const parseLiteralSplitRegex = (node: ts.RegularExpressionLiteral): string | undefined => {
    const raw = node.text;
    const lastSlash = raw.lastIndexOf("/");
    if (lastSlash <= 0 || raw[0] !== "/") return undefined;
    const flags = raw.slice(lastSlash + 1);
    if (flags.length > 0) return undefined;
    const body = raw.slice(1, lastSlash);
    if (body.length === 0) return undefined;
    const UNESCAPED_META = new Set(["^", "$", ".", "*", "+", "?", "(", ")", "[", "]", "{", "}", "|", "/"]);
    const ESCAPED_LITERAL_PUNCT = new Set([
      ".", "/", "\\", "-", "+", "*", "?", "^", "$", "(", ")", "[", "]", "{", "}", "|",
      ",", ":", ";", "_", "=", "!", "<", ">", "#", "@", "%", "&", "~", "'", "\"", "`",
    ]);
    let out = "";
    for (let i = 0; i < body.length; i++) {
      const ch = body[i]!;
      if (ch === "\\") {
        if (i + 1 >= body.length) return undefined;
        const next = body[++i]!;
        if (next === "n") out += "\n";
        else if (next === "r") out += "\r";
        else if (next === "t") out += "\t";
        else if (ESCAPED_LITERAL_PUNCT.has(next)) out += next;
        else return undefined;
      } else if (UNESCAPED_META.has(ch)) {
        return undefined;
      } else {
        out += ch;
      }
    }
    return out.length > 0 ? out : undefined;
  };

  const typeNodeNullability = (
    node: ts.TypeNode | undefined,
    typeEnv: ModuleTypeEnv = currentMod.typeEnv,
    resolving: Set<string> = new Set(),
  ): { hasNull: boolean; hasUndef: boolean } => {
    if (!node) return { hasNull: false, hasUndef: false };
    if (ts.isParenthesizedTypeNode(node)) return typeNodeNullability(node.type, typeEnv, resolving);
    if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword) {
      return typeNodeNullability(node.type, typeEnv, resolving);
    }
    if (node.kind === ts.SyntaxKind.NullKeyword || (ts.isLiteralTypeNode(node) && node.literal.kind === ts.SyntaxKind.NullKeyword)) {
      return { hasNull: true, hasUndef: false };
    }
    if (node.kind === ts.SyntaxKind.UndefinedKeyword) {
      return { hasNull: false, hasUndef: true };
    }
    if (ts.isUnionTypeNode(node)) {
      let hasNull = false;
      let hasUndef = false;
      for (const m of node.types) {
        const sub = typeNodeNullability(m, typeEnv, resolving);
        if (sub.hasNull) hasNull = true;
        if (sub.hasUndef) hasUndef = true;
      }
      return { hasNull, hasUndef };
    }
    if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) && !node.typeArguments?.length) {
      const refName = node.typeName.text;
      const key = `${typeEnv.sf.fileName}:nullab:${refName}`;
      if (resolving.has(key)) return { hasNull: false, hasUndef: false };
      const next = new Set(resolving);
      next.add(key);
      const localAlias = typeEnv === rootTypeEnv ? typeAliases.get(refName) : typeEnv.typeAliases.get(refName);
      if (localAlias) return typeNodeNullability(localAlias, typeEnv, next);
      const hit = resolveCrossFileTypeDecl(typeEnv, refName, new Set());
      if (hit?.kind === "alias") return typeNodeNullability(hit.node, hit.env, next);
    }
    return { hasNull: false, hasUndef: false };
  };

  const buildRecordField = (
    name: string,
    ft: LeanType,
    typeNode: ts.TypeNode | undefined,
    isOptional: boolean,
    typeEnv: ModuleTypeEnv,
  ): RecordField => {
    if (ft === "TsErr" || (isOpaqueType(ft) && (ft.name === "any" || ft.name === "unknown"))) {
      return { name, type: ft };
    }
    const { hasNull, hasUndef: nodeHasUndef } = typeNodeNullability(typeNode, typeEnv);
    const hasUndef = isOptional || nodeHasUndef;
    const baseElem = isOptionType(ft) ? ft.elem : isNullishType(ft) ? ft.elem : ft;
    if (hasNull && hasUndef) {
      return { name, type: nullishType(baseElem) };
    }
    if (hasUndef) {
      return { name, type: isOptionType(ft) ? ft : optionType(ft), nullability: "undef" };
    }
    if (hasNull) {
      return { name, type: isOptionType(ft) ? ft : optionType(ft), nullability: "null" };
    }
    return { name, type: ft };
  };

  const isConcreteDefaultParamType = (t: LeanType): boolean => {
    if (t === "Int" || t === "String" || t === "Bool") return true;
    if (typeof t === "string") return false;
    switch (t.kind) {
      case "list":
        return isConcreteDefaultParamType(t.elem);
      case "prod":
        return isConcreteDefaultParamType(t.fst) && isConcreteDefaultParamType(t.snd);
      case "record":
        return (
          t.fields.length > 0 &&
          t.fields.every((f) => {
            const ft = f.type;
            if (isExceptType(ft) || isTryExceptType(ft) || isOutcomeType(ft) || isAsyncType(ft) || isNeverType(ft) || isFunType(ft) || isCharCodeType(ft)) {
              return false;
            }
            if (ft === "TsErr" || ft === "Unit" || ft === "TsStatelessRegex") return false;
            if (isOpaqueType(ft) && (ft.name === "any" || ft.name === "unknown" || isNullishLitType(ft) || isJsNumType(ft))) {
              return false;
            }
            return true;
          })
        );
      case "taggedUnion":
      case "typeofUnion":
        return true;
      case "opaque":
        return t.name !== "any" && t.name !== "unknown" && !isNullishLitType(t) && !isJsNumType(t);
      default:
        return false;
    }
  };

  /** Soundly infer the concrete non-nullish Lean type of an unannotated function
   *  parameter's default initializer. Returns `undefined` (causing loud rejection)
   *  for `null`/`undefined`, empty `[]`/`{}`, mutable bindings, impure/unknown calls,
   *  or ambiguous nullable/union defaults. */
  const inferDefaultParamType = (
    init: ts.Expression,
    earlierParams: ReadonlyMap<string, LeanType> = new Map(),
    resolving: Set<string> = new Set(),
    typeEnv: ModuleTypeEnv = currentMod.typeEnv,
    mod?: LoadedModule,
  ): LeanType | undefined => {
    const inferExpr = (
      e: ts.Expression,
      curEarlier: ReadonlyMap<string, LeanType>,
      curEnv: ModuleTypeEnv,
      curMod: LoadedModule | undefined,
      visited: Set<string>,
    ): LeanType | undefined => {
      if (ts.isParenthesizedExpression(e)) return inferExpr(e.expression, curEarlier, curEnv, curMod, visited);
      if (ts.isSatisfiesExpression(e)) {
        const annT = (() => {
          try {
            return annotationType(e.type, "default parameter satisfies", e, resolving, curEnv);
          } catch {
            return undefined;
          }
        })();
        if (!annT || !isConcreteDefaultParamType(annT)) return undefined;
        let innerUnwrapped = e.expression;
        while (ts.isParenthesizedExpression(innerUnwrapped)) innerUnwrapped = innerUnwrapped.expression;
        if (ts.isArrayLiteralExpression(innerUnwrapped) && innerUnwrapped.elements.length === 0 && isListType(annT)) {
          return annT;
        }
        const innerT = inferExpr(e.expression, curEarlier, curEnv, curMod, visited);
        return innerT !== undefined ? annT : undefined;
      }
      if (ts.isAsExpression(e) || ts.isTypeAssertionExpression(e)) {
        if (
          ts.isTypeReferenceNode(e.type) &&
          ts.isIdentifier(e.type.typeName) &&
          e.type.typeName.text === "const"
        ) {
          return inferExpr(e.expression, curEarlier, curEnv, curMod, visited);
        }
        const annT = (() => {
          try {
            return annotationType(e.type, "default parameter cast", e, resolving, curEnv);
          } catch {
            return undefined;
          }
        })();
        if (!annT || !isConcreteDefaultParamType(annT)) return undefined;
        let innerUnwrapped = e.expression;
        while (ts.isParenthesizedExpression(innerUnwrapped)) innerUnwrapped = innerUnwrapped.expression;
        // Empty array `[] as T[]` is runtime-exact (never lies about element values).
        if (ts.isArrayLiteralExpression(innerUnwrapped) && innerUnwrapped.elements.length === 0 && isListType(annT)) {
          return annT;
        }
        const innerT = inferExpr(e.expression, curEarlier, curEnv, curMod, visited);
        if (!innerT) return undefined;
        if (sameLeanType(innerT, annT)) return annT;
        if (isTypeofUnionType(annT) && annT.branches.some((b) => sameLeanType(b.type, innerT))) return annT;
        if (isTaggedUnionType(annT) && isRecordType(innerT)) return annT;
        return undefined;
      }
      if (ts.isNumericLiteral(e)) {
        const v = Number(e.text);
        return Number.isInteger(v) && Number.isSafeInteger(v) ? "Int" : undefined;
      }
      if (ts.isBigIntLiteral(e)) return "Int";
      if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return "String";
      if (ts.isTemplateExpression(e)) {
        for (const span of e.templateSpans) {
          const st = inferExpr(span.expression, curEarlier, curEnv, curMod, visited);
          if (st !== "String" && st !== "Int" && st !== "Bool") return undefined;
        }
        return "String";
      }
      if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return "Bool";
      if (e.kind === ts.SyntaxKind.NullKeyword) return undefined;
      if (ts.isPrefixUnaryExpression(e)) {
        if (e.operator === ts.SyntaxKind.MinusToken || e.operator === ts.SyntaxKind.PlusToken) {
          if (ts.isNumericLiteral(e.operand)) {
            const v = Number(e.operand.text);
            const signed = e.operator === ts.SyntaxKind.MinusToken ? -v : v;
            return Number.isInteger(signed) && Number.isSafeInteger(signed) ? "Int" : undefined;
          }
          if (ts.isBigIntLiteral(e.operand)) return "Int";
          return inferExpr(e.operand, curEarlier, curEnv, curMod, visited) === "Int" ? "Int" : undefined;
        }
        if (e.operator === ts.SyntaxKind.ExclamationToken) {
          return inferExpr(e.operand, curEarlier, curEnv, curMod, visited) === "Bool" ? "Bool" : undefined;
        }
        return undefined;
      }
      if (ts.isBinaryExpression(e)) {
        const op = e.operatorToken.kind;
        const lt = inferExpr(e.left, curEarlier, curEnv, curMod, visited);
        const rt = inferExpr(e.right, curEarlier, curEnv, curMod, visited);
        if (!lt || !rt) return undefined;
        if (op === ts.SyntaxKind.PlusToken) {
          if (lt === "Int" && rt === "Int") return "Int";
          if (lt === "String" && rt === "String") return "String";
          return undefined;
        }
        if (op === ts.SyntaxKind.MinusToken || op === ts.SyntaxKind.AsteriskToken) {
          return lt === "Int" && rt === "Int" ? "Int" : undefined;
        }
        if (
          op === ts.SyntaxKind.LessThanToken ||
          op === ts.SyntaxKind.LessThanEqualsToken ||
          op === ts.SyntaxKind.GreaterThanToken ||
          op === ts.SyntaxKind.GreaterThanEqualsToken
        ) {
          return (lt === "Int" && rt === "Int") || (lt === "String" && rt === "String") ? "Bool" : undefined;
        }
        if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
          return sameLeanType(lt, rt) && (lt === "Int" || lt === "String" || lt === "Bool") ? "Bool" : undefined;
        }
        if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
          return lt === "Bool" && rt === "Bool" ? "Bool" : undefined;
        }
        if (op === ts.SyntaxKind.QuestionQuestionToken) {
          if ((isOptionType(lt) || isNullishType(lt)) && sameLeanType(lt.elem, rt)) return rt;
          return undefined;
        }
        return undefined;
      }
      if (ts.isConditionalExpression(e)) {
        const ct = inferExpr(e.condition, curEarlier, curEnv, curMod, visited);
        if (ct !== "Bool") return undefined;
        const tt = inferExpr(e.whenTrue, curEarlier, curEnv, curMod, visited);
        const ft = inferExpr(e.whenFalse, curEarlier, curEnv, curMod, visited);
        return tt && ft && sameLeanType(tt, ft) ? tt : undefined;
      }
      if (ts.isIdentifier(e)) {
        if (e.text === "undefined" || e.text === "NaN" || e.text === "Infinity") return undefined;
        if (curEarlier.has(e.text)) return curEarlier.get(e.text);
        if (curMod) {
          const res = withModule(curMod, () => {
            try {
              return resolveIdentInMod(curMod, e.text, e);
            } catch {
              return undefined;
            }
          });
          if (res?.kind === "global") {
            const gd = globalDeclMap.get(res.canon);
            if (!gd || !isImmutableGlobal(gd)) return undefined;
            const vKey = `${gd.mod.filePath}:${gd.localName}`;
            if (visited.has(vKey)) return undefined;
            const nextVisited = new Set(visited);
            nextVisited.add(vKey);
            if (gd.typeNode) {
              const annT = withModule(gd.mod, () => {
                try {
                  return annotationType(gd.typeNode, `const '${gd.localName}'`, gd.node, resolving, gd.mod.typeEnv);
                } catch {
                  return undefined;
                }
              });
              if (annT !== undefined) return annT;
            }
            return inferExpr(gd.init, new Map(), gd.mod.typeEnv, gd.mod, nextVisited);
          }
          return undefined;
        }
        const declHit = resolveConstDeclCrossFile(curEnv, e.text, typeLoader);
        if (!declHit) return undefined;
        const vKey = `${declHit.env.sf.fileName}:${e.text}`;
        if (visited.has(vKey)) return undefined;
        const nextVisited = new Set(visited);
        nextVisited.add(vKey);
        if (declHit.typeNode) {
          try {
            const annT = annotationType(declHit.typeNode, `const '${e.text}'`, e, resolving, declHit.env);
            if (annT !== undefined) return annT;
          } catch {
            // fall through to initializer inference
          }
        }
        return inferExpr(declHit.init, new Map(), declHit.env, undefined, nextVisited);
      }
      if (ts.isPropertyAccessExpression(e) && !e.questionDotToken) {
        if (ts.isIdentifier(e.expression)) {
          const enumId = e.expression;
          if (curMod) {
            const localEnum = curMod.enums.get(enumId.text);
            if (localEnum?.members.has(e.name.text)) return localEnum.kind === "string" ? "String" : "Int";
            const res = withModule(curMod, () => {
              try {
                return resolveIdentInMod(curMod, enumId.text, enumId);
              } catch {
                return undefined;
              }
            });
            if (res?.kind === "enum" && res.info.members.has(e.name.text)) {
              return res.info.kind === "string" ? "String" : "Int";
            }
          }
          const envEnum = resolveEnumInTypeEnv(curEnv, enumId.text);
          if (envEnum?.members.has(e.name.text)) return envEnum.kind === "string" ? "String" : "Int";
        }
        const objT = inferExpr(e.expression, curEarlier, curEnv, curMod, visited);
        if (!objT) return undefined;
        if (e.name.text === "length" && (objT === "String" || isListType(objT))) return "Int";
        if (isRecordType(objT)) {
          const fld = objT.fields.find((f) => f.name === e.name.text);
          return fld?.type;
        }
        return undefined;
      }
      if (ts.isArrayLiteralExpression(e)) {
        if (e.elements.length === 0) return undefined;
        let elemT: LeanType | undefined;
        for (const el of e.elements) {
          if (ts.isOmittedExpression(el) || ts.isSpreadElement(el)) return undefined;
          const t = inferExpr(el, curEarlier, curEnv, curMod, visited);
          if (!t || !isConcreteDefaultParamType(t)) return undefined;
          if (!elemT) elemT = t;
          else if (!sameLeanType(elemT, t)) return undefined;
        }
        return elemT ? listType(elemT) : undefined;
      }
      if (ts.isObjectLiteralExpression(e)) {
        if (e.properties.length === 0) return undefined;
        const fields: RecordField[] = [];
        const seen = new Set<string>();
        for (const prop of e.properties) {
          let fname: string | undefined;
          let valExpr: ts.Expression | undefined;
          if (ts.isPropertyAssignment(prop) && (ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name))) {
            fname = prop.name.text;
            valExpr = prop.initializer;
          } else if (ts.isShorthandPropertyAssignment(prop)) {
            fname = prop.name.text;
            valExpr = prop.name;
          } else {
            return undefined;
          }
          if (!fname || fname === "__proto__" || seen.has(fname)) return undefined;
          seen.add(fname);
          const ft = inferExpr(valExpr, curEarlier, curEnv, curMod, visited);
          if (!ft || !isConcreteDefaultParamType(ft)) return undefined;
          fields.push({ name: fname, type: ft });
        }
        return fields.length > 0 ? recordType(fields) : undefined;
      }
      if (
        ts.isCallExpression(e) &&
        ts.isPropertyAccessExpression(e.expression) &&
        !e.expression.questionDotToken &&
        ts.isIdentifier(e.expression.expression) &&
        e.expression.expression.text === "Math" &&
        !curEarlier.has("Math") &&
        (!curMod || isUnshadowedBuiltinInMod(curMod, "Math")) &&
        (e.expression.name.text === "max" ||
          e.expression.name.text === "min" ||
          e.expression.name.text === "abs" ||
          e.expression.name.text === "floor" ||
          e.expression.name.text === "ceil") &&
        e.arguments.length >= 1 &&
        e.arguments.every((a) => !ts.isSpreadElement(a) && inferExpr(a, curEarlier, curEnv, curMod, visited) === "Int")
      ) {
        return "Int";
      }
      return undefined;
    };

    const inferred = inferExpr(init, earlierParams, typeEnv, mod, new Set());
    return inferred && isConcreteDefaultParamType(inferred) ? inferred : undefined;
  };

  // ---- type annotations ----------------------------------------------------
  const parseMethodSigType = (
    params: readonly ts.ParameterDeclaration[],
    retNode: ts.TypeNode | undefined,
    what: string,
    at: ts.Node,
    resolving: Set<string>,
    typeEnv: ModuleTypeEnv,
  ): LeanType => {
    const ret = annotationType(retNode, `${what} return`, at, resolving, typeEnv);
    if (!ret) return fail(at, `${what} needs an explicit return type`);
    const earlier = new Map<string, LeanType>();
    const pTypes = params.map((p) => {
      const pt = annotationType(p.type, `${what} parameter`, p, resolving, typeEnv)
        ?? (p.initializer ? inferDefaultParamType(p.initializer, earlier, resolving, typeEnv) : undefined);
      if (!pt) return fail(p, `${what} parameter needs an explicit type`);
      const paramT = (p.initializer || p.questionToken) && !isOptionType(pt) ? optionType(pt) : pt;
      if (ts.isIdentifier(p.name)) {
        earlier.set(p.name.text, p.initializer ? pt : paramT);
      }
      return paramT;
    });
    if (ret === "Unit") {
      return pTypes.length === 0 ? funType(WORLD_TYPE, WORLD_TYPE) : funTypeOfSig([...pTypes, WORLD_TYPE], WORLD_TYPE);
    }
    const effRet = useExceptions && !isAsyncType(ret) ? exceptType(ret) : ret;
    if (pTypes.length === 0) return funType("Unit", effRet);
    return funTypeOfSig(pTypes, effRet);
  };

  const parseClassPickedMembers = (
    cls: ts.ClassDeclaration,
    keys: Set<string>,
    what: string,
    at: ts.Node,
    resolving: Set<string>,
    typeEnv: ModuleTypeEnv,
  ): RecordLeanType => {
    const fields: RecordField[] = [];
    const seen = new Set<string>();
    const addField = (name: string, type: LeanType) => {
      if (!keys.has(name) || seen.has(name)) return;
      seen.add(name);
      fields.push({ name, type });
    };
    for (const member of cls.members) {
      if (ts.isConstructorDeclaration(member)) {
        for (const p of member.parameters) {
          if (!ts.isIdentifier(p.name) || !keys.has(p.name.text)) continue;
          const ft = annotationType(p.type, `${what} field '${p.name.text}'`, p, resolving, typeEnv);
          if (ft) addField(p.name.text, ft);
        }
      } else if (ts.isPropertyDeclaration(member) && ts.isIdentifier(member.name) && keys.has(member.name.text)) {
        const name = member.name.text;
        if (member.initializer && ts.isArrowFunction(member.initializer)) {
          addField(name, parseMethodSigType(member.initializer.parameters, member.initializer.type, `${what} method '${name}'`, member, resolving, typeEnv));
        } else {
          const ft = annotationType(member.type, `${what} field '${name}'`, member, resolving, typeEnv);
          if (ft) addField(name, ft);
        }
      } else if (ts.isMethodDeclaration(member) && ts.isIdentifier(member.name) && keys.has(member.name.text)) {
        addField(member.name.text, parseMethodSigType(member.parameters, member.type, `${what} method '${member.name.text}'`, member, resolving, typeEnv));
      } else if (ts.isGetAccessorDeclaration(member) && ts.isIdentifier(member.name) && keys.has(member.name.text)) {
        const ft = annotationType(member.type, `${what} getter '${member.name.text}'`, member, resolving, typeEnv);
        if (ft) addField(member.name.text, ft);
      }
    }
    for (const k of keys) {
      if (!seen.has(k)) return fail(at, `${what}: picked member '${k}' not found on class '${cls.name?.text ?? "<anon>"}'`);
    }
    return recordType(fields);
  };

  const resolveNamedClass = (
    name: string,
    typeEnv: ModuleTypeEnv,
    visited: Set<string> = new Set(),
  ): { cls: ts.ClassDeclaration; env: ModuleTypeEnv } | undefined => {
    const key = `${typeEnv.sf.fileName}:${name}`;
    if (visited.has(key)) return undefined;
    visited.add(key);
    const localCls = typeEnv === rootTypeEnv ? preTypeEnv.classes.get(name) : typeEnv.classes.get(name);
    if (localCls) return { cls: localCls, env: typeEnv === rootTypeEnv ? preTypeEnv : typeEnv };
    const imp = typeEnv.importedFrom.get(name) ?? typeEnv.reexports.get(name);
    if (imp) {
      const ext = typeLoader.loadModule(typeEnv.dir, imp.spec);
      if (ext) return resolveNamedClass(imp.exportedName, ext, visited);
    }
    for (const spec of typeEnv.starReexports) {
      const ext = typeLoader.loadModule(typeEnv.dir, spec);
      if (!ext) continue;
      const found = resolveNamedClass(name, ext, visited);
      if (found) return found;
    }
    return undefined;
  };

  const parseInterfaceDecl = (
    decl: ts.InterfaceDeclaration,
    what: string,
    at: ts.Node,
    resolving: Set<string>,
    typeEnv: ModuleTypeEnv,
  ): RecordLeanType => {
    const baseFields = new Map<string, RecordField>();
    for (const hc of decl.heritageClauses ?? []) {
      if (hc.token !== ts.SyntaxKind.ExtendsKeyword) continue;
      for (const expr of hc.types) {
        const baseName = expr.expression.getText(typeEnv.sf);
        const bt = resolveTypeByName(baseName, expr.typeArguments, `${what} extends ${baseName}`, expr, resolving, typeEnv);
        if (bt && isRecordType(bt)) {
          for (const f of bt.fields) baseFields.set(f.name, f);
        }
      }
    }
    const own = decl.members.length > 0 ? parseRecordMembers(decl.members, what, at, resolving, typeEnv) : undefined;
    if (own) for (const f of own.fields) baseFields.set(f.name, f);
    if (baseFields.size === 0) return fail(at, `${what}: empty interface '${decl.name.text}' is not supported`);
    return recordType([...baseFields.values()]);
  };

  const parseRecordMembers = (
    members: readonly ts.TypeElement[],
    what: string,
    at: ts.Node,
    resolving: Set<string>,
    typeEnv: ModuleTypeEnv = rootTypeEnv,
  ): RecordLeanType => {
    const fields: RecordField[] = [];
    const seen = new Set<string>();
    for (const m of members) {
      if (ts.isMethodSignature(m)) {
        const pname = ts.isIdentifier(m.name)
          ? m.name.text
          : ts.isStringLiteral(m.name)
          ? m.name.text
          : fail(m.name, `${what}: record method name must be an identifier or string literal`);
        if (seen.has(pname)) return fail(m, `${what}: duplicate record field '${pname}'`);
        seen.add(pname);
        fields.push({ name: pname, type: parseMethodSigType(m.parameters, m.type, `${what} method '${pname}'`, m, resolving, typeEnv) });
        continue;
      }
      if (!ts.isPropertySignature(m)) return fail(m, `${what}: only plain property or method signatures are supported in record types`);
      const pname = ts.isIdentifier(m.name)
        ? m.name.text
        : ts.isStringLiteral(m.name)
        ? m.name.text
        : fail(m.name, `${what}: record field name must be an identifier or string literal`);
      if (seen.has(pname)) return fail(m, `${what}: duplicate record field '${pname}'`);
      seen.add(pname);
      let ft: LeanType | undefined;
      try {
        ft = annotationType(m.type, `${what} field '${pname}'`, m, resolving, typeEnv);
      } catch (e) {
        if (e instanceof TranslateError && m.type && !ts.isIndexSignatureDeclaration(m)) {
          // Preserve closed record structure when an uninspected sibling field has an
          // unsupported union/advanced type (e.g. `protoPath?: string | string[]`).
          // Encode normalized type text into the opaque name so type changes never collide.
          const fieldClean = pname.replace(/[^A-Za-z0-9_]+/g, "_").replace(/^_+|_+$/g, "") || "F";
          const sigClean = m.type.getText(typeEnv.sf).replace(/[^A-Za-z0-9_]+/g, "_").replace(/^_+|_+$/g, "").slice(0, 40) || "T";
          ft = opaqueType(`Field_${fieldClean}_${sigClean}`);
        } else {
          throw e;
        }
      }
      if (!ft) return fail(m, `${what} field '${pname}' needs an explicit type`);
      fields.push(buildRecordField(pname, ft, m.type, Boolean(m.questionToken), typeEnv));
    }
    if (fields.length === 0) return fail(at, `${what}: empty record types are not supported`);
    return recordType(fields);
  };

  const sfEnumsCache = new Map<string, Map<string, EnumInfo>>();
  const getEnumsInSourceFile = (sf: ts.SourceFile): Map<string, EnumInfo> => {
    const cached = sfEnumsCache.get(sf.fileName);
    if (cached) return cached;
    const map = new Map<string, EnumInfo>();
    for (const st of sf.statements) {
      if (ts.isEnumDeclaration(st)) {
        const info = evalEnumDecl(st);
        if (info) map.set(st.name.text, info);
      }
    }
    sfEnumsCache.set(sf.fileName, map);
    return map;
  };
  const resolveEnumInTypeEnv = (
    typeEnv: ModuleTypeEnv,
    name: string,
    visited: Set<string> = new Set(),
  ): EnumInfo | undefined => {
    const key = `${typeEnv.sf.fileName}:${name}`;
    if (visited.has(key)) return undefined;
    visited.add(key);
    const direct = getEnumsInSourceFile(typeEnv.sf).get(name);
    if (direct) return direct;
    const aliased = typeEnv.localExports.get(name);
    if (aliased && aliased !== name) {
      const hit = resolveEnumInTypeEnv(typeEnv, aliased, visited);
      if (hit) return hit;
    }
    const imp = typeEnv.reexports.get(name) ?? typeEnv.importedFrom.get(name);
    if (imp) {
      const next = typeLoader.loadModule(typeEnv.dir, imp.spec);
      if (next) return resolveEnumInTypeEnv(next, imp.exportedName, visited);
    }
    for (const spec of typeEnv.starReexports) {
      const next = typeLoader.loadModule(typeEnv.dir, spec);
      if (!next) continue;
      const hit = resolveEnumInTypeEnv(next, name, visited);
      if (hit) return hit;
    }
    return undefined;
  };

  /** Parse a discriminated union of object-literal/interface branches, e.g.
   *  `{ ok: true; value: T } | { ok: false; error: E }` or `{ kind: "a"; x: number } | { kind: "b" }`. */
  const tryParseTaggedUnion = (
    branches: readonly ts.TypeNode[],
    what: string,
    at: ts.Node,
    resolving: Set<string>,
    typeEnv: ModuleTypeEnv,
  ): TaggedUnionLeanType | undefined => {
    if (branches.length < 2) return undefined;
    const extractMembers = (
      n: ts.TypeNode,
      seen: Set<string>,
    ): { members: readonly ts.TypeElement[]; env: ModuleTypeEnv } | undefined => {
      if (ts.isParenthesizedTypeNode(n)) return extractMembers(n.type, seen);
      if (ts.isTypeLiteralNode(n)) return { members: n.members, env: typeEnv };
      if (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) && !n.typeArguments?.length) {
        const refName = n.typeName.text;
        if (seen.has(refName)) return undefined;
        const nextSeen = new Set([...seen, refName]);
        const iface = typeEnv.interfaces.get(refName) ?? interfaces.get(refName);
        if (iface && !iface.typeParameters?.length) return { members: iface.members, env: typeEnv };
        const alias = typeEnv.typeAliases.get(refName) ?? typeAliases.get(refName);
        if (alias) return extractMembers(alias, nextSeen);
      }
      return undefined;
    };

    const branchInfos = branches.map((b) => extractMembers(b, resolving));
    if (branchInfos.some((bi) => bi === undefined)) return undefined;

    type LiteralTag = { tagType: "Bool" | "String"; tagKey: string; tagCode: string };
    const getPropName = (m: ts.PropertySignature): string | undefined =>
      ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
    const getLiteralTag = (t: ts.TypeNode | undefined, envForTag: ModuleTypeEnv): LiteralTag | undefined => {
      if (!t) return undefined;
      if (ts.isParenthesizedTypeNode(t)) return getLiteralTag(t.type, envForTag);
      if (ts.isTypeReferenceNode(t) && ts.isQualifiedName(t.typeName) && ts.isIdentifier(t.typeName.left)) {
        const enumInfo = resolveEnumInTypeEnv(envForTag, t.typeName.left.text);
        if (enumInfo?.kind === "string") {
          const val = enumInfo.members.get(t.typeName.right.text);
          if (val !== undefined) {
            return { tagType: "String", tagKey: val, tagCode: JSON.stringify(val) };
          }
        }
      }
      if (!ts.isLiteralTypeNode(t)) return undefined;
      if (t.literal.kind === ts.SyntaxKind.TrueKeyword) return { tagType: "Bool", tagKey: "true", tagCode: "true" };
      if (t.literal.kind === ts.SyntaxKind.FalseKeyword) return { tagType: "Bool", tagKey: "false", tagCode: "false" };
      if (ts.isStringLiteral(t.literal)) {
        return { tagType: "String", tagKey: t.literal.text, tagCode: JSON.stringify(t.literal.text) };
      }
      return undefined;
    };

    // Collect candidate discriminant property names from the first branch.
    const firstMembers = branchInfos[0]!.members;
    let chosenTagField: string | undefined;
    let chosenTagType: "Bool" | "String" | undefined;
    let chosenTags: LiteralTag[] | undefined;

    for (const m of firstMembers) {
      if (!ts.isPropertySignature(m) || m.questionToken) continue;
      const pname = getPropName(m);
      if (!pname) continue;
      const firstTag = getLiteralTag(m.type, branchInfos[0]!.env);
      if (!firstTag) continue;
      const tags: LiteralTag[] = [firstTag];
      const seenKeys = new Set<string>([firstTag.tagKey]);
      let ok = true;
      for (let i = 1; i < branchInfos.length; i++) {
        const matchProp = branchInfos[i]!.members.find(
          (bm) => ts.isPropertySignature(bm) && !bm.questionToken && getPropName(bm) === pname,
        ) as ts.PropertySignature | undefined;
        if (!matchProp) { ok = false; break; }
        const tag = getLiteralTag(matchProp.type, branchInfos[i]!.env);
        if (!tag || tag.tagType !== firstTag.tagType || seenKeys.has(tag.tagKey)) {
          ok = false;
          break;
        }
        seenKeys.add(tag.tagKey);
        tags.push(tag);
      }
      if (!ok) continue;
      if (firstTag.tagType === "Bool" && tags.length !== 2) continue;
      chosenTagField = pname;
      chosenTagType = firstTag.tagType;
      chosenTags = tags;
      break;
    }
    if (!chosenTagField || !chosenTagType || !chosenTags) return undefined;

    const parsedBranches: TaggedBranch[] = [];
    for (let i = 0; i < branchInfos.length; i++) {
      const bi = branchInfos[i]!;
      const tag = chosenTags[i]!;
      const restMembers = bi.members.filter(
        (m) => !(ts.isPropertySignature(m) && getPropName(m) === chosenTagField),
      );
      const payload = restMembers.length === 0
        ? recordType([])
        : parseRecordMembers(restMembers, `${what} (${chosenTagField}=${tag.tagKey})`, at, resolving, bi.env);
      parsedBranches.push({ tagKey: tag.tagKey, tagCode: tag.tagCode, payload });
    }
    return taggedUnionType(chosenTagField, chosenTagType, parsedBranches);
  };

  const unwrapConstArrayInit = (init: ts.Expression | undefined): ts.ArrayLiteralExpression | undefined => {
    let cur = init;
    while (
      cur &&
      (ts.isParenthesizedExpression(cur) ||
        ts.isAsExpression(cur) ||
        ts.isTypeAssertionExpression(cur) ||
        ts.isSatisfiesExpression(cur) ||
        ts.isNonNullExpression(cur))
    ) {
      cur = cur.expression;
    }
    return cur && ts.isArrayLiteralExpression(cur) ? cur : undefined;
  };

  const unwrapConstObjectInit = (e: ts.Expression | undefined): ts.ObjectLiteralExpression | undefined => {
    let cur = e;
    while (cur) {
      if (
        ts.isParenthesizedExpression(cur) ||
        ts.isAsExpression(cur) ||
        ts.isTypeAssertionExpression(cur) ||
        ts.isSatisfiesExpression(cur) ||
        ts.isNonNullExpression(cur)
      ) {
        cur = cur.expression;
        continue;
      }
      if (
        ts.isCallExpression(cur) &&
        ts.isPropertyAccessExpression(cur.expression) &&
        ts.isIdentifier(cur.expression.expression) &&
        cur.expression.expression.text === "Object" &&
        cur.expression.name.text === "freeze" &&
        cur.arguments.length === 1
      ) {
        cur = cur.arguments[0];
        continue;
      }
      break;
    }
    return cur && ts.isObjectLiteralExpression(cur) ? cur : undefined;
  };

  const resolveTypeQueryObjectKeys = (
    qName: string,
    typeEnv: ModuleTypeEnv,
  ): string[] | undefined => {
    let obj: ts.ObjectLiteralExpression | undefined;
    if (typeEnv === rootTypeEnv) {
      const gd = currentMod.globalDecls.get(qName) ?? globalDeclMap.get(qName);
      if (gd) obj = unwrapConstObjectInit(gd.init);
    }
    if (!obj) {
      const found = resolveConstInitCrossFile(typeEnv, qName, typeLoader);
      if (found) obj = unwrapConstObjectInit(found.init);
    }
    if (!obj || obj.properties.length === 0) return undefined;
    const keys: string[] = [];
    for (const p of obj.properties) {
      if (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) {
        if (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name) || ts.isNoSubstitutionTemplateLiteral(p.name)) {
          keys.push(p.name.text);
        } else {
          return undefined;
        }
      } else {
        return undefined;
      }
    }
    return keys.length > 0 ? keys : undefined;
  };

  const resolveTypeQueryArrayInit = (
    qName: string,
    typeEnv: ModuleTypeEnv,
  ): ts.ArrayLiteralExpression | undefined => {
    if (typeEnv === rootTypeEnv) {
      const gd = currentMod.globalDecls.get(qName) ?? globalDeclMap.get(qName);
      if (gd) {
        const arr = unwrapConstArrayInit(gd.init);
        if (arr) return arr;
      }
    }
    const found = resolveConstInitCrossFile(typeEnv, qName, typeLoader);
    return found ? unwrapConstArrayInit(found.init) : undefined;
  };

  const typeofTagOf = (t: LeanType): TypeofTag | undefined => {
    if (t === "String") return "string";
    if (t === "Int") return "number";
    if (t === "Bool") return "boolean";
    if (
      isRecordType(t) ||
      isListType(t) ||
      isProdType(t) ||
      isTaggedUnionType(t) ||
      t === "TsError" ||
      t === "TsRegExpMatch" ||
      (isOpaqueType(t) && typeofObjectOpaqueTypes.has(t.name))
    ) {
      return "object";
    }
    return undefined;
  };

  const tryParseTypeofUnion = (
    branches: readonly ts.TypeNode[],
    what: string,
    at: ts.Node,
    resolving: Set<string>,
    typeEnv: ModuleTypeEnv,
  ): TypeofUnionLeanType | undefined => {
    if (branches.length < 2) return undefined;
    const byTag = new Map<TypeofTag, LeanType>();
    const parsed: TypeofBranch[] = [];
    const objectNodes: ts.TypeNode[] = [];
    const objectTypes: LeanType[] = [];
    for (const m of branches) {
      let mt: LeanType | undefined;
      try {
        mt = annotationType(m, `${what} union member`, at, resolving, typeEnv);
      } catch {
        return undefined;
      }
      if (!mt) return undefined;
      const tag = typeofTagOf(mt);
      if (!tag) return undefined;
      if (tag === "object") {
        objectNodes.push(m);
        objectTypes.push(mt);
        continue;
      }
      const existing = byTag.get(tag);
      if (existing !== undefined) {
        // Soundly collapse duplicate primitive branches of the same typeof tag
        // (e.g. `true | false | "same-origin"` or `boolean | "a" | "b"` -> `Bool ⊕ String`).
        if (sameLeanType(existing, mt)) continue;
        return undefined;
      }
      byTag.set(tag, mt);
      parsed.push({ tag, type: mt });
    }
    if (objectTypes.length === 1) {
      parsed.push({ tag: "object", type: objectTypes[0]! });
    } else if (objectTypes.length >= 2) {
      // Combine multiple object branches ONLY if they form a sound discriminated union.
      const tagged = tryParseTaggedUnion(objectNodes, what, at, resolving, typeEnv);
      if (!tagged) return undefined;
      parsed.push({ tag: "object", type: tagged });
    }
    if (parsed.length < 2) return undefined;
    return typeofUnionType(parsed);
  };

  const isNullishTypeNode = (n: ts.TypeNode): boolean =>
    n.kind === ts.SyntaxKind.NullKeyword ||
    n.kind === ts.SyntaxKind.UndefinedKeyword ||
    (ts.isLiteralTypeNode(n) && n.literal.kind === ts.SyntaxKind.NullKeyword);

  const isPhantomBrandType = (n: ts.TypeNode): boolean =>
    ts.isTypeLiteralNode(n) &&
    n.members.every((m) => ts.isPropertySignature(m) && ts.isComputedPropertyName(m.name));

  const isExternalDeclEnv = (env: ModuleTypeEnv): boolean =>
    /(?:^|[\\/])node_modules(?:[\\/]|$)/.test(env.sf.fileName);
  const isSimplePrimitiveOrWrapperAlias = (n: ts.TypeNode): boolean => {
    let cur = n;
    while (ts.isParenthesizedTypeNode(cur)) cur = cur.type;
    if (
      cur.kind === ts.SyntaxKind.StringKeyword ||
      cur.kind === ts.SyntaxKind.NumberKeyword ||
      cur.kind === ts.SyntaxKind.BigIntKeyword ||
      cur.kind === ts.SyntaxKind.BooleanKeyword ||
      cur.kind === ts.SyntaxKind.VoidKeyword ||
      ts.isLiteralTypeNode(cur) ||
      ts.isArrayTypeNode(cur)
    ) {
      return true;
    }
    if (ts.isUnionTypeNode(cur)) {
      const isPrimOrLit = (m: ts.TypeNode): boolean => {
        let u = m;
        while (ts.isParenthesizedTypeNode(u)) u = u.type;
        return (
          u.kind === ts.SyntaxKind.StringKeyword ||
          u.kind === ts.SyntaxKind.NumberKeyword ||
          u.kind === ts.SyntaxKind.BigIntKeyword ||
          u.kind === ts.SyntaxKind.BooleanKeyword ||
          ts.isLiteralTypeNode(u)
        );
      };
      if (cur.types.every((m) => isPrimOrLit(m) || isNullishTypeNode(m))) return true;
      const nonNullish = cur.types.filter((m) => !isNullishTypeNode(m));
      if (nonNullish.length === 1) return true;
      return nonNullish.some((m) => isPrimOrLit(m) || ts.isArrayTypeNode(m));
    }
    if (ts.isTypeReferenceNode(cur) && ts.isIdentifier(cur.typeName)) {
      const rn = cur.typeName.text;
      return rn === "Readonly" || rn === "Array" || rn === "ReadonlyArray" || rn === "NonNullable";
    }
    return false;
  };
  const OPAQUE_OBJECT_HOST_TYPES = new Set([
    "HTMLElement", "HTMLVideoElement", "HTMLCanvasElement", "HTMLInputElement", "HTMLButtonElement",
    "HTMLSelectElement", "HTMLDialogElement", "HTMLDivElement", "HTMLSpanElement", "HTMLProgressElement",
    "HTMLAnchorElement", "HTMLImageElement", "HTMLFormElement", "HTMLLabelElement", "HTMLUListElement",
    "HTMLLIElement", "HTMLParagraphElement", "HTMLTextAreaElement", "Element", "Node", "NodeList",
    "Document", "Window", "EventTarget", "Event", "KeyboardEvent", "MouseEvent", "PointerEvent",
    "FocusEvent", "DragEvent", "WheelEvent", "EventListener", "MediaQueryList", "AbortSignal",
    "AbortController", "Error", "DOMException", "Uint8Array", "ArrayBuffer", "Buffer", "RegExp",
    "Date", "URL", "CanvasRenderingContext2D", "ImageBitmap", "Blob", "File", "MediaStream",
    "ResizeObserver", "MutationObserver", "Map", "ReadonlyMap", "WeakMap", "WeakSet",
  ]);
  /** Callable host types that are truthy non-primitives (`objectOpaqueTypes`) but have `typeof === "function"`. */
  const CALLABLE_HOST_TYPES = new Set(["EventListener"]);
  const OPAQUE_UTILITY_TYPES = new Set(["ReturnType", "Parameters", "Awaited", "InstanceType"]);
  const isOpaqueObjectHostType = (name: string): boolean =>
    OPAQUE_OBJECT_HOST_TYPES.has(name) || /^HTML[A-Z]\w*Element$/.test(name) || /^SVG[A-Z]\w*Element$/.test(name);
  const isTypeofObjectHostType = (name: string): boolean =>
    isOpaqueObjectHostType(name) && !CALLABLE_HOST_TYPES.has(name);
  const isOpaqueHostType = (name: string): boolean =>
    isOpaqueObjectHostType(name) || OPAQUE_UTILITY_TYPES.has(name) || name.startsWith("NodeJS.");
  const PRIMITIVE_PROTO_MEMBERS = new Set(["length", "toString", "valueOf", "toLocaleString"]);
  const isNonPrimitiveInterface = (iface: ts.InterfaceDeclaration): boolean =>
    iface.members.some((m) => {
      if (ts.isIndexSignatureDeclaration(m)) return true;
      if ((ts.isPropertySignature(m) || ts.isMethodSignature(m)) && m.name) {
        const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
        return mName !== undefined && !PRIMITIVE_PROTO_MEMBERS.has(mName);
      }
      return false;
    });
  /** Strictly narrower than `isNonPrimitiveInterface`: requires NO call/construct signatures,
   *  NO `extends Function`, and at least one REQUIRED non-primitive-prototype property/method
   *  so primitives and callables cannot satisfy the interface. */
  const isStrictObjectInterface = (iface: ts.InterfaceDeclaration): boolean => {
    if (iface.members.some((m) => ts.isCallSignatureDeclaration(m) || ts.isConstructSignatureDeclaration(m))) {
      return false;
    }
    if (
      iface.heritageClauses?.some((hc) =>
        hc.types.some((t) => ts.isIdentifier(t.expression) && t.expression.text === "Function"),
      )
    ) {
      return false;
    }
    return iface.members.some((m) => {
      if ((ts.isPropertySignature(m) || ts.isMethodSignature(m)) && !m.questionToken && m.name) {
        const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
        return mName !== undefined && !PRIMITIVE_PROTO_MEMBERS.has(mName);
      }
      return false;
    });
  };

  const OPEN_RECORD_REST_FIELD = "__opaque_rest";
  const isOpenRecordType = (t: LeanType): boolean =>
    isRecordType(t) && t.fields.some((f) => f.name === OPEN_RECORD_REST_FIELD);
  const opaqueTypeAst = new Map<string, { node: ts.TypeNode; env: ModuleTypeEnv }>();
  const registerOpaqueAst = (opaqueName: string, node: ts.TypeNode, env: ModuleTypeEnv): void => {
    if (!opaqueTypeAst.has(opaqueName)) opaqueTypeAst.set(opaqueName, { node, env });
  };
  const isDeclareEnumDecl = (decl: ts.EnumDeclaration, env: ModuleTypeEnv): boolean =>
    /\.d\.[cm]?ts$/i.test(env.sf.fileName) ||
    Boolean(ts.canHaveModifiers(decl) && ts.getModifiers(decl)?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword));
  const resolveEnumMemberValue = (
    decl: ts.EnumDeclaration,
    memberName: string,
  ): { kind: "string"; value: string } | { kind: "int"; value: number } | undefined => {
    let nextAutoNum: number | undefined = 0;
    for (const m of decl.members) {
      const mName =
        ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) || ts.isNoSubstitutionTemplateLiteral(m.name)
          ? m.name.text
          : undefined;
      let val: { kind: "string"; value: string } | { kind: "int"; value: number } | undefined;
      if (!m.initializer) {
        if (nextAutoNum !== undefined) {
          val = { kind: "int", value: nextAutoNum };
          nextAutoNum += 1;
        }
      } else {
        let init = m.initializer;
        while (ts.isParenthesizedExpression(init)) init = init.expression;
        if (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) {
          val = { kind: "string", value: init.text };
          nextAutoNum = undefined;
        } else if (ts.isNumericLiteral(init)) {
          const n = Number(init.text);
          if (Number.isInteger(n)) {
            val = { kind: "int", value: n };
            nextAutoNum = n + 1;
          } else {
            nextAutoNum = undefined;
          }
        } else if (
          ts.isPrefixUnaryExpression(init) &&
          (init.operator === ts.SyntaxKind.MinusToken || init.operator === ts.SyntaxKind.PlusToken) &&
          ts.isNumericLiteral(init.operand)
        ) {
          const n = Number(init.operand.text) * (init.operator === ts.SyntaxKind.MinusToken ? -1 : 1);
          if (Number.isInteger(n)) {
            val = { kind: "int", value: n };
            nextAutoNum = n + 1;
          } else {
            nextAutoNum = undefined;
          }
        } else {
          nextAutoNum = undefined;
        }
      }
      if (mName === memberName) return val;
    }
    return undefined;
  };
  const enumHomogeneousType = (decl: ts.EnumDeclaration): "String" | "Int" | undefined => {
    if (decl.members.length === 0) return undefined;
    let kind: "string" | "int" | undefined;
    let nextAutoNum: number | undefined = 0;
    for (const m of decl.members) {
      let curKind: "string" | "int" | undefined;
      if (!m.initializer) {
        if (nextAutoNum !== undefined) {
          curKind = "int";
          nextAutoNum += 1;
        }
      } else {
        let init = m.initializer;
        while (ts.isParenthesizedExpression(init)) init = init.expression;
        if (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) {
          curKind = "string";
          nextAutoNum = undefined;
        } else if (ts.isNumericLiteral(init)) {
          const n = Number(init.text);
          if (Number.isInteger(n)) {
            curKind = "int";
            nextAutoNum = n + 1;
          } else {
            nextAutoNum = undefined;
          }
        } else if (
          ts.isPrefixUnaryExpression(init) &&
          (init.operator === ts.SyntaxKind.MinusToken || init.operator === ts.SyntaxKind.PlusToken) &&
          ts.isNumericLiteral(init.operand)
        ) {
          const n = Number(init.operand.text) * (init.operator === ts.SyntaxKind.MinusToken ? -1 : 1);
          if (Number.isInteger(n)) {
            curKind = "int";
            nextAutoNum = n + 1;
          } else {
            nextAutoNum = undefined;
          }
        } else {
          nextAutoNum = undefined;
        }
      }
      if (!curKind) return undefined;
      if (kind === undefined) kind = curKind;
      else if (kind !== curKind) return undefined;
    }
    return kind === "string" ? "String" : kind === "int" ? "Int" : undefined;
  };

  type CrossFileTypeHit =
    | { env: ModuleTypeEnv; declName: string; kind: "alias"; node: ts.TypeNode }
    | { env: ModuleTypeEnv; declName: string; kind: "genericAlias"; node: ts.TypeAliasDeclaration }
    | { env: ModuleTypeEnv; declName: string; kind: "interface"; node: ts.InterfaceDeclaration }
    | { env: ModuleTypeEnv; declName: string; kind: "genericInterface"; node: ts.InterfaceDeclaration }
    | { env: ModuleTypeEnv; declName: string; kind: "class"; node: ts.ClassDeclaration }
    | { env: ModuleTypeEnv; declName: string; kind: "enum"; node: ts.EnumDeclaration }
    | { env: ModuleTypeEnv; declName: string; kind: "namespace"; nsEnv: ModuleTypeEnv };

  const resolveCrossFileTypeDecl = (
    ext: ModuleTypeEnv,
    exportedName: string,
    visited: Set<string>,
  ): CrossFileTypeHit | undefined => {
    const key = `${ext.sf.fileName}:${exportedName}`;
    if (visited.has(key)) return undefined;
    visited.add(key);
    if (ext.typeAliases.has(exportedName)) {
      const canonical = ext.localExports.get(exportedName) ?? exportedName;
      return { env: ext, declName: canonical, kind: "alias", node: ext.typeAliases.get(exportedName)! };
    }
    if (ext.genericTypeAliases.has(exportedName)) {
      const ga = ext.genericTypeAliases.get(exportedName)!;
      return { env: ext, declName: ga.name.text, kind: "genericAlias", node: ga };
    }
    if (ext.interfaces.has(exportedName)) {
      const iface = ext.interfaces.get(exportedName)!;
      return { env: ext, declName: iface.name.text, kind: "interface", node: iface };
    }
    if (ext.genericInterfaces.has(exportedName)) {
      const gi = ext.genericInterfaces.get(exportedName)!;
      return { env: ext, declName: gi.name.text, kind: "genericInterface", node: gi };
    }
    if (ext.classes.has(exportedName)) {
      const cls = ext.classes.get(exportedName)!;
      return { env: ext, declName: cls.name?.text ?? exportedName, kind: "class", node: cls };
    }
    if (ext.enums.has(exportedName)) {
      const en = ext.enums.get(exportedName)!;
      return { env: ext, declName: en.name.text, kind: "enum", node: en };
    }
    const nsReexp = ext.namespaceReexports.get(exportedName);
    if (nsReexp) {
      const nsEnv = typeLoader.loadModule(ext.dir, nsReexp);
      if (nsEnv) return { env: ext, declName: exportedName, kind: "namespace", nsEnv };
    }
    const localAlias = ext.localExports.get(exportedName);
    if (localAlias) {
      const impAlias = ext.importedFrom.get(localAlias);
      if (impAlias) {
        const next = typeLoader.loadModule(ext.dir, impAlias.spec);
        if (next) return resolveCrossFileTypeDecl(next, impAlias.exportedName, visited);
      }
      if (localAlias !== exportedName) {
        const hit = resolveCrossFileTypeDecl(ext, localAlias, visited);
        if (hit) return hit;
      }
    }
    const reexp = ext.reexports.get(exportedName) ?? ext.importedFrom.get(exportedName);
    if (reexp) {
      const next = typeLoader.loadModule(ext.dir, reexp.spec);
      if (next) return resolveCrossFileTypeDecl(next, reexp.exportedName, visited);
    }
    for (const spec of ext.starReexports) {
      const next = typeLoader.loadModule(ext.dir, spec);
      if (!next) continue;
      const hit = resolveCrossFileTypeDecl(next, exportedName, visited);
      if (hit) return hit;
    }
    return undefined;
  };

  /** Resolve a qualified type reference `NS.Member` (or `Enum.Member`) across local
   *  imports, `import * as NS`, and `export * as NS` namespace re-exports. */
  const resolveQualifiedTypeDecl = (
    typeName: ts.QualifiedName,
    typeEnv: ModuleTypeEnv,
  ): { hit: CrossFileTypeHit; memberName: string } | { enumDecl: ts.EnumDeclaration; enumEnv: ModuleTypeEnv; memberName: string } | undefined => {
    if (!ts.isIdentifier(typeName.left)) return undefined;
    const nsName = typeName.left.text;
    const memberName = typeName.right.text;
    const localEnum = typeEnv.enums.get(nsName);
    if (localEnum && isDeclareEnumDecl(localEnum, typeEnv)) {
      return { enumDecl: localEnum, enumEnv: typeEnv, memberName };
    }
    const nsImpSpec = typeEnv.namespaceImports.get(nsName);
    if (nsImpSpec) {
      const nsEnv = typeLoader.loadModule(typeEnv.dir, nsImpSpec);
      if (nsEnv) {
        const hit = resolveCrossFileTypeDecl(nsEnv, memberName, new Set());
        if (hit) return { hit, memberName };
      }
    }
    const imp = typeEnv.importedFrom.get(nsName);
    if (imp) {
      const ext = typeLoader.loadModule(typeEnv.dir, imp.spec);
      if (ext) {
        const nsHit = resolveCrossFileTypeDecl(ext, imp.exportedName, new Set());
        if (nsHit?.kind === "namespace") {
          const hit = resolveCrossFileTypeDecl(nsHit.nsEnv, memberName, new Set());
          if (hit) return { hit, memberName };
        }
        if (nsHit?.kind === "enum" && isDeclareEnumDecl(nsHit.node, nsHit.env)) {
          return { enumDecl: nsHit.node, enumEnv: nsHit.env, memberName };
        }
      }
    }
    return undefined;
  };

  const resolveTypeByName = (
    refName: string,
    typeArguments: ts.NodeArray<ts.TypeNode> | undefined,
    what: string,
    at: ts.Node,
    resolving: Set<string>,
    typeEnv: ModuleTypeEnv,
  ): LeanType | undefined => {
    if (!typeArguments?.length && currentTypeParams.has(refName)) {
      return currentTypeParams.get(refName)!;
    }
    if ((refName === "Array" || refName === "ReadonlyArray" || refName === "Iterable") && typeArguments?.length === 1) {
      const el = annotationType(typeArguments[0], `${what} collection element`, at, resolving, typeEnv);
      if (el === undefined) return fail(at, `${what} collection element needs a type`);
      return listType(el);
    }
    if ((refName === "Set" || refName === "ReadonlySet") && typeArguments?.length === 1) {
      const el = annotationType(typeArguments[0], `${what} Set element`, at, resolving, typeEnv);
      if (el === undefined) return fail(at, `${what} Set element needs a type`);
      if (el !== "String" && el !== "Bool") {
        return fail(
          at,
          `Set/ReadonlySet type annotation only supports string or boolean elements (got ${leanTypeCode(el)}; dynamic number Sets diverge on NaN under SameValueZero)`,
        );
      }
      return jsSetType(el);
    }
    if (refName === "Readonly" && typeArguments?.length === 1) {
      return annotationType(typeArguments[0], what, at, resolving, typeEnv);
    }
    if (refName === "Required" && typeArguments?.length === 1) {
      const inner = annotationType(typeArguments[0], `${what} Required inner`, at, resolving, typeEnv);
      if (inner && isRecordType(inner)) {
        return recordType(
          inner.fields.map((f) => {
            if (isNullishType(f.type)) {
              return { name: f.name, type: optionType(f.type.elem), nullability: "null" };
            }
            if (isOptionType(f.type)) {
              if (f.nullability === "null") return f;
              return { name: f.name, type: f.type.elem };
            }
            return f;
          }),
        );
      }
      return inner;
    }
    if (refName === "RegExpMatchArray" && !typeArguments?.length) {
      return "TsRegExpMatch";
    }
    if (refName === "NonNullable" && typeArguments?.length === 1) {
      const inner = annotationType(typeArguments[0], `${what} NonNullable inner`, at, resolving, typeEnv);
      if (inner && isOptionType(inner)) return inner.elem;
      if (inner && isNullishType(inner)) return inner.elem;
      return inner;
    }
    if (refName === "Exclude" && typeArguments?.length === 2) {
      const base = annotationType(typeArguments[0], `${what} Exclude base`, at, resolving, typeEnv);
      if (
        base === "String" ||
        base === "Int" ||
        base === "Bool" ||
        (base !== undefined && isOpaqueType(base) && !isNullishLitType(base) && !isJsNumType(base))
      ) {
        return base;
      }
    }
    if (refName === "Extract" && typeArguments?.length === 2) {
      const base = annotationType(typeArguments[0], `${what} Extract base`, at, resolving, typeEnv);
      const keep = annotationType(typeArguments[1], `${what} Extract filter`, at, resolving, typeEnv);
      if (base && keep && sameLeanType(base, keep) && (base === "String" || base === "Int" || base === "Bool")) {
        return base;
      }
    }
    if ((refName === "Pick" || refName === "Omit") && typeArguments?.length === 2) {
      const keys = extractStringKeys(typeArguments[1]!);
      if (keys && keys.length > 0) {
        const keySet = new Set(keys);
        const targetNode = typeArguments[0]!;
        if (refName === "Pick" && ts.isTypeReferenceNode(targetNode) && ts.isIdentifier(targetNode.typeName)) {
          const foundCls = resolveNamedClass(targetNode.typeName.text, typeEnv);
          if (foundCls && !foundCls.cls.typeParameters?.length) {
            return parseClassPickedMembers(foundCls.cls, keySet, what, at, resolving, foundCls.env);
          }
        }
        const base = annotationType(targetNode, `${what} ${refName} base`, at, resolving, typeEnv);
        if (base && isRecordType(base)) {
          const kept = base.fields.filter((f) => (refName === "Pick" ? keySet.has(f.name) : !keySet.has(f.name)));
          if (kept.length > 0) return recordType(kept);
        }
        if (base && typeof base !== "string" && base.kind === "opaque") {
          return base;
        }
      }
    }
    if (refName === "Record" && typeArguments?.length === 2) {
      const k = annotationType(typeArguments[0], `${what} Record key`, at, resolving, typeEnv);
      const v = annotationType(typeArguments[1], `${what} Record value`, at, resolving, typeEnv);
      if (k !== "String" && k !== "Int") return fail(at, `${what} Record key must be string or number`);
      if (v === undefined) return fail(at, `${what} Record value needs a type`);
      const cod = isOpaqueType(v) && (v.name === "any" || v.name === "unknown") ? optionType(v) : v;
      return funType(k, cod);
    }
    if (refName === "Partial" && typeArguments?.length === 1) {
      const inner = annotationType(typeArguments[0], `${what} Partial inner`, at, resolving, typeEnv);
      if (inner && isFunType(inner)) {
        return funType(inner.dom, isOptionType(inner.cod) ? inner.cod : optionType(inner.cod));
      }
      if (inner && isRecordType(inner)) {
        return recordType(
          inner.fields.map((f) => {
            if (f.name === OPEN_RECORD_REST_FIELD && isOpaqueType(f.type)) {
              return { name: f.name, type: opaqueType(`Partial_${f.type.name}`) };
            }
            if (f.type === "TsErr" || (isOpaqueType(f.type) && (f.type.name === "any" || f.type.name === "unknown"))) {
              return f;
            }
            if (isNullishType(f.type)) return f;
            if (isOptionType(f.type)) {
              if (f.nullability === "null") return { name: f.name, type: nullishType(f.type.elem) };
              return { name: f.name, type: f.type, nullability: "undef" };
            }
            return { name: f.name, type: optionType(f.type), nullability: "undef" };
          }),
        );
      }
      return fail(at, `${what} Partial<T> is only supported on Record<K, V> or object/interface types`);
    }
    if (refName === "Promise" && typeArguments?.length === 1) {
      const el = annotationType(typeArguments[0], `${what} Promise element`, at, resolving, typeEnv);
      if (el === undefined) return fail(at, `${what} Promise element needs a type`);
      return asyncType(el);
    }
    if (refName === "ReturnType" && typeArguments?.length === 1) {
      const ret = resolveReturnTypeNode(typeArguments[0]!, typeEnv, typeLoader);
      if (ret) {
        const retPos = at.pos >= 0 ? String(at.pos) : "synth";
        const retKey = `ReturnType:${typeEnv.sf.fileName}:${retPos}`;
        if (resolving.has(retKey)) {
          return fail(at, `recursive ReturnType '${at.getText(typeEnv.sf)}' is not supported`);
        }
        const next = new Set(resolving);
        next.add(retKey);
        return evalWithTypeArgSubst(ret.node, ret.env, ret.subst, what, at, next);
      }
    }
    if (!typeArguments?.length) {
      if (refName.includes(".")) {
        const parts = refName.split(".");
        if (parts.length === 2) {
          const enumInfo = resolveEnumInTypeEnv(typeEnv, parts[0]!);
          if (enumInfo && enumInfo.members.has(parts[1]!)) {
            return enumInfo.kind === "string" ? "String" : "Int";
          }
        }
      } else {
        const enumInfo = resolveEnumInTypeEnv(typeEnv, refName);
        if (enumInfo) {
          return enumInfo.kind === "string" ? "String" : "Int";
        }
      }
    }
    const localAliases = typeEnv === rootTypeEnv ? typeAliases : typeEnv.typeAliases;
    const localIfaces = typeEnv === rootTypeEnv ? interfaces : typeEnv.interfaces;
    const resKey = `${typeEnv.sf.fileName}:${refName}`;
    if (isExternalDeclEnv(typeEnv)) {
      if (!typeArguments?.length && localAliases.has(refName)) {
        const alNode = localAliases.get(refName)!;
        if (isSimplePrimitiveOrWrapperAlias(alNode) && !resolving.has(resKey)) {
          const next = new Set(resolving);
          next.add(resKey);
          try { return annotationType(alNode, what, at, next, typeEnv); } catch { /* fallback to opaque */ }
        }
        const clean = refName.replace(/[^A-Za-z0-9_]/g, "_");
        registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(refName), typeEnv);
        return opaqueType(clean);
      }
      if (!typeArguments?.length && localIfaces.has(refName)) {
        const clean = refName.replace(/[^A-Za-z0-9_]/g, "_");
        const iface = localIfaces.get(refName)!;
        if (isNonPrimitiveInterface(iface)) objectOpaqueTypes.add(clean);
        if (isStrictObjectInterface(iface)) typeofObjectOpaqueTypes.add(clean);
        registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(refName), typeEnv);
        return opaqueType(clean);
      }
      if (typeEnv.genericInterfaces.has(refName) || typeEnv.genericTypeAliases.has(refName)) {
        const clean = refName.replace(/[^A-Za-z0-9_]/g, "_");
        const gi = typeEnv.genericInterfaces.get(refName);
        if (gi && isNonPrimitiveInterface(gi)) objectOpaqueTypes.add(clean);
        if (ts.isTypeReferenceNode(at)) registerOpaqueAst(clean, at, typeEnv);
        return opaqueType(clean);
      }
    }
    const isDeclEnv = typeEnv !== rootTypeEnv && /\.d\.[cm]?ts$/i.test(typeEnv.sf.fileName);
    if (localAliases.has(refName)) {
      if (resolving.has(resKey)) return fail(at, `recursive type alias '${refName}' is not supported`);
      const next = new Set(resolving);
      next.add(resKey);
      if (isDeclEnv) {
        try { return annotationType(localAliases.get(refName)!, what, at, next, typeEnv); } catch {
          const clean = refName.replace(/[^A-Za-z0-9_]/g, "_");
          registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(refName), typeEnv);
          return opaqueType(clean);
        }
      }
      return annotationType(localAliases.get(refName)!, what, at, next, typeEnv);
    }
    if (localIfaces.has(refName)) {
      if (resolving.has(resKey)) return fail(at, `recursive interface '${refName}' is not supported`);
      const next = new Set(resolving);
      next.add(resKey);
      if (isDeclEnv) {
        try { return parseInterfaceDecl(localIfaces.get(refName)!, what, at, next, typeEnv); } catch {
          const clean = refName.replace(/[^A-Za-z0-9_]/g, "_");
          if (isNonPrimitiveInterface(localIfaces.get(refName)!)) objectOpaqueTypes.add(clean);
          registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(refName), typeEnv);
          return opaqueType(clean);
        }
      }
      return parseInterfaceDecl(localIfaces.get(refName)!, what, at, next, typeEnv);
    }
    const localEnum = typeEnv.enums.get(refName);
    if (localEnum && !typeArguments?.length && isDeclareEnumDecl(localEnum, typeEnv)) {
      const enumT = enumHomogeneousType(localEnum);
      if (enumT) return enumT;
    }
    const imp = typeEnv.importedFrom.get(refName);
    if (imp) {
      const ext = typeLoader.loadModule(typeEnv.dir, imp.spec);
      if (ext) {
        const hit = resolveCrossFileTypeDecl(ext, imp.exportedName, new Set());
        if (hit) {
          if (hit.kind === "enum" && !typeArguments?.length && isDeclareEnumDecl(hit.node, hit.env)) {
            const enumT = enumHomogeneousType(hit.node);
            if (enumT) return enumT;
          }
          const isExtNm = isExternalDeclEnv(hit.env);
          if (!typeArguments?.length) {
            const extKey = `${hit.env.sf.fileName}:${hit.declName}`;
            if (!resolving.has(extKey)) {
              const next = new Set(resolving);
              next.add(extKey);
              if (hit.kind === "alias" && (!isExtNm || isSimplePrimitiveOrWrapperAlias(hit.node))) {
                try { return annotationType(hit.node, what, at, next, hit.env); } catch { /* fallback to opaque */ }
              } else if (hit.kind === "interface" && !isExtNm) {
                try { return parseInterfaceDecl(hit.node, what, at, next, hit.env); } catch {
                  const clean = hit.declName.replace(/[^A-Za-z0-9_]/g, "_");
                  if (isNonPrimitiveInterface(hit.node)) objectOpaqueTypes.add(clean);
                  registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(hit.declName), hit.env);
                  return opaqueType(clean);
                }
              } else if (hit.kind === "interface" && isExtNm) {
                const clean = hit.declName.replace(/[^A-Za-z0-9_]/g, "_");
                if (isNonPrimitiveInterface(hit.node)) objectOpaqueTypes.add(clean);
                if (isStrictObjectInterface(hit.node)) typeofObjectOpaqueTypes.add(clean);
                registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(hit.declName), hit.env);
                return opaqueType(clean);
              } else if (hit.kind === "class") {
                const clean = hit.declName.replace(/[^A-Za-z0-9_]/g, "_");
                objectOpaqueTypes.add(clean);
                typeofObjectOpaqueTypes.add(clean);
                registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(hit.declName), hit.env);
                return opaqueType(clean);
              }
            }
          } else if (hit.kind === "genericInterface" || hit.kind === "genericAlias") {
            const clean = hit.declName.replace(/[^A-Za-z0-9_]/g, "_");
            if (hit.kind === "genericInterface" && isNonPrimitiveInterface(hit.node)) {
              objectOpaqueTypes.add(clean);
            }
            if (ts.isTypeReferenceNode(at)) registerOpaqueAst(clean, at, typeEnv);
            return opaqueType(clean);
          }
          const clean = hit.declName.replace(/[^A-Za-z0-9_]/g, "_");
          if (hit.kind === "alias" || hit.kind === "interface" || hit.kind === "class") {
            registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(hit.declName), hit.env);
          }
          return opaqueType(clean);
        }
      }
    }
    if (useExceptions && BUILTIN_ERROR_CTORS.has(refName) && !typeArguments?.length) {
      return "TsError";
    }
    if (useExceptions && !typeArguments?.length) {
      const errRes = resolveIdentInMod(currentMod, refName, at);
      if (errRes?.kind === "errorClass") return "TsError";
    }
    if (typeEnv === rootTypeEnv && skippedDecls.has(refName)) {
      return fail(at, `cannot use unsupported declaration '${refName}': ${skippedDecls.get(refName)}`);
    }
    if (typeImports.has(refName) || typeEnv.importedFrom.has(refName) || isOpaqueHostType(refName)) {
      const clean = refName.replace(/[^A-Za-z0-9_]/g, "_");
      if (isOpaqueObjectHostType(refName)) objectOpaqueTypes.add(clean);
      if (isTypeofObjectHostType(refName)) typeofObjectOpaqueTypes.add(clean);
      if (ts.isTypeReferenceNode(at)) registerOpaqueAst(clean, at, typeEnv);
      return opaqueType(clean);
    }
    if (preTypeEnv.classes.has(refName) || typeEnv.classes.has(refName)) {
      const clean = refName.replace(/[^A-Za-z0-9_]/g, "_");
      objectOpaqueTypes.add(clean);
      typeofObjectOpaqueTypes.add(clean);
      registerOpaqueAst(clean, ts.factory.createTypeReferenceNode(refName), typeEnv);
      return opaqueType(clean);
    }
    return undefined;
  };

  const evalWithTypeArgSubst = (
    node: ts.TypeNode,
    env: ModuleTypeEnv,
    subst: TypeArgSubst | undefined,
    what: string,
    at: ts.Node,
    resolving: Set<string>,
  ): LeanType | undefined => {
    const unwrapped = unwrapSubstTypeNode(node, env, subst);
    if (!unwrapped.subst || unwrapped.subst.size === 0) {
      return annotationType(unwrapped.node, what, at, resolving, unwrapped.env);
    }
    const referenced = new Set<string>();
    const scanRefs = (n: ts.Node): void => {
      if (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) && !n.typeArguments?.length) {
        if (unwrapped.subst!.has(n.typeName.text)) referenced.add(n.typeName.text);
      }
      ts.forEachChild(n, scanRefs);
    };
    scanRefs(unwrapped.node);
    if (referenced.size === 0) {
      return annotationType(unwrapped.node, what, at, resolving, unwrapped.env);
    }
    // Resolve every referenced type argument before updating `currentTypeParams`
    // so simultaneous substitutions like `<A, B>` -> `<B, A>` never clobber each other.
    const resolvedBindings = new Map<string, LeanType>();
    for (const tpName of referenced) {
      const entry = unwrapped.subst.get(tpName)!;
      const resolvedArg = evalWithTypeArgSubst(
        entry.node,
        entry.env,
        entry.subst,
        `${what} type argument '${tpName}'`,
        at,
        resolving,
      );
      if (!resolvedArg) return undefined;
      resolvedBindings.set(tpName, resolvedArg);
    }
    const saved = new Map<string, LeanType | undefined>();
    for (const [k, v] of resolvedBindings) {
      saved.set(k, currentTypeParams.get(k));
      currentTypeParams.set(k, v);
    }
    try {
      return annotationType(unwrapped.node, what, at, resolving, unwrapped.env);
    } finally {
      for (const [k, prev] of saved) {
        if (prev === undefined) currentTypeParams.delete(k);
        else currentTypeParams.set(k, prev);
      }
    }
  };

  /** Resolve a single property `fieldName` directly from a TypeScript type AST
   *  (handling `Required<T>`, `Readonly<T>`, `Partial<T>`, `NonNullable<T>`,
   *  `ReturnType<T>`, chained `T['a']['b']`, `TypeLiteralNode`, unions with a common property,
   *  intersections, qualified `NS.Type` references, generic interface type-arg
   *  substitution, and local/cross-file `interface` / `type` aliases) without
   *  failing on unrelated sibling fields. */
  const resolveIndexedPropertyTypeNode = (
    objNode: ts.TypeNode,
    fieldName: string,
    typeEnv: ModuleTypeEnv,
    resolving: Set<string>,
  ): { node: ts.TypeNode; optional: boolean; env: ModuleTypeEnv } | undefined => {
    const applySubst = (
      propNode: ts.TypeNode,
      propEnv: ModuleTypeEnv,
      subst?: TypeArgSubst,
    ): { node: ts.TypeNode; env: ModuleTypeEnv } => {
      const u = unwrapSubstTypeNode(propNode, propEnv, subst);
      return { node: u.node, env: u.env };
    };
    const unwrapArrayElem = (n: ts.TypeNode): ts.TypeNode | undefined => {
      let cur = n;
      while (ts.isParenthesizedTypeNode(cur)) cur = cur.type;
      if (ts.isTypeOperatorNode(cur) && cur.operator === ts.SyntaxKind.ReadonlyKeyword) cur = cur.type;
      if (ts.isArrayTypeNode(cur)) return cur.elementType;
      if (
        ts.isTypeReferenceNode(cur) &&
        ts.isIdentifier(cur.typeName) &&
        (cur.typeName.text === "Array" || cur.typeName.text === "ReadonlyArray") &&
        cur.typeArguments?.length === 1
      ) {
        return cur.typeArguments[0]!;
      }
      return undefined;
    };
    const typeAliasUnionSubsumes = (
      superNode: ts.TypeNode,
      superEnv: ModuleTypeEnv,
      subNode: ts.TypeNode,
      subEnv: ModuleTypeEnv,
    ): boolean => {
      const superText = superNode.getText(superEnv.sf).trim();
      const subText = subNode.getText(subEnv.sf).trim();
      if (superText === subText && superEnv === subEnv) return true;
      const superArr = unwrapArrayElem(superNode);
      const subArr = unwrapArrayElem(subNode);
      if (superArr && subArr) return typeAliasUnionSubsumes(superArr, superEnv, subArr, subEnv);
      if (ts.isTypeReferenceNode(superNode) && ts.isIdentifier(superNode.typeName) && !superNode.typeArguments?.length) {
        const alias = (superEnv === rootTypeEnv ? typeAliases : superEnv.typeAliases).get(superNode.typeName.text);
        if (alias && ts.isUnionTypeNode(alias)) {
          return alias.types.some((arm) => typeAliasUnionSubsumes(arm, superEnv, subNode, subEnv));
        }
      }
      return false;
    };
    const unwrapObj = (
      n: ts.TypeNode,
      env: ModuleTypeEnv,
      seen: Set<string>,
      mode: "normal" | "required" | "partial",
      subst?: TypeArgSubst,
    ): { node: ts.TypeNode; optional: boolean; env: ModuleTypeEnv } | undefined => {
      if (ts.isParenthesizedTypeNode(n)) return unwrapObj(n.type, env, seen, mode, subst);
      if (ts.isTypeOperatorNode(n) && n.operator === ts.SyntaxKind.ReadonlyKeyword) {
        return unwrapObj(n.type, env, seen, mode, subst);
      }
      if (ts.isUnionTypeNode(n)) {
        const hits: { node: ts.TypeNode; optional: boolean; env: ModuleTypeEnv }[] = [];
        for (const arm of n.types) {
          const h = unwrapObj(arm, env, seen, mode, subst);
          if (!h) return undefined;
          hits.push(h);
        }
        if (hits.length === 0) return undefined;
        const anyOpt = hits.some((h) => h.optional);
        // Check if one arm's property type subsumes all others (e.g. `ExportSpecifier[]` vs `ExportSpecifierWithIdentifierLocal[]`).
        for (const cand of hits) {
          if (hits.every((other) => typeAliasUnionSubsumes(cand.node, cand.env, other.node, other.env))) {
            return { node: cand.node, optional: anyOpt, env: cand.env };
          }
        }
        // Otherwise check if all arms resolve to the exact same LeanType (e.g. `AST_NODE_TYPES.<X>` -> `String`).
        try {
          const firstT = annotationType(hits[0]!.node, `union property '.${fieldName}'`, n, resolving, hits[0]!.env);
          if (
            firstT &&
            hits.slice(1).every((h) => {
              const t = annotationType(h.node, `union property '.${fieldName}'`, n, resolving, h.env);
              return t !== undefined && sameLeanType(firstT, t);
            })
          ) {
            return { node: hits[0]!.node, optional: anyOpt, env: hits[0]!.env };
          }
        } catch {
          return undefined;
        }
        return undefined;
      }
      if (ts.isIntersectionTypeNode(n)) {
        for (const arm of n.types) {
          const h = unwrapObj(arm, env, seen, mode, subst);
          if (h) return h;
        }
        return undefined;
      }
      if (ts.isTypeLiteralNode(n)) {
        for (const m of n.members) {
          if (ts.isPropertySignature(m) && m.type) {
            const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
            if (mName === fieldName) {
              const optional = mode === "required" ? false : mode === "partial" ? true : Boolean(m.questionToken);
              const subbed = applySubst(m.type, env, subst);
              return { node: subbed.node, optional, env: subbed.env };
            }
          }
        }
        return undefined;
      }
      if (ts.isIndexedAccessTypeNode(n) && ts.isLiteralTypeNode(n.indexType) && ts.isStringLiteral(n.indexType.literal)) {
        const inner = resolveIndexedPropertyTypeNode(n.objectType, n.indexType.literal.text, env, resolving);
        if (!inner) return undefined;
        return unwrapObj(inner.node, inner.env, seen, mode);
      }
      if (ts.isTypeReferenceNode(n) && ts.isQualifiedName(n.typeName)) {
        const qual = resolveQualifiedTypeDecl(n.typeName, env);
        if (qual && "hit" in qual) {
          const hit = qual.hit;
          const nextRef = ts.factory.createTypeReferenceNode(hit.declName, n.typeArguments);
          return unwrapObj(nextRef, hit.env, seen, mode);
        }
        return undefined;
      }
      if (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName)) {
        const refName = n.typeName.text;
        if (subst?.has(refName) && !n.typeArguments?.length) {
          const subbed = subst.get(refName)!;
          return unwrapObj(subbed.node, subbed.env, seen, mode);
        }
        if (refName === "Readonly" && n.typeArguments?.length === 1) {
          return unwrapObj(n.typeArguments[0]!, env, seen, mode, subst);
        }
        if (refName === "NonNullable" && n.typeArguments?.length === 1) {
          const innerArg = n.typeArguments[0]!;
          if (ts.isUnionTypeNode(innerArg)) {
            const nonNullish = innerArg.types.filter((m) => !isNullishTypeNode(m));
            if (nonNullish.length === 1) return unwrapObj(nonNullish[0]!, env, seen, mode, subst);
          }
          return unwrapObj(innerArg, env, seen, mode, subst);
        }
        if (refName === "Required" && n.typeArguments?.length === 1) {
          return unwrapObj(n.typeArguments[0]!, env, seen, mode === "normal" ? "required" : mode, subst);
        }
        if (refName === "Partial" && n.typeArguments?.length === 1) {
          return unwrapObj(n.typeArguments[0]!, env, seen, mode === "normal" ? "partial" : mode, subst);
        }
        if (refName === "Exclude" && n.typeArguments?.length === 2) {
          return unwrapObj(n.typeArguments[0]!, env, seen, mode, subst);
        }
        if (refName === "ReturnType" && n.typeArguments?.length === 1) {
          const ret = resolveReturnTypeNode(n.typeArguments[0]!, env, typeLoader, seen, subst);
          if (ret) return unwrapObj(ret.node, ret.env, seen, mode, ret.subst);
        }
        const key = `${env.sf.fileName}:${refName}`;
        if (seen.has(key) || resolving.has(key)) return undefined;
        const nextSeen = new Set(seen);
        nextSeen.add(key);

        const checkIface = (
          decl: ts.InterfaceDeclaration,
          declEnv: ModuleTypeEnv,
          ifaceSubst?: TypeArgSubst,
        ): { node: ts.TypeNode; optional: boolean; env: ModuleTypeEnv } | undefined => {
          for (const m of decl.members) {
            if (ts.isPropertySignature(m) && m.type) {
              const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
              if (mName === fieldName) {
                const optional = mode === "required" ? false : mode === "partial" ? true : Boolean(m.questionToken);
                const subbed = applySubst(m.type, declEnv, ifaceSubst);
                return { node: subbed.node, optional, env: subbed.env };
              }
            }
          }
          for (const hc of decl.heritageClauses ?? []) {
            if (hc.token !== ts.SyntaxKind.ExtendsKeyword) continue;
            for (const ht of hc.types) {
              if (ts.isIdentifier(ht.expression)) {
                const baseRef = ts.factory.createTypeReferenceNode(ht.expression, ht.typeArguments);
                const hit = unwrapObj(baseRef, declEnv, nextSeen, mode, ifaceSubst);
                if (hit) return hit;
              }
            }
          }
          return undefined;
        };

        const synthLiteralTypeNode = (expr: ts.Expression): ts.TypeNode | undefined => {
          let e = expr;
          while (ts.isParenthesizedExpression(e)) e = e.expression;
          if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) {
            return ts.factory.createKeywordTypeNode(ts.SyntaxKind.StringKeyword);
          }
          if (ts.isNumericLiteral(e) || ts.isBigIntLiteral(e)) {
            return ts.factory.createKeywordTypeNode(ts.SyntaxKind.NumberKeyword);
          }
          if (
            ts.isPrefixUnaryExpression(e) &&
            (e.operator === ts.SyntaxKind.MinusToken || e.operator === ts.SyntaxKind.PlusToken) &&
            (ts.isNumericLiteral(e.operand) || ts.isBigIntLiteral(e.operand))
          ) {
            return ts.factory.createKeywordTypeNode(ts.SyntaxKind.NumberKeyword);
          }
          if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) {
            return ts.factory.createKeywordTypeNode(ts.SyntaxKind.BooleanKeyword);
          }
          return undefined;
        };

        /** Check whether `propName` is declared as a non-static data property
         *  (or constructor parameter property) on `decl` or its `extends` chain,
         *  without being shadowed by a getter, setter, or method. */
        const hasDeclaredDataField = (
          decl: ts.ClassDeclaration,
          declEnv: ModuleTypeEnv,
          propName: string,
          clsSeen: Set<string>,
        ): boolean => {
          const clsKey = `${declEnv.sf.fileName}:${decl.name?.text ?? "<anon>"}`;
          if (clsSeen.has(clsKey)) return false;
          const nextClsSeen = new Set(clsSeen);
          nextClsSeen.add(clsKey);
          const hasMod = (n: ts.Node, kind: ts.SyntaxKind): boolean =>
            Boolean(ts.canHaveModifiers(n) && ts.getModifiers(n)?.some((m) => m.kind === kind));
          const isParamPropMod = (p: ts.ParameterDeclaration): boolean =>
            hasMod(p, ts.SyntaxKind.PublicKeyword) ||
            hasMod(p, ts.SyntaxKind.ProtectedKeyword) ||
            hasMod(p, ts.SyntaxKind.PrivateKeyword) ||
            hasMod(p, ts.SyntaxKind.ReadonlyKeyword);
          for (const m of decl.members) {
            if (ts.isConstructorDeclaration(m)) {
              for (const p of m.parameters) {
                if (ts.isIdentifier(p.name) && p.name.text === propName && isParamPropMod(p)) return true;
              }
            } else if (ts.isPropertyDeclaration(m)) {
              if (hasMod(m, ts.SyntaxKind.StaticKeyword)) continue;
              const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
              if (mName !== propName) continue;
              return !(m.initializer && (ts.isArrowFunction(m.initializer) || ts.isFunctionExpression(m.initializer)));
            } else if (ts.isGetAccessorDeclaration(m) || ts.isSetAccessorDeclaration(m) || ts.isMethodDeclaration(m)) {
              if (hasMod(m, ts.SyntaxKind.StaticKeyword)) continue;
              const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
              if (mName === propName) return false;
            }
          }
          for (const hc of decl.heritageClauses ?? []) {
            if (hc.token !== ts.SyntaxKind.ExtendsKeyword) continue;
            for (const ht of hc.types) {
              if (ts.isIdentifier(ht.expression)) {
                const baseCls = resolveNamedClass(ht.expression.text, declEnv);
                if (baseCls && hasDeclaredDataField(baseCls.cls, baseCls.env, propName, nextClsSeen)) {
                  return true;
                }
              }
            }
          }
          return false;
        };

        /** Sound lookup of a single property or provably-pure getter on a class declaration
         *  (and its `extends` chain). Returns `null` when an own member shadows `propName`
         *  but fails soundness/purity checks (so we NEVER fall through to a superclass),
         *  and `undefined` when `propName` is not declared on this class or its ancestors. */
        const checkClassProp = (
          decl: ts.ClassDeclaration,
          declEnv: ModuleTypeEnv,
          propName: string,
          clsSeen: Set<string>,
          dataFieldsOnly: boolean,
        ): { node: ts.TypeNode; optional: boolean; env: ModuleTypeEnv } | null | undefined => {
          const clsKey = `${declEnv.sf.fileName}:${decl.name?.text ?? "<anon>"}`;
          if (clsSeen.has(clsKey)) return undefined;
          const nextClsSeen = new Set(clsSeen);
          nextClsSeen.add(clsKey);
          const declTpNames = new Set((decl.typeParameters ?? []).map((tp) => tp.name.text));
          const hasMod = (n: ts.Node, kind: ts.SyntaxKind): boolean =>
            Boolean(ts.canHaveModifiers(n) && ts.getModifiers(n)?.some((m) => m.kind === kind));
          const isParamPropMod = (p: ts.ParameterDeclaration): boolean =>
            hasMod(p, ts.SyntaxKind.PublicKeyword) ||
            hasMod(p, ts.SyntaxKind.ProtectedKeyword) ||
            hasMod(p, ts.SyntaxKind.PrivateKeyword) ||
            hasMod(p, ts.SyntaxKind.ReadonlyKeyword);
          const ownGetterNames = new Set<string>();
          for (const m of decl.members) {
            if (ts.isGetAccessorDeclaration(m) && !hasMod(m, ts.SyntaxKind.StaticKeyword)) {
              const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
              if (mName) ownGetterNames.add(mName);
            }
          }

          for (const m of decl.members) {
            if (ts.isConstructorDeclaration(m)) {
              for (const p of m.parameters) {
                if (!ts.isIdentifier(p.name) || p.name.text !== propName || !isParamPropMod(p)) continue;
                const tNode = p.type ?? (p.initializer ? synthLiteralTypeNode(p.initializer) : undefined);
                if (!tNode || typeNodeRefsAny(tNode, declTpNames)) return null;
                const optional = mode === "required" ? false : mode === "partial" ? true : Boolean(p.questionToken);
                return { node: tNode, optional, env: declEnv };
              }
            } else if (ts.isPropertyDeclaration(m)) {
              if (hasMod(m, ts.SyntaxKind.StaticKeyword)) continue;
              const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
              if (mName !== propName) continue;
              if (m.initializer && (ts.isArrowFunction(m.initializer) || ts.isFunctionExpression(m.initializer))) {
                return null;
              }
              const tNode = m.type ?? (m.initializer ? synthLiteralTypeNode(m.initializer) : undefined);
              if (!tNode || typeNodeRefsAny(tNode, declTpNames)) return null;
              const optional = mode === "required" ? false : mode === "partial" ? true : Boolean(m.questionToken);
              return { node: tNode, optional, env: declEnv };
            } else if (ts.isMethodDeclaration(m)) {
              if (hasMod(m, ts.SyntaxKind.StaticKeyword)) continue;
              const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
              if (mName === propName) return null;
            } else if (ts.isSetAccessorDeclaration(m)) {
              if (hasMod(m, ts.SyntaxKind.StaticKeyword)) continue;
              const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
              if (mName === propName && !ownGetterNames.has(propName)) return null;
            } else if (ts.isGetAccessorDeclaration(m)) {
              if (hasMod(m, ts.SyntaxKind.StaticKeyword)) continue;
              const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
              if (mName !== propName) continue;
              if (dataFieldsOnly) return null;
              // Soundness guard: only allow getters whose body is strictly a single
              // `return this.<dataField>;` (where `<dataField>` is a declared data property
              // or ctor param-prop, not another getter) or `return <primitiveLiteral>;`.
              if (!m.body || m.body.statements.length !== 1) return null;
              const onlyStmt = m.body.statements[0]!;
              if (!ts.isReturnStatement(onlyStmt) || !onlyStmt.expression) return null;
              let retExpr = onlyStmt.expression;
              while (ts.isParenthesizedExpression(retExpr)) retExpr = retExpr.expression;
              if (
                ts.isPropertyAccessExpression(retExpr) &&
                retExpr.expression.kind === ts.SyntaxKind.ThisKeyword &&
                !retExpr.questionDotToken &&
                ts.isIdentifier(retExpr.name)
              ) {
                const backing = checkClassProp(decl, declEnv, retExpr.name.text, new Set(), true);
                if (!backing) return null;
                if (m.type) {
                  if (typeNodeRefsAny(m.type, declTpNames)) return null;
                  return { node: m.type, optional: mode === "partial", env: declEnv };
                }
                if (backing.node) {
                  return backing;
                }
              }
              const litType = synthLiteralTypeNode(retExpr);
              if (litType) {
                const resType = m.type ?? litType;
                if (typeNodeRefsAny(resType, declTpNames)) return null;
                return { node: resType, optional: mode === "partial", env: declEnv };
              }
              return null;
            }
          }
          // Check sibling `.d.ts` only when a pure getter in `.ts` had a backing field whose
          // type wasn't annotated inline (handled below when `backing` lacked a type node).
          for (const hc of decl.heritageClauses ?? []) {
            if (hc.token !== ts.SyntaxKind.ExtendsKeyword) continue;
            for (const ht of hc.types) {
              if (ts.isIdentifier(ht.expression)) {
                const baseCls = resolveNamedClass(ht.expression.text, declEnv);
                if (baseCls) {
                  const hit = checkClassProp(baseCls.cls, baseCls.env, propName, nextClsSeen, dataFieldsOnly);
                  if (hit !== undefined) return hit;
                }
              }
            }
          }
          return undefined;
        };

        const resolveClassPropWithDtsFallback = (
          decl: ts.ClassDeclaration,
          declEnv: ModuleTypeEnv,
        ): { node: ts.TypeNode; optional: boolean; env: ModuleTypeEnv } | undefined => {
          const direct = checkClassProp(decl, declEnv, fieldName, new Set(), false);
          if (direct) return direct;
          if (direct === null) {
            // If `.ts` has a verified-pure `get prop() { return this.<field>; }` whose backing
            // field is a declared data field that omitted its type annotation in `.ts`, check
            // sibling `.d.ts` for the getter type.
            const hasMod = (n: ts.Node, kind: ts.SyntaxKind): boolean =>
              Boolean(ts.canHaveModifiers(n) && ts.getModifiers(n)?.some((m) => m.kind === kind));
            const getter = decl.members.find(
              (m): m is ts.GetAccessorDeclaration =>
                ts.isGetAccessorDeclaration(m) &&
                !hasMod(m, ts.SyntaxKind.StaticKeyword) &&
                (ts.isIdentifier(m.name) || ts.isStringLiteral(m.name)) &&
                m.name.text === fieldName &&
                Boolean(m.body) &&
                m.body!.statements.length === 1 &&
                ts.isReturnStatement(m.body!.statements[0]!) &&
                Boolean(m.body!.statements[0]!.expression),
            );
            if (getter && !getter.type && decl.name) {
              let retExpr = (getter.body!.statements[0] as ts.ReturnStatement).expression!;
              while (ts.isParenthesizedExpression(retExpr)) retExpr = retExpr.expression;
              if (
                ts.isPropertyAccessExpression(retExpr) &&
                retExpr.expression.kind === ts.SyntaxKind.ThisKeyword &&
                !retExpr.questionDotToken &&
                ts.isIdentifier(retExpr.name) &&
                hasDeclaredDataField(decl, declEnv, retExpr.name.text, new Set())
              ) {
                const dtsEnv = typeLoader.loadSiblingDeclModule(declEnv.sf.fileName);
                const dtsCls = dtsEnv?.classes.get(decl.name.text);
                if (dtsEnv && dtsCls) {
                  const dtsTpNames = new Set((dtsCls.typeParameters ?? []).map((tp) => tp.name.text));
                  for (const dm of dtsCls.members) {
                    if (
                      (ts.isGetAccessorDeclaration(dm) || ts.isPropertyDeclaration(dm)) &&
                      (ts.isIdentifier(dm.name) || ts.isStringLiteral(dm.name)) &&
                      dm.name.text === fieldName &&
                      dm.type &&
                      !typeNodeRefsAny(dm.type, dtsTpNames)
                    ) {
                      return { node: dm.type, optional: mode === "partial", env: dtsEnv };
                    }
                  }
                }
              }
            }
          }
          return undefined;
        };

        const localAliases = env === rootTypeEnv ? typeAliases : env.typeAliases;
        const localIfaces = env === rootTypeEnv ? interfaces : env.interfaces;
        if (!n.typeArguments?.length) {
          if (localAliases.has(refName)) return unwrapObj(localAliases.get(refName)!, env, nextSeen, mode);
          if (localIfaces.has(refName)) return checkIface(localIfaces.get(refName)!, env);
        }
        const localGenAlias = env.genericTypeAliases.get(refName);
        if (localGenAlias) {
          const nextSubst = buildTypeArgSubst(localGenAlias.typeParameters, n.typeArguments, env, env, subst);
          return unwrapObj(localGenAlias.type, env, nextSeen, mode, nextSubst);
        }
        const localGenIface = env.genericInterfaces.get(refName);
        if (localGenIface) {
          const nextSubst = buildTypeArgSubst(localGenIface.typeParameters, n.typeArguments, env, env, subst);
          return checkIface(localGenIface, env, nextSubst);
        }
        const localCls = !n.typeArguments?.length
          ? (env === rootTypeEnv ? preTypeEnv.classes.get(refName) : env.classes.get(refName))
          : undefined;
        if (localCls) {
          return resolveClassPropWithDtsFallback(localCls, env === rootTypeEnv ? preTypeEnv : env);
        }
        const imp = env.importedFrom.get(refName);
        if (imp) {
          const ext = typeLoader.loadModule(env.dir, imp.spec);
          if (ext) {
            const hit = resolveCrossFileTypeDecl(ext, imp.exportedName, new Set());
            if (hit?.kind === "alias" && !n.typeArguments?.length) return unwrapObj(hit.node, hit.env, nextSeen, mode);
            if (hit?.kind === "genericAlias") {
              const nextSubst = buildTypeArgSubst(hit.node.typeParameters, n.typeArguments, env, hit.env, subst);
              return unwrapObj(hit.node.type, hit.env, nextSeen, mode, nextSubst);
            }
            if (hit?.kind === "interface" && !n.typeArguments?.length) return checkIface(hit.node, hit.env);
            if (hit?.kind === "genericInterface") {
              const nextSubst = buildTypeArgSubst(hit.node.typeParameters, n.typeArguments, env, hit.env, subst);
              return checkIface(hit.node, hit.env, nextSubst);
            }
            if (hit?.kind === "class" && !n.typeArguments?.length) return resolveClassPropWithDtsFallback(hit.node, hit.env);
          }
        }
        if (!n.typeArguments?.length) {
          const namedCls = resolveNamedClass(refName, env);
          if (namedCls) {
            return resolveClassPropWithDtsFallback(namedCls.cls, namedCls.env);
          }
        }
      }
      return undefined;
    };
    return unwrapObj(objNode, typeEnv, new Set(), "normal");
  };

  const annotationType = (
    node: ts.TypeNode | undefined,
    what: string,
    at: ts.Node,
    resolving: Set<string> = new Set(),
    typeEnv: ModuleTypeEnv = currentMod.typeEnv,
  ): LeanType | undefined => {
    if (!node) return undefined;
    if (ts.isParenthesizedTypeNode(node)) return annotationType(node.type, what, at, resolving, typeEnv);
    if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword) {
      return annotationType(node.type, what, at, resolving, typeEnv);
    }
    if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.KeyOfKeyword) {
      const target = ts.isParenthesizedTypeNode(node.type) ? node.type.type : node.type;
      if (ts.isTypeQueryNode(target) && ts.isIdentifier(target.exprName)) {
        const objKeys = resolveTypeQueryObjectKeys(target.exprName.text, typeEnv);
        if (objKeys) return "String";
      }
      const inner = annotationType(node.type, `${what} keyof target`, at, resolving, typeEnv);
      if (inner && isRecordType(inner) && !isOpenRecordType(inner) && inner.fields.length > 0) return "String";
      return fail(at, `${what}: 'keyof' is only supported on closed concrete record types (got ${node.getText(typeEnv.sf)})`);
    }
    if (ts.isTypePredicateNode(node)) {
      if (node.assertsModifier) {
        return fail(at, `${what}: 'asserts' type predicates are not supported in the Lean subset`);
      }
      // At runtime, a TypeScript type-predicate function (`x is T`) returns a plain `boolean`;
      // callers must never rely on unchecked narrowing from the annotation.
      return "Bool";
    }
    if (ts.isImportTypeNode(node)) {
      const arg = node.argument;
      const spec =
        ts.isLiteralTypeNode(arg) && ts.isStringLiteral(arg.literal) ? arg.literal.text : undefined;
      const qualName = node.qualifier ? node.qualifier.getText(typeEnv.sf) : undefined;
      if (spec && qualName) {
        const ext = typeLoader.loadModule(typeEnv.dir, spec);
        if (ext) {
          const hit = resolveCrossFileTypeDecl(ext, qualName, new Set());
          if (hit) {
            const extKey = `${hit.env.sf.fileName}:${qualName}`;
            if (!resolving.has(extKey)) {
              const next = new Set(resolving);
              next.add(extKey);
              if (hit.kind === "alias") {
                try { return annotationType(hit.node, what, at, next, hit.env); } catch { /* fallback to opaque */ }
              } else if (hit.kind === "interface") {
                try { return parseInterfaceDecl(hit.node, what, at, next, hit.env); } catch {
                  const clean = qualName.replace(/[^A-Za-z0-9_]/g, "_");
                  if (isNonPrimitiveInterface(hit.node)) objectOpaqueTypes.add(clean);
                  if (isStrictObjectInterface(hit.node)) typeofObjectOpaqueTypes.add(clean);
                  return opaqueType(clean);
                }
              } else if (hit.kind === "class") {
                const clean = qualName.replace(/[^A-Za-z0-9_]/g, "_");
                objectOpaqueTypes.add(clean);
                typeofObjectOpaqueTypes.add(clean);
                return opaqueType(clean);
              }
            }
          }
        }
        return opaqueType(qualName.replace(/[^A-Za-z0-9_]/g, "_"));
      }
    }
    if (node.kind === ts.SyntaxKind.NumberKeyword || node.kind === ts.SyntaxKind.BigIntKeyword) return "Int";
    if (node.kind === ts.SyntaxKind.BooleanKeyword) return "Bool";
    if (node.kind === ts.SyntaxKind.StringKeyword) return "String";
    if (node.kind === ts.SyntaxKind.VoidKeyword) return "Unit";
    if (node.kind === ts.SyntaxKind.AnyKeyword) return opaqueType("any");
    if (node.kind === ts.SyntaxKind.UnknownKeyword) return useExceptions ? "TsErr" : opaqueType("unknown");
    if (ts.isIndexedAccessTypeNode(node)) {
      if (node.indexType.kind === ts.SyntaxKind.NumberKeyword) {
        const obj = ts.isParenthesizedTypeNode(node.objectType) ? node.objectType.type : node.objectType;
        if (ts.isTypeQueryNode(obj) && ts.isIdentifier(obj.exprName)) {
          const init = resolveTypeQueryArrayInit(obj.exprName.text, typeEnv);
          if (init && init.elements.length > 0) {
            if (init.elements.every((el) => ts.isStringLiteral(el) || ts.isNoSubstitutionTemplateLiteral(el))) return "String";
            if (init.elements.every((el) => ts.isNumericLiteral(el))) return "Int";
          }
        }
        const objType = annotationType(node.objectType, `${what} indexed base`, at, resolving, typeEnv);
        if (objType && isListType(objType)) return objType.elem;
        if (objType && isProdType(objType)) {
          const comps = flattenProd(objType)!;
          if (comps.length > 0 && comps.every((c) => sameLeanType(c, comps[0]!))) return comps[0]!;
        }
      }
      if (ts.isLiteralTypeNode(node.indexType) && ts.isNumericLiteral(node.indexType.literal)) {
        const idx = Number(node.indexType.literal.text);
        const objType = annotationType(node.objectType, `${what} indexed base`, at, resolving, typeEnv);
        if (objType && isProdType(objType)) {
          const comps = flattenProd(objType)!;
          if (Number.isInteger(idx) && idx >= 0 && idx < comps.length) return comps[idx]!;
        }
      }
      if (ts.isLiteralTypeNode(node.indexType) && ts.isStringLiteral(node.indexType.literal)) {
        const fieldName = node.indexType.literal.text;
        const directProp = resolveIndexedPropertyTypeNode(node.objectType, fieldName, typeEnv, resolving);
        if (directProp) {
          const propType = annotationType(directProp.node, `${what}['${fieldName}']`, at, resolving, directProp.env);
          if (propType) {
            return directProp.optional && !isOptionType(propType) && propType !== "TsErr"
              ? optionType(propType)
              : propType;
          }
        }
        const objType = annotationType(node.objectType, `${what} indexed base`, at, resolving, typeEnv);
        if (objType && isRecordType(objType)) {
          const f = objType.fields.find((ff) => ff.name === fieldName);
          if (f) return f.type;
        }
      }
    }
    if (ts.isIntersectionTypeNode(node)) {
      const nonBrands = node.types.filter((m) => !isPhantomBrandType(m) && !ts.isTypeQueryNode(m));
      if (nonBrands.length === 1) return annotationType(nonBrands[0], what, at, resolving, typeEnv);
      const resolvedParts = nonBrands.map((m) => {
        try { return annotationType(m, what, at, resolving, typeEnv); } catch { return undefined; }
      });
      if (resolvedParts.every((p) => p !== undefined && isRecordType(p))) {
        const merged = new Map<string, RecordField>();
        for (const p of resolvedParts as RecordLeanType[]) {
          for (const f of p.fields) merged.set(f.name, f);
        }
        if (merged.size > 0) return recordType([...merged.values()]);
      }
      // Preserve known record fields alongside an opaque rest component for `Rec & Opaque`
      // (e.g. `Partial<{ useConfigurationIf: ... } & AllCommonOptions<...>>`).
      const recParts = resolvedParts.filter((p): p is RecordLeanType => p !== undefined && isRecordType(p));
      const nonRecIndices = nonBrands
        .map((m, i) => ({ m, p: resolvedParts[i] }))
        .filter(({ p }) => p === undefined || !isRecordType(p));
      if (
        recParts.length > 0 &&
        nonRecIndices.length > 0 &&
        nonRecIndices.every(({ m, p }) => p === undefined || isOpaqueType(p) || ts.isTypeReferenceNode(m))
      ) {
        const merged = new Map<string, RecordField>();
        for (const p of recParts) {
          for (const f of p.fields) merged.set(f.name, f);
        }
        const restNameRaw = nonRecIndices
          .map(({ m, p }) =>
            p && isOpaqueType(p)
              ? p.name
              : ts.isTypeReferenceNode(m)
                ? m.typeName.getText(typeEnv.sf)
                : "Rest",
          )
          .join("_")
          .replace(/[^A-Za-z0-9_]+/g, "_")
          .replace(/^_+|_+$/g, "")
          .slice(0, 48) || "Rest";
        if (!merged.has(OPEN_RECORD_REST_FIELD)) {
          merged.set(OPEN_RECORD_REST_FIELD, { name: OPEN_RECORD_REST_FIELD, type: opaqueType(restNameRaw) });
        }
        if (merged.size > 0) {
          return recordType([...merged.values()]);
        }
      }
      if (resolvedParts.some((p) => p !== undefined && typeof p !== "string" && p.kind === "opaque")) {
        return opaqueType("Intersection");
      }
    }
    if (ts.isTupleTypeNode(node)) {
      if (node.elements.length < 2) return fail(at, `${what} tuple type needs at least 2 elements (got ${node.getText(typeEnv.sf)})`);
      const elTypes = node.elements.map((el, i) => {
        let inner: ts.TypeNode;
        let isOpt = false;
        if (ts.isOptionalTypeNode(el)) {
          inner = el.type;
          isOpt = true;
        } else if (ts.isNamedTupleMember(el)) {
          inner = el.type;
          isOpt = el.questionToken !== undefined;
        } else {
          inner = el;
        }
        const t = annotationType(inner, `${what} tuple element ${i + 1}`, at, resolving, typeEnv);
        if (t === undefined) return fail(at, `${what} tuple element ${i + 1} needs a type`);
        return isOpt && !isOptionType(t) ? optionType(t) : t;
      });
      return tupleType(elTypes);
    }
    if (ts.isFunctionTypeNode(node)) {
      const paramTypes = node.parameters.map((p) => {
        const t = annotationType(p.type, `${what} function-type parameter`, at, resolving, typeEnv);
        if (t === undefined) return fail(at, `${what} function-type parameters need types like '(timestamp: number) => number'`);
        return p.questionToken && !isOptionType(t) ? optionType(t) : t;
      });
      const ret = annotationType(node.type, `${what} function-type return`, at, resolving, typeEnv);
      if (ret === undefined) return fail(at, `${what} function type needs a return type`);
      if (ret === "Unit") {
        return paramTypes.length === 0 ? funType(WORLD_TYPE, WORLD_TYPE) : funTypeOfSig([...paramTypes, WORLD_TYPE], WORLD_TYPE);
      }
      const effRet = useExceptions && !isAsyncType(ret) ? exceptType(ret) : ret;
      return paramTypes.length === 0 ? funType("Unit", effRet) : funTypeOfSig(paramTypes, effRet);
    }
    if (ts.isArrayTypeNode(node)) {
      const el = annotationType(node.elementType, `${what} array element`, at, resolving, typeEnv);
      if (el === undefined) return fail(at, `${what} array element needs a type`);
      return listType(el);
    }
    if (ts.isTypeLiteralNode(node)) {
      return parseRecordMembers(node.members, what, at, resolving, typeEnv);
    }
    if (ts.isLiteralTypeNode(node)) {
      if (ts.isStringLiteral(node.literal)) return "String";
      if (ts.isNumericLiteral(node.literal)) {
        const val = Number(node.literal.text);
        if (Number.isInteger(val) && Number.isSafeInteger(val)) return "Int";
      }
      if (
        ts.isPrefixUnaryExpression(node.literal) &&
        (node.literal.operator === ts.SyntaxKind.MinusToken || node.literal.operator === ts.SyntaxKind.PlusToken) &&
        ts.isNumericLiteral(node.literal.operand)
      ) {
        const val = Number(node.literal.operand.text);
        if (Number.isInteger(val) && Number.isSafeInteger(val)) return "Int";
      }
      if (ts.isBigIntLiteral(node.literal)) return "Int";
      if (node.literal.kind === ts.SyntaxKind.TrueKeyword || node.literal.kind === ts.SyntaxKind.FalseKeyword) return "Bool";
    }
    if (ts.isUnionTypeNode(node)) {
      const nonNullish = node.types.filter((m) => !isNullishTypeNode(m));
      if (nonNullish.length < node.types.length && nonNullish.length === 1) {
        const inner = annotationType(nonNullish[0], `${what} nullable base`, at, resolving, typeEnv);
        if (!inner) return fail(at, `${what} nullable type needs a valid base type`);
        // In TypeScript, `any | null | undefined` === `any` and `unknown | null | undefined` === `unknown`.
        // Collapsing prevents unsound `Option.some` wrapping of values that may be nullish at runtime.
        if (inner === "TsErr" || (isOpaqueType(inner) && (inner.name === "any" || inner.name === "unknown"))) {
          return inner;
        }
        return isOptionType(inner) ? inner : optionType(inner);
      }
      if (nonNullish.length >= 2) {
        const memberTypes = nonNullish.map((m) => {
          try { return annotationType(m, `${what} union member`, at, resolving, typeEnv); } catch { return undefined; }
        });
        if (memberTypes.every((mt) => mt === "String")) {
          return nonNullish.length < node.types.length ? optionType("String") : "String";
        }
        if (memberTypes.every((mt) => mt === "Int")) {
          return nonNullish.length < node.types.length ? optionType("Int") : "Int";
        }
        if (memberTypes.every((mt) => mt === "Bool")) {
          return nonNullish.length < node.types.length ? optionType("Bool") : "Bool";
        }
      }
      const tagged = tryParseTaggedUnion(nonNullish, what, at, resolving, typeEnv);
      if (tagged) {
        return nonNullish.length < node.types.length ? optionType(tagged) : tagged;
      }
      const typeofU = tryParseTypeofUnion(nonNullish, what, at, resolving, typeEnv);
      if (typeofU) {
        return nonNullish.length < node.types.length ? optionType(typeofU) : typeofU;
      }
      if (node.types.length === 2) {
        const t0 = annotationType(node.types[0], `${what} union member 1`, at, resolving, typeEnv);
        const t1 = annotationType(node.types[1], `${what} union member 2`, at, resolving, typeEnv);
        if (t0 && t1) {
          if (isAsyncType(t0) && sameLeanType(t0.elem, t1)) return t0;
          if (isAsyncType(t1) && sameLeanType(t1.elem, t0)) return t1;
        }
      }
      return fail(at, `${what}: only nullable unions (T | null | undefined), literal unions, discriminated unions, and sync-or-async unions (T | Promise<T>) are supported (got ${node.getText(typeEnv.sf)})`);
    }
    if (ts.isTypeReferenceNode(node)) {
      if (ts.isQualifiedName(node.typeName)) {
        const qual = resolveQualifiedTypeDecl(node.typeName, typeEnv);
        if (qual) {
          if ("enumDecl" in qual) {
            const mv = resolveEnumMemberValue(qual.enumDecl, qual.memberName);
            if (mv) return mv.kind === "string" ? "String" : "Int";
          } else {
            const hit = qual.hit;
            if (hit.kind === "enum" && !node.typeArguments?.length && isDeclareEnumDecl(hit.node, hit.env)) {
              const enumT = enumHomogeneousType(hit.node);
              if (enumT) return enumT;
            }
            const extKey = `${hit.env.sf.fileName}:${hit.declName}`;
            const isExtNm = isExternalDeclEnv(hit.env);
            if (!node.typeArguments?.length && !resolving.has(extKey)) {
              const next = new Set(resolving);
              next.add(extKey);
              if (hit.kind === "alias" && (!isExtNm || isSimplePrimitiveOrWrapperAlias(hit.node))) {
                try { return annotationType(hit.node, what, at, next, hit.env); } catch { /* fallback to opaque */ }
              } else if (hit.kind === "interface" && !isExtNm) {
                try { return parseInterfaceDecl(hit.node, what, at, next, hit.env); } catch { /* fallback to opaque */ }
              }
            }
            const clean = hit.declName.replace(/[^A-Za-z0-9_]/g, "_");
            if (
              hit.kind === "class" ||
              (hit.kind === "interface" && isNonPrimitiveInterface(hit.node)) ||
              (hit.kind === "genericInterface" && isNonPrimitiveInterface(hit.node))
            ) {
              objectOpaqueTypes.add(clean);
            }
            if (
              hit.kind === "class" ||
              (hit.kind === "interface" && isStrictObjectInterface(hit.node)) ||
              (hit.kind === "genericInterface" && isStrictObjectInterface(hit.node))
            ) {
              typeofObjectOpaqueTypes.add(clean);
            }
            registerOpaqueAst(
              clean,
              node.typeArguments?.length ? node : ts.factory.createTypeReferenceNode(hit.declName),
              node.typeArguments?.length ? typeEnv : hit.env,
            );
            return opaqueType(clean);
          }
        }
      }
      const refName = node.typeName.getText(typeEnv.sf);
      const resolved = resolveTypeByName(refName, node.typeArguments, what, node, resolving, typeEnv);
      if (resolved !== undefined) return resolved;
    }
    return fail(at, `${what} must be annotated ': number', ': boolean', ': string', a tuple, record, array, nullable (T | null), or Promise<T> type (got ${node.getText(typeEnv.sf)})`);
  };

  /** Extract all string literal members when `node` denotes a closed union of
   *  string literals (e.g. `"ok" | "warn"` or a type alias / `typeof ARR[number]`
   *  resolving to one). Returns `undefined` for open `string` or nullable unions. */
  const extractClosedStringUnion = (
    node: ts.TypeNode | undefined,
    typeEnv: ModuleTypeEnv = rootTypeEnv,
    resolving: Set<string> = new Set(),
  ): string[] | undefined => {
    if (!node) return undefined;
    if (ts.isParenthesizedTypeNode(node)) return extractClosedStringUnion(node.type, typeEnv, resolving);
    if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword) {
      return extractClosedStringUnion(node.type, typeEnv, resolving);
    }
    if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.KeyOfKeyword) {
      const target = ts.isParenthesizedTypeNode(node.type) ? node.type.type : node.type;
      if (ts.isTypeQueryNode(target) && ts.isIdentifier(target.exprName)) {
        const objKeys = resolveTypeQueryObjectKeys(target.exprName.text, typeEnv);
        if (objKeys) return objKeys;
      }
      try {
        const inner = annotationType(node.type, "keyof union", node, resolving, typeEnv);
        if (inner && isRecordType(inner) && inner.fields.length > 0) {
          return inner.fields.map((f) => f.name);
        }
      } catch {
        return undefined;
      }
      return undefined;
    }
    if (ts.isLiteralTypeNode(node) && ts.isStringLiteral(node.literal)) return [node.literal.text];
    if (ts.isUnionTypeNode(node)) {
      const out: string[] = [];
      for (const m of node.types) {
        const sub = extractClosedStringUnion(m, typeEnv, resolving);
        if (!sub) return undefined;
        out.push(...sub);
      }
      return out.length > 0 ? out : undefined;
    }
    if (ts.isIndexedAccessTypeNode(node) && node.indexType.kind === ts.SyntaxKind.NumberKeyword) {
      const obj = ts.isParenthesizedTypeNode(node.objectType) ? node.objectType.type : node.objectType;
      if (ts.isTypeQueryNode(obj) && ts.isIdentifier(obj.exprName)) {
        const init = resolveTypeQueryArrayInit(obj.exprName.text, typeEnv);
        if (init && init.elements.length > 0) {
          const vals: string[] = [];
          for (const el of init.elements) {
            if (ts.isStringLiteral(el) || ts.isNoSubstitutionTemplateLiteral(el)) vals.push(el.text);
            else return undefined;
          }
          return vals;
        }
      }
    }
    if (ts.isIndexedAccessTypeNode(node) && ts.isLiteralTypeNode(node.indexType) && ts.isStringLiteral(node.indexType.literal)) {
      const directProp = resolveIndexedPropertyTypeNode(node.objectType, node.indexType.literal.text, typeEnv, resolving);
      if (directProp && !directProp.optional) {
        return extractClosedStringUnion(directProp.node, directProp.env, resolving);
      }
    }
    if (ts.isTypeReferenceNode(node) && ts.isQualifiedName(node.typeName) && ts.isIdentifier(node.typeName.left) && !node.typeArguments?.length) {
      const enumInfo = resolveEnumInTypeEnv(typeEnv, node.typeName.left.text);
      if (enumInfo?.kind === "string") {
        const val = enumInfo.members.get(node.typeName.right.text);
        if (val !== undefined) return [val];
      }
    }
    if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName)) {
      const refName = node.typeName.text;
      if (!node.typeArguments?.length) {
        const enumInfo = resolveEnumInTypeEnv(typeEnv, refName);
        if (enumInfo?.kind === "string") {
          return [...enumInfo.members.values()];
        }
      }
      if (refName === "Readonly" && node.typeArguments?.length === 1) {
        return extractClosedStringUnion(node.typeArguments[0], typeEnv, resolving);
      }
      if (refName === "ReturnType" && node.typeArguments?.length === 1) {
        const ret = resolveReturnTypeNode(node.typeArguments[0]!, typeEnv, typeLoader);
        if (ret && !ret.subst?.size) {
          return extractClosedStringUnion(ret.node, ret.env, resolving);
        }
      }
      if (refName === "Exclude" && node.typeArguments?.length === 2) {
        const base = extractClosedStringUnion(node.typeArguments[0], typeEnv, resolving);
        const excl = extractClosedStringUnion(node.typeArguments[1], typeEnv, resolving);
        if (base && excl) {
          const exclSet = new Set(excl);
          return base.filter((k) => !exclSet.has(k));
        }
        return undefined;
      }
      if (refName === "Extract" && node.typeArguments?.length === 2) {
        const base = extractClosedStringUnion(node.typeArguments[0], typeEnv, resolving);
        const keep = extractClosedStringUnion(node.typeArguments[1], typeEnv, resolving);
        if (base && keep) {
          const keepSet = new Set(keep);
          return base.filter((k) => keepSet.has(k));
        }
        return undefined;
      }
      if (!node.typeArguments?.length) {
        const localAliases = typeEnv === rootTypeEnv ? typeAliases : typeEnv.typeAliases;
        const resKey = `${typeEnv.sf.fileName}:${refName}`;
        if (localAliases.has(refName) && !resolving.has(resKey)) {
          const next = new Set(resolving);
          next.add(resKey);
          return extractClosedStringUnion(localAliases.get(refName), typeEnv, next);
        }
        const imp = typeEnv.importedFrom.get(refName);
        if (imp) {
          const ext = typeLoader.loadModule(typeEnv.dir, imp.spec);
          if (ext) {
            const extKey = `${ext.sf.fileName}:${imp.exportedName}`;
            if (ext.typeAliases.has(imp.exportedName) && !resolving.has(extKey)) {
              const next = new Set(resolving);
              next.add(extKey);
              return extractClosedStringUnion(ext.typeAliases.get(imp.exportedName), ext, next);
            }
          }
        }
      }
    }
    return undefined;
  };

  const isProtoFreeStringType = (node: ts.TypeNode | undefined): boolean => {
    const keys = extractClosedStringUnion(node);
    return keys !== undefined && keys.every((k) => !OBJECT_PROTO_KEYS.has(k));
  };

  const isProtoFreeStringExpr = (expr: ts.Expression, protoFreeVars?: ReadonlySet<string>): boolean => {
    let e = expr;
    while (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e)) e = e.expression;
    if (ts.isAsExpression(e) || ts.isTypeAssertionExpression(e)) {
      if (isProtoFreeStringType(e.type)) return true;
      return isProtoFreeStringExpr(e.expression, protoFreeVars);
    }
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) {
      return !OBJECT_PROTO_KEYS.has(e.text);
    }
    if (ts.isIdentifier(e)) {
      return Boolean(protoFreeVars?.has(e.text));
    }
    if (ts.isConditionalExpression(e)) {
      return isProtoFreeStringExpr(e.whenTrue, protoFreeVars) && isProtoFreeStringExpr(e.whenFalse, protoFreeVars);
    }
    return false;
  };

  const isUnshadowedBuiltinInMod = (
    mod: LoadedModule,
    name: string,
    env?: Map<string, LeanType>,
    sctx?: StmtCtx,
  ): boolean =>
    !env?.has(name) &&
    !sctx?.localJsMaps?.has(name) &&
    !mod.imports.has(name) &&
    !mod.namespaceImports.has(name) &&
    !mod.fnLikes.has(name) &&
    !mod.globalDecls.has(name) &&
    !mod.enums.has(name) &&
    !mod.typeEnv.classes.has(name) &&
    !(mod === rootMod && skippedClasses.has(name)) &&
    !mod.skippedDecls.has(name);

  const isObjectCreateNull = (
    expr: ts.Expression,
    mod: LoadedModule = currentMod,
    env?: Map<string, LeanType>,
    sctx?: StmtCtx,
  ): boolean => {
    if (!isUnshadowedBuiltinInMod(mod, "Object", env, sctx)) return false;
    let e = expr;
    while (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e)) e = e.expression;
    return (
      ts.isCallExpression(e) &&
      ts.isPropertyAccessExpression(e.expression) &&
      ts.isIdentifier(e.expression.expression) &&
      e.expression.expression.text === "Object" &&
      e.expression.name.text === "create" &&
      e.arguments.length === 1 &&
      e.arguments[0]!.kind === ts.SyntaxKind.NullKeyword
    );
  };

  /** Unwrap `Object.freeze(...)`, `Object.assign(Object.create(null), {...})`,
   *  casts, and parens to find an underlying static object literal and whether
   *  it has a null prototype. */
  const unwrapNullProtoLiteral = (
    expr: ts.Expression,
    mod: LoadedModule = currentMod,
    env?: Map<string, LeanType>,
    sctx?: StmtCtx,
  ): { obj: ts.ObjectLiteralExpression; nullProto: boolean } | undefined => {
    let e = expr;
    for (;;) {
      if (
        ts.isParenthesizedExpression(e) ||
        ts.isNonNullExpression(e) ||
        ts.isAsExpression(e) ||
        ts.isTypeAssertionExpression(e) ||
        ts.isSatisfiesExpression(e)
      ) {
        e = e.expression;
        continue;
      }
      if (
        ts.isCallExpression(e) &&
        ts.isPropertyAccessExpression(e.expression) &&
        ts.isIdentifier(e.expression.expression) &&
        e.expression.expression.text === "Object" &&
        e.expression.name.text === "freeze" &&
        e.arguments.length === 1 &&
        isUnshadowedBuiltinInMod(mod, "Object", env, sctx)
      ) {
        e = e.arguments[0]!;
        continue;
      }
      break;
    }
    if (ts.isObjectLiteralExpression(e)) return { obj: e, nullProto: false };
    if (
      ts.isCallExpression(e) &&
      ts.isPropertyAccessExpression(e.expression) &&
      ts.isIdentifier(e.expression.expression) &&
      e.expression.expression.text === "Object" &&
      e.expression.name.text === "assign" &&
      e.arguments.length === 2 &&
      isUnshadowedBuiltinInMod(mod, "Object", env, sctx) &&
      isObjectCreateNull(e.arguments[0]!, mod, env, sctx)
    ) {
      const inner = unwrapNullProtoLiteral(e.arguments[1]!, mod, env, sctx);
      if (inner) return { obj: inner.obj, nullProto: true };
    }
    return undefined;
  };

  /** Evaluate compile-time safe integer constants and nested const-record integer fields
   *  for pure const-table initializers (never allows floats, `/`, `**`, or unsafe-int overflow). */
  const evalConstIntTree = (expr: ts.Expression, mod: LoadedModule): ConstIntTree | undefined => {
    let cur = expr;
    for (;;) {
      if (
        ts.isParenthesizedExpression(cur) ||
        ts.isAsExpression(cur) ||
        ts.isTypeAssertionExpression(cur) ||
        ts.isNonNullExpression(cur) ||
        ts.isSatisfiesExpression(cur)
      ) {
        cur = cur.expression;
        continue;
      }
      if (
        ts.isCallExpression(cur) &&
        ts.isPropertyAccessExpression(cur.expression) &&
        ts.isIdentifier(cur.expression.expression) &&
        cur.expression.expression.text === "Object" &&
        cur.expression.name.text === "freeze" &&
        cur.arguments.length === 1 &&
        isUnshadowedBuiltinInMod(mod, "Object")
      ) {
        cur = cur.arguments[0]!;
        continue;
      }
      break;
    }
    if (ts.isNumericLiteral(cur)) {
      const v = Number(cur.text);
      return Number.isInteger(v) && Number.isSafeInteger(v) ? v : undefined;
    }
    if (ts.isIdentifier(cur)) {
      const res = resolveIdentInMod(mod, cur.text, cur);
      if (res?.kind === "global") return globals.get(res.canon)?.constIntTree;
      return undefined;
    }
    if (ts.isPropertyAccessExpression(cur) && !cur.questionDotToken) {
      if (ts.isIdentifier(cur.expression)) {
        const eInfo = mod.enums.get(cur.expression.text);
        if (eInfo?.kind === "int") {
          const v = eInfo.members.get(cur.name.text);
          if (typeof v === "number" && Number.isSafeInteger(v)) return v;
        }
        const res = resolveIdentInMod(mod, cur.expression.text, cur.expression);
        if (res?.kind === "enum" && res.info.kind === "int") {
          const v = res.info.members.get(cur.name.text);
          if (typeof v === "number" && Number.isSafeInteger(v)) return v;
        }
      }
      const base = evalConstIntTree(cur.expression, mod);
      if (base instanceof Map) return base.get(cur.name.text);
      return undefined;
    }
    if (ts.isPrefixUnaryExpression(cur)) {
      const inner = evalConstIntTree(cur.operand, mod);
      if (typeof inner !== "number") return undefined;
      if (cur.operator === ts.SyntaxKind.PlusToken) return inner;
      if (cur.operator === ts.SyntaxKind.MinusToken) return Number.isSafeInteger(-inner) ? -inner : undefined;
      if (cur.operator === ts.SyntaxKind.TildeToken) return ~inner;
      return undefined;
    }
    if (ts.isBinaryExpression(cur)) {
      const l = evalConstIntTree(cur.left, mod);
      const r = evalConstIntTree(cur.right, mod);
      if (typeof l !== "number" || typeof r !== "number") return undefined;
      let v: number;
      switch (cur.operatorToken.kind) {
        case ts.SyntaxKind.PlusToken: v = l + r; break;
        case ts.SyntaxKind.MinusToken: v = l - r; break;
        case ts.SyntaxKind.AsteriskToken: v = l * r; break;
        case ts.SyntaxKind.BarToken: v = l | r; break;
        case ts.SyntaxKind.AmpersandToken: v = l & r; break;
        case ts.SyntaxKind.CaretToken: v = l ^ r; break;
        case ts.SyntaxKind.LessThanLessThanToken: v = l << r; break;
        case ts.SyntaxKind.GreaterThanGreaterThanToken: v = l >> r; break;
        case ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken: v = l >>> r; break;
        default: return undefined;
      }
      return Number.isSafeInteger(v) ? v : undefined;
    }
    const np = unwrapNullProtoLiteral(cur, mod);
    const objLit = np ? np.obj : ts.isObjectLiteralExpression(cur) ? cur : undefined;
    if (objLit) {
      const out = new Map<string, ConstIntTree>();
      for (const prop of objLit.properties) {
        if (ts.isSpreadAssignment(prop)) {
          const sp = evalConstIntTree(prop.expression, mod);
          if (sp instanceof Map) {
            for (const [k, val] of sp) out.set(k, val);
          }
        } else if (ts.isShorthandPropertyAssignment(prop)) {
          const val = evalConstIntTree(prop.name, mod);
          if (val !== undefined) out.set(prop.name.text, val);
        } else if (ts.isPropertyAssignment(prop)) {
          const k = ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name) || ts.isNumericLiteral(prop.name)
            ? prop.name.text
            : undefined;
          if (k !== undefined) {
            const val = evalConstIntTree(prop.initializer, mod);
            if (val !== undefined) out.set(k, val);
          }
        }
      }
      return out.size > 0 ? out : undefined;
    }
    return undefined;
  };
  const evalConstIntExpr = (expr: ts.Expression, mod: LoadedModule): number | undefined => {
    const t = evalConstIntTree(expr, mod);
    return typeof t === "number" ? t : undefined;
  };

  // ---- call graph across linked modules: reject recursion, get callee-first order ----
  // For imported non-root helpers (`fn.mod !== rootMod`), defer skipped-decl and
  // recursion-cycle errors to `emitFnDef` so content-hashed TsWorld abstraction
  // can soundly abstract them when no translated code uses exceptions.
  const deferredImportErrors = new Map<string, TranslateError>();
  const failedCalleeErrors = new Map<string, TranslateError>();
  const recordDeferredImportError = (fnName: string, mod: LoadedModule, node: ts.Node, msg: string): void => {
    if (deferredImportErrors.has(fnName)) return;
    try {
      withModule(mod, () => fail(node, msg));
    } catch (e) {
      if (e instanceof TranslateError) deferredImportErrors.set(fnName, e);
      else throw e;
    }
  };
  const calleesOf = (fn: FnLike): string[] => {
    const out: string[] = [];
    const seen = new Set<string>();
    const bound = new Set<string>();
    for (const p of fn.params) collectBindingNames(p.name, bound);
    const collectBound = (n: ts.Node): void => {
      if (ts.isVariableDeclaration(n)) collectBindingNames(n.name, bound);
      n.forEachChild(collectBound);
    };
    collectBound(fn.body);
    withModule(fn.mod, () => {
      const walk = (n: ts.Node): void => {
        if (ts.isTypeNode(n)) return;
        if (
          ts.isIdentifier(n) && !bound.has(n.text) &&
          !(n.parent && ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) &&
          !(n.parent && ts.isPropertyAssignment(n.parent) && n.parent.name === n)
        ) {
          let resolved: ReturnType<typeof resolveIdentInMod>;
          try {
            resolved = resolveIdentInMod(fn.mod, n.text, n);
          } catch (e) {
            if (e instanceof TranslateError && fn.mod !== rootMod) {
              if (!deferredImportErrors.has(fn.name)) deferredImportErrors.set(fn.name, e);
              return;
            }
            throw e;
          }
          if (resolved?.kind === "fn" && !seen.has(resolved.canon)) {
            seen.add(resolved.canon);
            out.push(resolved.canon);
          } else if (resolved?.kind === "skipped") {
            if (fn.mod !== rootMod) {
              recordDeferredImportError(
                fn.name,
                fn.mod,
                n,
                `cannot use unsupported declaration '${n.text}': ${resolved.reason}`,
              );
            } else {
              fail(n, `cannot use unsupported declaration '${n.text}': ${resolved.reason}`);
            }
          }
        }
        n.forEachChild(walk);
      };
      walk(fn.body);
    });
    return out;
  };
  /** Recognize a pure 1-parameter TS function whose actual runtime AST body is an exact JS
   *  runtime type/nullability predicate (`typeof x === 'undefined'|'string'|'number'|'boolean'`,
   *  `x === null || typeof x === 'undefined'`, `!isNil(x) && typeof x === 'object'`).
   *  Never trusts `x is T` annotations — strictly inspects the runtime expression body. */
  const extractRuntimeTypePredFromFn = (
    fn: FnLike,
    seen: Set<string> = new Set(),
  ): RuntimeTypePredKind | undefined => {
    if (fn.isAsync || fn.params.length !== 1 || fn.typeParameters?.length) return undefined;
    const p0 = fn.params[0]!;
    if (!ts.isIdentifier(p0.name) || p0.dotDotDotToken || p0.initializer) return undefined;
    if (seen.has(fn.name)) return undefined;
    const nextSeen = new Set(seen);
    nextSeen.add(fn.name);
    const paramName = p0.name.text;
    let bodyExpr: ts.Expression | undefined;
    if (!ts.isBlock(fn.body)) {
      bodyExpr = fn.body;
    } else if (fn.body.statements.length === 1 && ts.isReturnStatement(fn.body.statements[0]!) && fn.body.statements[0]!.expression) {
      bodyExpr = fn.body.statements[0]!.expression;
    }
    if (!bodyExpr) return undefined;

    const unwrapParen = (e: ts.Expression): ts.Expression => {
      let cur = e;
      while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
      return cur;
    };
    const isParamIdent = (e: ts.Expression): boolean => {
      const u = unwrapParen(e);
      return ts.isIdentifier(u) && u.text === paramName;
    };
    const matchTypeofEq = (e: ts.Expression): string | undefined => {
      const u = unwrapParen(e);
      if (!ts.isBinaryExpression(u)) return undefined;
      const op = u.operatorToken.kind;
      if (op !== ts.SyntaxKind.EqualsEqualsEqualsToken && op !== ts.SyntaxKind.EqualsEqualsToken) return undefined;
      const checkPair = (a: ts.Expression, b: ts.Expression): string | undefined => {
        const ua = unwrapParen(a);
        const ub = unwrapParen(b);
        if (ts.isTypeOfExpression(ua) && isParamIdent(ua.expression) && ts.isStringLiteral(ub)) return ub.text;
        return undefined;
      };
      return checkPair(u.left, u.right) ?? checkPair(u.right, u.left);
    };
    const matchNullCmp = (e: ts.Expression, eq: boolean): boolean => {
      const u = unwrapParen(e);
      if (!ts.isBinaryExpression(u)) return false;
      const op = u.operatorToken.kind;
      const okOp = eq
        ? op === ts.SyntaxKind.EqualsEqualsEqualsToken
        : op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
      if (!okOp) return false;
      const l = unwrapParen(u.left);
      const r = unwrapParen(u.right);
      return (isParamIdent(l) && r.kind === ts.SyntaxKind.NullKeyword) ||
        (isParamIdent(r) && l.kind === ts.SyntaxKind.NullKeyword);
    };
    const matchLooseNullish = (e: ts.Expression, eq: boolean): boolean => {
      const u = unwrapParen(e);
      if (!ts.isBinaryExpression(u)) return false;
      const op = u.operatorToken.kind;
      const okOp = eq
        ? op === ts.SyntaxKind.EqualsEqualsToken
        : op === ts.SyntaxKind.ExclamationEqualsToken;
      if (!okOp) return false;
      const l = unwrapParen(u.left);
      const r = unwrapParen(u.right);
      const isNullOrUndef = (x: ts.Expression): boolean =>
        x.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(x) && x.text === "undefined");
      return (isParamIdent(l) && isNullOrUndef(r)) || (isParamIdent(r) && isNullOrUndef(l));
    };
    const matchUndefCmp = (e: ts.Expression, eq: boolean): boolean => {
      const u = unwrapParen(e);
      if (eq && matchTypeofEq(u) === "undefined") return true;
      if (!ts.isBinaryExpression(u)) return false;
      const op = u.operatorToken.kind;
      const okOp = eq
        ? op === ts.SyntaxKind.EqualsEqualsEqualsToken
        : op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
      if (!okOp) return false;
      const l = unwrapParen(u.left);
      const r = unwrapParen(u.right);
      const isUndef = (x: ts.Expression): boolean => ts.isIdentifier(x) && x.text === "undefined";
      return (isParamIdent(l) && isUndef(r)) || (isParamIdent(r) && isUndef(l));
    };
    const matchCallPred = (e: ts.Expression): RuntimeTypePredKind | undefined => {
      const u = unwrapParen(e);
      if (!ts.isCallExpression(u) || u.arguments.length !== 1 || !isParamIdent(u.arguments[0]!)) return undefined;
      if (!ts.isIdentifier(u.expression)) return undefined;
      const resolved = resolveIdentInMod(fn.mod, u.expression.text, u);
      if (resolved?.kind === "fn") {
        const callee = fnLikes.get(resolved.canon);
        if (callee) return extractRuntimeTypePredFromFn(callee, nextSeen);
      }
      return undefined;
    };
    const isNilCheck = (e: ts.Expression): boolean => {
      const u = unwrapParen(e);
      if (matchCallPred(u) === "nil") return true;
      if (matchLooseNullish(u, true)) return true;
      if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
        const lUndef = matchUndefCmp(u.left, true) || matchCallPred(u.left) === "undefined";
        const rUndef = matchUndefCmp(u.right, true) || matchCallPred(u.right) === "undefined";
        const lNull = matchNullCmp(u.left, true);
        const rNull = matchNullCmp(u.right, true);
        if ((lUndef && rNull) || (lNull && rUndef)) return true;
      }
      return false;
    };
    const isNotNullOrNil = (e: ts.Expression): boolean => {
      const u = unwrapParen(e);
      if (matchNullCmp(u, false) || matchLooseNullish(u, false)) return true;
      if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
        return isNilCheck(u.operand);
      }
      return false;
    };

    const u = unwrapParen(bodyExpr);
    const ty = matchTypeofEq(u);
    if (ty === "undefined" || ty === "string" || ty === "number" || ty === "boolean") return ty;
    if (matchUndefCmp(u, true)) return "undefined";
    if (isNilCheck(u)) return "nil";
    if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
      if (
        (isNotNullOrNil(u.left) && matchTypeofEq(u.right) === "object") ||
        (matchTypeofEq(u.left) === "object" && isNotNullOrNil(u.right))
      ) {
        return "object";
      }
    }
    return matchCallPred(u);
  };

  const order: string[] = [];
  const reachableGenericFns = new Set<string>();
  const reachableRuntimePredFns = new Map<string, RuntimeTypePredKind>();
  const state = new Map<string, "visiting" | "done">();
  const visit = (name: string, path: string[]): void => {
    const s = state.get(name);
    if (s === "done") return;
    const fn = fnLikes.get(name)!;
    if (s === "visiting") {
      const cycleStart = path.indexOf(name);
      const cycleMembers = cycleStart >= 0 ? path.slice(cycleStart) : [name];
      if (cycleMembers.every((m) => m !== entryName && fnLikes.get(m)!.mod !== rootMod)) {
        const msg = `recursive call cycle (${[...path, name].join(" -> ")}) is not supported`;
        for (const m of cycleMembers) {
          const mFn = fnLikes.get(m)!;
          recordDeferredImportError(m, mFn.mod, mFn.node, msg);
        }
        return;
      }
      withModule(fn.mod, () =>
        fail(fn.node, `recursive call cycle (${[...path, name].join(" -> ")}) is not supported`),
      );
    }
    if (name !== entryName) {
      const rtPred = extractRuntimeTypePredFromFn(fn);
      if (rtPred) {
        state.set(name, "done");
        reachableRuntimePredFns.set(name, rtPred);
        return;
      }
    }
    state.set(name, "visiting");
    for (const c of calleesOf(fn)) visit(c, [...path, name]);
    state.set(name, "done");
    if (name !== entryName && fn.typeParameters?.length) {
      reachableGenericFns.add(name);
    } else {
      order.push(name);
    }
  };
  visit(entryName, []);

  // Activate exception-monad mode if either the caller requested it (for pair alignment)
  // or any reachable function in the root module contains `try` or `throw`.
  if (
    !useExceptions &&
    ([...order, ...reachableGenericFns].some(
      (name) => fnLikes.get(name)!.mod === rootMod && nodeContainsTryOrThrow(fnLikes.get(name)!.body),
    ))
  ) {
    useExceptions = true;
  }

  const typeContainsExcept = (t: LeanType): boolean => {
    if (typeof t === "string") return false;
    switch (t.kind) {
      case "except":
        return true;
      case "fun":
        return typeContainsExcept(t.dom) || typeContainsExcept(t.cod);
      case "prod":
        return typeContainsExcept(t.fst) || typeContainsExcept(t.snd);
      case "list":
      case "jsSet":
      case "option":
      case "nullish":
      case "async":
        return typeContainsExcept(t.elem);
      case "record":
        return t.fields.some((f) => typeContainsExcept(f.type));
      case "taggedUnion":
        return t.branches.some((b) => typeContainsExcept(b.payload));
      case "typeofUnion":
        return t.branches.some((b) => typeContainsExcept(b.type));
      default:
        return false;
    }
  };

  const typeContainsWorld = (t: LeanType): boolean => {
    if (typeof t === "string") return false;
    if (sameLeanType(t, WORLD_TYPE)) return true;
    switch (t.kind) {
      case "fun":
        return typeContainsWorld(t.dom) || typeContainsWorld(t.cod);
      case "prod":
        return typeContainsWorld(t.fst) || typeContainsWorld(t.snd);
      case "list":
      case "jsSet":
      case "option":
      case "nullish":
      case "async":
      case "except":
        return typeContainsWorld(t.elem);
      case "record":
        return t.fields.some((f) => typeContainsWorld(f.type));
      case "taggedUnion":
        return t.branches.some((b) => typeContainsWorld(b.payload));
      case "typeofUnion":
        return t.branches.some((b) => typeContainsWorld(b.type));
      default:
        return false;
    }
  };

  // Precompute whether each reachable generic helper can throw (transitively).
  const genericCanThrow = new Set<string>();
  const computeGenericThrows = (name: string, seen: Set<string> = new Set()): boolean => {
    if (genericCanThrow.has(name)) return true;
    if (seen.has(name)) return false;
    seen.add(name);
    const fn = fnLikes.get(name);
    if (!fn) return false;
    if (nodeContainsTryOrThrow(fn.body)) {
      genericCanThrow.add(name);
      return true;
    }
    for (const c of calleesOf(fn)) {
      if (computeGenericThrows(c, seen)) {
        genericCanThrow.add(name);
        return true;
      }
    }
    return false;
  };
  for (const gName of reachableGenericFns) computeGenericThrows(gName);

  // Entry-level generic type parameters (e.g. `unwrap<T>(): T` or `getId<T extends { id: number }>(x: T)`).
  // Constrained type params either quantify over a concrete primitive supertype (sound because
  // `T ⊆ Supertype`), or stay universally-quantified opaque `TParam_<Name>` with read-only
  // constraint property projection (preventing unsound closed-record ops like `Object.entries`).
  const entryTypeParams = new Map<string, LeanType>();
  const typeParamConstraints = new Map<string, { node: ts.TypeNode; env: ModuleTypeEnv }>();
  const isNonPrimitiveMembers = (members: ts.NodeArray<ts.TypeElement>): boolean =>
    members.some((m) => {
      if (ts.isIndexSignatureDeclaration(m)) return true;
      if ((ts.isPropertySignature(m) || ts.isMethodSignature(m)) && !m.questionToken && m.name) {
        const mName = ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text : undefined;
        return mName !== undefined && !PRIMITIVE_PROTO_MEMBERS.has(mName);
      }
      return false;
    });
  const isDefinitelyNonPrimitiveTypeNode = (n: ts.TypeNode, env: ModuleTypeEnv): boolean => {
    let cur = n;
    while (ts.isParenthesizedTypeNode(cur)) cur = cur.type;
    if (cur.kind === ts.SyntaxKind.ObjectKeyword) return true;
    if (ts.isTypeLiteralNode(cur)) return isNonPrimitiveMembers(cur.members);
    if (ts.isTypeReferenceNode(cur) && ts.isIdentifier(cur.typeName)) {
      const refName = cur.typeName.text;
      if (isOpaqueObjectHostType(refName)) return true;
      const localIface = env === rootTypeEnv ? interfaces.get(refName) : env.interfaces.get(refName);
      if (localIface && isNonPrimitiveMembers(localIface.members)) return true;
      if (resolveNamedClass(refName, env)) return true;
    }
    return false;
  };
  {
    const entryFn = fnLikes.get(entryName)!;
    if (entryFn.typeParameters?.length) {
      for (const tp of entryFn.typeParameters) {
        const opName = `TParam_${tp.name.text.replace(/[^A-Za-z0-9_]/g, "_")}`;
        if (tp.constraint) {
          let resolvedConstraint: LeanType | undefined;
          try {
            resolvedConstraint = withModule(entryFn.mod, () =>
              annotationType(tp.constraint, `constraint on '${tp.name.text}'`, tp, new Set(), entryFn.mod.typeEnv),
            );
          } catch {
            resolvedConstraint = undefined;
          }
          if (resolvedConstraint === "String" || resolvedConstraint === "Int" || resolvedConstraint === "Bool") {
            entryTypeParams.set(tp.name.text, resolvedConstraint);
            continue;
          }
          typeParamConstraints.set(opName, { node: tp.constraint, env: entryFn.mod.typeEnv });
          if (isDefinitelyNonPrimitiveTypeNode(tp.constraint, entryFn.mod.typeEnv)) {
            objectOpaqueTypes.add(opName);
          }
        }
        genericTypeParamOpaques.add(opName);
        entryTypeParams.set(tp.name.text, opaqueType(opName));
      }
    }
  }

  const isUndefOnlyTypeNode = (node: ts.TypeNode | undefined): boolean => {
    if (!node) return false;
    if (ts.isParenthesizedTypeNode(node)) return isUndefOnlyTypeNode(node.type);
    if (ts.isUnionTypeNode(node)) {
      const hasNull = node.types.some((m) => m.kind === ts.SyntaxKind.NullKeyword || (ts.isLiteralTypeNode(m) && m.literal.kind === ts.SyntaxKind.NullKeyword));
      const hasUndef = node.types.some((m) => m.kind === ts.SyntaxKind.UndefinedKeyword);
      return hasUndef && !hasNull;
    }
    return false;
  };

  const isNullOnlyTypeNode = (node: ts.TypeNode | undefined): boolean => {
    if (!node) return false;
    if (ts.isParenthesizedTypeNode(node)) return isNullOnlyTypeNode(node.type);
    if (ts.isUnionTypeNode(node)) {
      const hasNull = node.types.some((m) => m.kind === ts.SyntaxKind.NullKeyword || (ts.isLiteralTypeNode(m) && m.literal.kind === ts.SyntaxKind.NullKeyword));
      const hasUndef = node.types.some((m) => m.kind === ts.SyntaxKind.UndefinedKeyword);
      return hasNull && !hasUndef;
    }
    return false;
  };

  interface Sig {
    params: ParamMeta[];
    paramNodes: readonly ts.ParameterDeclaration[];
    defaultInits: (ts.Expression | undefined)[];
    protoFreeStringParams: Set<string>;
    closedStringParams: Map<string, ReadonlySet<string>>;
    undefOnlyParams: Set<string>;
    nullOnlyParams: Set<string>;
    annotatedReturn: LeanType | undefined;
    returnUndefOnly: boolean;
    returnNullOnly: boolean;
    isVoidEffect: boolean;
    inExcept: boolean;
    usesWorldState?: boolean;
    abstractWorldFn?: string;
    returnType?: LeanType;
    abstractParams?: ParamMeta[];
    dtsMutatedTypes?: LeanType[];
    dtsReturnedNonPrimTypes?: LeanType[];
    hasAnyDtsCall?: boolean;
    pureReadTypes?: LeanType[];
  }
  const canThrowFns = new Set<string>();
  const tryFns = new Set<string>();
  const computeFnHasTry = (name: string, seen: Set<string> = new Set()): boolean => {
    if (tryFns.has(name)) return true;
    if (seen.has(name)) return false;
    seen.add(name);
    const fn = fnLikes.get(name);
    if (!fn) return false;
    if (nodeContainsTry(fn.body)) {
      tryFns.add(name);
      return true;
    }
    for (const c of calleesOf(fn)) {
      if (computeFnHasTry(c, seen)) {
        tryFns.add(name);
        return true;
      }
    }
    return false;
  };
  for (const name of order) computeFnHasTry(name);
  const sigs = new Map<string, Sig>();
  const sigErrors = new Map<string, TranslateError>();
  const buildFnSig = (name: string, fn: FnLike, tpBindings: Map<string, LeanType>): Sig =>
    withModule(fn.mod, () =>
      withTypeParams(tpBindings, () => {
        const defaultInits: (ts.Expression | undefined)[] = [];
        const protoFreeStringParams = new Set<string>();
        const closedStringParams = new Map<string, ReadonlySet<string>>();
        const undefOnlyParams = new Set<string>();
        const nullOnlyParams = new Set<string>();
        const earlierParams = new Map<string, LeanType>();
        const params: ParamMeta[] = fn.params.map((p, idx) => {
          if (p.dotDotDotToken) fail(p, `rest parameters are not supported (parameter of '${name}')`);
          if (ts.isIdentifier(p.name)) {
            const pName = p.name;
            const baseT = annotationType(p.type, `parameter '${pName.text}' of '${name}'`, p)
              ?? (p.initializer ? inferDefaultParamType(p.initializer, earlierParams, new Set(), currentMod.typeEnv, currentMod) : undefined);
            if (!baseT) return fail(p, `parameter '${pName.text}' of '${name}' needs an explicit type annotation`);
            defaultInits.push(p.initializer);
            const pTypeNullab = p.type ? typeNodeNullability(p.type, currentMod.typeEnv) : { hasNull: false, hasUndef: false };
            const paramT =
              p.initializer && pTypeNullab.hasNull && isOptionType(baseT) && baseT.elem !== "TsErr"
                ? nullishType(baseT.elem)
                : (p.initializer || p.questionToken) && !isOptionType(baseT) && baseT !== "TsErr"
                  ? optionType(baseT)
                  : baseT;
            if (baseT === "String" && isProtoFreeStringType(p.type)) {
              protoFreeStringParams.add(pName.text);
            }
            if (baseT === "String" && !p.questionToken && !p.initializer) {
              const closedKeys = extractClosedStringUnion(p.type, currentMod.typeEnv);
              if (closedKeys && closedKeys.length > 0) {
                closedStringParams.set(pName.text, new Set(closedKeys));
              }
            }
            if (isOptionType(paramT) && ((p.questionToken && !isOptionType(baseT)) || isUndefOnlyTypeNode(p.type))) {
              undefOnlyParams.add(pName.text);
            }
            if (isOptionType(paramT) && !p.questionToken && !p.initializer && isNullOnlyTypeNode(p.type)) {
              nullOnlyParams.add(pName.text);
            }
            if (isNullishType(paramT) && p.initializer) {
              nullOnlyParams.add(pName.text);
            }
            const inScopeT =
              p.initializer && isOptionType(paramT)
                ? paramT.elem
                : p.initializer && isNullishType(paramT)
                  ? optionType(paramT.elem)
                  : paramT;
            earlierParams.set(pName.text, inScopeT);
            return { tsName: pName.text, leanName: leanIdent(pName.text), type: paramT };
          }
          if (ts.isObjectBindingPattern(p.name) || ts.isArrayBindingPattern(p.name)) {
            const t = annotationType(p.type, `destructured parameter #${idx + 1} of '${name}'`, p);
            if (!t) return fail(p, `destructured parameter #${idx + 1} of '${name}' needs an explicit type annotation`);
            const isEmptyDefault = p.initializer && ts.isObjectLiteralExpression(p.initializer) && p.initializer.properties.length === 0;
            if (p.initializer && !isEmptyDefault) {
              fail(p, `default parameter values on destructured parameters are not supported (parameter of '${name}')`);
            }
            defaultInits.push(isEmptyDefault ? p.initializer : undefined);
            const synth = `param_${idx}`;
            const paramT = isEmptyDefault && !isOptionType(t) ? optionType(t) : t;
            if (ts.isObjectBindingPattern(p.name) && isRecordType(t)) {
              for (const el of p.name.elements) {
                if (el.dotDotDotToken || !ts.isIdentifier(el.name)) continue;
                const fnm = el.propertyName
                  ? (ts.isIdentifier(el.propertyName) || ts.isStringLiteral(el.propertyName) ? el.propertyName.text : undefined)
                  : el.name.text;
                const fld = fnm ? t.fields.find((f) => f.name === fnm) : undefined;
                if (!fld) continue;
                const bindT =
                  el.initializer && isOptionType(fld.type) && fld.nullability === "undef"
                    ? fld.type.elem
                    : el.initializer && isNullishType(fld.type)
                      ? optionType(fld.type.elem)
                      : fld.type;
                earlierParams.set(el.name.text, bindT);
              }
            }
            return { tsName: synth, leanName: synth, type: paramT };
          }
          return fail(p, `parameter of '${name}' must be an identifier or destructuring pattern`);
        });
        const seen = new Set<string>();
        for (const p of params) {
          if (seen.has(p.tsName)) fail(fn.node, `duplicate parameter '${p.tsName}' in '${name}'`);
          seen.add(p.tsName);
        }
        const rawRet = annotationType(fn.returnTypeNode, `return type of '${name}'`, fn.node);
        const hasTryOrThrow = nodeContainsTryOrThrow(fn.body);
        const callsThrowing = calleesOf(fn).some((c) => canThrowFns.has(c) || genericCanThrow.has(c));
        const hasThrowingParam = params.some((p) => typeContainsExcept(p.type));
        const inExcept = useExceptions && (name === entryName || hasTryOrThrow || callsThrowing || hasThrowingParam);
        if (inExcept && fn.isAsync) {
          fail(fn.node, "'try'/'catch'/'throw' inside async functions is not yet modelled in the Lean subset");
        }
        const isVoidThrower = inExcept && !fn.isAsync && rawRet === "Unit" && !params.some((p) => typeContainsWorld(p.type));
        const isVoidEffect = !fn.isAsync && rawRet === "Unit" && !isVoidThrower;
        if (inExcept && (isVoidEffect || params.some((p) => typeContainsWorld(p.type)))) {
          fail(fn.node, "'try'/'catch'/'throw' combined with void-effect functions/callbacks is not yet modelled in the Lean subset");
        }
        if (inExcept) canThrowFns.add(name);
        if (isVoidEffect) {
          params.push({ tsName: WORLD_VAR, leanName: WORLD_VAR, type: WORLD_TYPE });
        }
        return {
          params,
          paramNodes: fn.params,
          defaultInits,
          protoFreeStringParams,
          closedStringParams,
          undefOnlyParams,
          nullOnlyParams,
          annotatedReturn: isVoidEffect ? WORLD_TYPE : inExcept && rawRet ? exceptType(rawRet) : rawRet,
          returnUndefOnly: isUndefOnlyTypeNode(fn.returnTypeNode),
          returnNullOnly: isNullOnlyTypeNode(fn.returnTypeNode),
          isVoidEffect,
          inExcept,
        };
      }),
    );

  for (const name of order) {
    const fn = fnLikes.get(name)!;
    const tpBindings = name === entryName ? entryTypeParams : new Map<string, LeanType>();
    try {
      sigs.set(name, buildFnSig(name, fn, tpBindings));
    } catch (e) {
      if (e instanceof TranslateError && name !== entryName && fn.mod !== rootMod) {
        sigErrors.set(name, e);
      } else {
        throw e;
      }
    }
  }

  // ---- helpers -------------------------------------------------------------
  let libCounter = 0;
  const freshVar = (base: string, env: Map<string, LeanType>): string => {
    for (;;) {
      const cand = `${base}${++libCounter}`;
      if (!env.has(cand) && !fnLikes.has(cand) && !currentMod.imports.has(cand)) return cand;
    }
  };

  const defaultCode = (t: LeanType): string | undefined => {
    if (t === "Int") return "0";
    if (t === "Bool") return "false";
    if (t === "String") return `""`;
    if (isProdType(t)) {
      const a = defaultCode(t.fst);
      const b = defaultCode(t.snd);
      return a !== undefined && b !== undefined ? `(${a}, ${b})` : undefined;
    }
    if (isListType(t)) return "[]";
    if (isOptionType(t)) return "none";
    if (isAsyncType(t)) {
      const d = defaultCode(t.elem);
      return d !== undefined ? `(TsAsync.sync ${d})` : undefined;
    }
    if (isRecordType(t)) {
      const parts: string[] = [];
      for (const f of t.fields) {
        const d = defaultCode(f.type);
        if (d === undefined) return undefined;
        parts.push(d);
      }
      return tupleExpr(parts);
    }
    return undefined;
  };

  const liftToTsErr = (code: string, type: LeanType, at: ts.Node): string => {
    if (type === "TsErr") return code;
    if (type === "TsError") return `(TsErr.errObj ${code}.1 ${code}.2.1 ${code}.2.2)`;
    if (type === "String") return `(TsErr.strVal ${code})`;
    if (type === "Int") return `(TsErr.intVal ${code})`;
    if (type === "Bool") return `(TsErr.boolVal ${code})`;
    if (isOptionType(type)) {
      return fail(at, `cannot convert nullable value of type ${leanTypeCode(type)} to unknown/thrown error because Option does not distinguish null from undefined`);
    }
    return fail(at, `cannot convert value of type ${leanTypeCode(type)} to TsErr / unknown`);
  };

  const isWorldExceptType = (t: LeanType): t is Extract<LeanType, { kind: "prod" }> =>
    isWorldValType(t) && isExceptType(t.snd);

  const liftToExceptExpr = (e: TypedExpr): TypedExpr => {
    if (isWorldExceptType(e.type)) return e;
    if (isWorldValType(e.type)) {
      return bindWorld(e, new Map(), (c, t) => ({ code: `(Except.ok ${c})`, type: exceptType(t) }));
    }
    return isExceptType(e.type) ? e : { code: `(Except.ok ${e.code})`, type: exceptType(e.type) };
  };

  const liftToWorldVal = (e: TypedExpr): TypedExpr =>
    isWorldValType(e.type)
      ? e
      : {
        code: `(${WORLD_VAR}, ${e.code})`,
        type: worldValType(e.type),
        ...(e.undefOnly ? { undefOnly: true } : {}),
        ...(e.nullOnly ? { nullOnly: true } : {}),
      };

  const liftToWorldExcept = (e: TypedExpr): TypedExpr => {
    if (isWorldExceptType(e.type)) return e;
    if (isExceptType(e.type)) {
      return {
        code: `(${WORLD_VAR}, ${e.code})`,
        type: worldValType(e.type),
        ...(e.undefOnly ? { undefOnly: true } : {}),
        ...(e.nullOnly ? { nullOnly: true } : {}),
      };
    }
    if (isWorldValType(e.type)) {
      return bindWorld(e, new Map(), (c, t) => ({
        code: `(Except.ok ${c})`,
        type: exceptType(t),
        ...(e.undefOnly ? { undefOnly: true } : {}),
        ...(e.nullOnly ? { nullOnly: true } : {}),
      }));
    }
    return {
      code: `(${WORLD_VAR}, Except.ok ${e.code})`,
      type: worldValType(exceptType(e.type)),
      ...(e.undefOnly ? { undefOnly: true } : {}),
      ...(e.nullOnly ? { nullOnly: true } : {}),
    };
  };

  /** Sequence a world-state-threading expression `e : TsWorld × T` before `body` (preserving pure fast-path). */
  const bindWorld = (
    e: TypedExpr,
    env: Map<string, LeanType>,
    body: (code: string, type: LeanType) => TypedExpr,
  ): TypedExpr => {
    if (!isWorldValType(e.type)) return body(e.code, e.type);
    const p = freshVar("wRes", env);
    const v = freshVar("wVal", env);
    const inner = liftToWorldVal(body(v, e.type.snd));
    return {
      code: `(let ${p} : ${leanTypeCode(e.type)} := ${e.code}; let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := ${p}.1; let ${v} : ${leanTypeCode(e.type.snd)} := ${p}.2; ${inner.code})`,
      type: inner.type,
      ...(inner.undefOnly ? { undefOnly: true } : {}),
      ...(inner.nullOnly ? { nullOnly: true } : {}),
    };
  };

  /** Sequence a potentially throwing or world-threading expression `e` before `body` (preserving pure fast-path). */
  const bindExcept = (
    e: TypedExpr,
    env: Map<string, LeanType>,
    body: (code: string, type: LeanType) => TypedExpr,
  ): TypedExpr => {
    if (isWorldExceptType(e.type)) {
      const exInner = e.type.snd as ExceptLeanType;
      const p = freshVar("wRes", env);
      const errV = freshVar("exErr", env);
      const v = freshVar("exV", env);
      const inner = liftToWorldExcept(body(v, exInner.elem));
      return {
        code: `(let ${p} : ${leanTypeCode(e.type)} := ${e.code}; let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := ${p}.1; match ${p}.2 with | .error ${errV} => (${WORLD_VAR}, Except.error ${errV}) | .ok ${v} => ${inner.code})`,
        type: inner.type,
        ...(inner.undefOnly ? { undefOnly: true } : {}),
        ...(inner.nullOnly ? { nullOnly: true } : {}),
      };
    }
    if (isWorldValType(e.type)) return bindWorld(e, env, body);
    if (!isExceptType(e.type)) return body(e.code, e.type);
    const v = freshVar("exV", env);
    const rawInner = body(v, e.type.elem);
    if (isWorldValType(rawInner.type)) {
      const errV = freshVar("exErr", env);
      const wrapped = liftToWorldExcept(rawInner);
      return {
        code: `(match ${e.code} with | .error ${errV} => (${WORLD_VAR}, Except.error ${errV}) | .ok ${v} => ${wrapped.code})`,
        type: wrapped.type,
      };
    }
    const inner = liftToExceptExpr(rawInner);
    if (inner.code === `(Except.ok ${v})` && sameLeanType(inner.type, e.type)) {
      return e;
    }
    return {
      code: `(Except.bind ${e.code} (fun (${v} : ${leanTypeCode(e.type.elem)}) => ${inner.code}))`,
      type: inner.type,
    };
  };

  /** Sequence a list of expressions in exact left-to-right JS evaluation order. */
  const bindExceptList = (
    exprs: TypedExpr[],
    env: Map<string, LeanType>,
    body: (codes: string[], types: LeanType[]) => TypedExpr,
  ): TypedExpr => {
    const go = (idx: number, codes: string[], types: LeanType[]): TypedExpr => {
      if (idx >= exprs.length) return body(codes, types);
      const cur = exprs[idx]!;
      return bindExcept(cur, env, (c, t) => go(idx + 1, [...codes, c], [...types, t]));
    };
    return go(0, [], []);
  };

  const coerceExpr = (
    expr: TypedExpr,
    target: LeanType,
    at: ts.Node,
    context: string,
    allowWidthProj = false,
  ): TypedExpr => {
    if (sameLeanType(expr.type, target)) return expr;
    if (isNullishLitType(expr.type)) {
      if (isNullishType(target)) return { code: expr.code, type: target };
      if (isExceptType(target) && isNullishType(target.elem)) return { code: `(Except.ok ${expr.code})`, type: target };
      if (isWorldValType(target) && isNullishType(target.snd)) return { code: `(${WORLD_VAR}, ${expr.code})`, type: target };
      if (isWorldValType(target) && isExceptType(target.snd) && isNullishType(target.snd.elem)) {
        return { code: `(${WORLD_VAR}, Except.ok ${expr.code})`, type: target };
      }
      if (expr.code === "TsNullish.nullVal" || expr.code === "TsNullish.undefVal") {
        if (isOptionType(target)) return { code: "none", type: target };
        if (isExceptType(target) && isOptionType(target.elem)) return { code: "(Except.ok none)", type: target };
        if (isWorldValType(target) && isOptionType(target.snd)) return { code: `(${WORLD_VAR}, none)`, type: target };
        if (isWorldValType(target) && isExceptType(target.snd) && isOptionType(target.snd.elem)) {
          return { code: `(${WORLD_VAR}, Except.ok none)`, type: target };
        }
      }
    }
    if (isExceptType(expr.type) && isNullishLitType(expr.type.elem) && isExceptType(target) && isNullishType(target.elem)) {
      return { code: expr.code, type: target };
    }
    if (isWorldValType(expr.type) && isNullishLitType(expr.type.snd) && isWorldValType(target) && isNullishType(target.snd)) {
      return { code: expr.code, type: target };
    }
    if (isNullishType(target)) {
      if (sameLeanType(expr.type, target.elem)) {
        return { code: `(TsNullish.val ${expr.code})`, type: target };
      }
      if (isOptionType(expr.type) && sameLeanType(expr.type.elem, target.elem)) {
        if (expr.undefOnly && !expr.nullOnly) {
          return { code: `(Option.elim ${expr.code} TsNullish.undefVal TsNullish.val)`, type: target };
        }
        if (expr.nullOnly && !expr.undefOnly) {
          return { code: `(Option.elim ${expr.code} TsNullish.nullVal TsNullish.val)`, type: target };
        }
        return fail(at, `${context}: cannot lift nullable Option value with ambiguous null-vs-undefined kind into TsNullish (add an explicit return type annotation)`);
      }
    }
    if (isTypeofUnionType(target)) {
      const bi = target.branches.findIndex((b) => sameLeanType(b.type, expr.type));
      if (bi !== -1) {
        return { code: taggedUnionInj(bi, target.branches.length, expr.code), type: target };
      }
    }
    if (
      allowWidthProj &&
      isRecordType(expr.type) &&
      isRecordType(target) &&
      !isOpenRecordType(target) &&
      expr.type.fields.length > target.fields.length
    ) {
      const srcFields = expr.type.fields;
      const projIndices: number[] = [];
      let allMatch = true;
      for (const tf of target.fields) {
        const idx = srcFields.findIndex((sf) => sf.name === tf.name && sameLeanType(sf.type, tf.type));
        if (idx < 0) {
          allMatch = false;
          break;
        }
        projIndices.push(idx);
      }
      if (allMatch) {
        const tmp = freshVar("recProj", new Map());
        const projCodes = projIndices.map((idx) => tupleProj(tmp, idx, srcFields.length));
        return {
          code: `(let ${tmp} : ${leanTypeCode(expr.type)} := ${expr.code}; ${tupleExpr(projCodes)})`,
          type: target,
        };
      }
    }
    if (isNeverType(expr.type)) return { code: expr.code, type: target };
    if (isExceptType(expr.type) && isNeverType(expr.type.elem) && isExceptType(target)) {
      return { code: expr.code, type: target };
    }
    if (isTryExceptType(expr.type) && isNeverType(expr.type.ok) && isTryExceptType(target) && sameLeanType(expr.type.state, target.state)) {
      return { code: expr.code, type: target };
    }
    if (isOutcomeType(expr.type) && isNeverType(expr.type.ret) && isOutcomeType(target) && sameLeanType(expr.type.state, target.state)) {
      return { code: expr.code, type: target };
    }
    if (target === "TsErr" && (expr.type === "TsError" || expr.type === "String" || expr.type === "Int" || expr.type === "Bool")) {
      return { code: liftToTsErr(expr.code, expr.type, at), type: "TsErr" };
    }
    if (
      isOptionType(target) &&
      sameLeanType(expr.type, target.elem) &&
      !(isOpaqueType(expr.type) && (expr.type.name === "any" || expr.type.name === "unknown"))
    ) {
      return { code: `(some ${expr.code})`, type: target };
    }
    if (isAsyncType(target) && sameLeanType(expr.type, target.elem)) {
      return { code: `(TsAsync.sync ${expr.code})`, type: target };
    }
    if (isFunType(target) && isFunType(expr.type) && sameLeanType(expr.type.dom, target.dom) && isExceptType(target.cod) && !isExceptType(expr.type.cod)) {
      const p = freshVar("fnP", new Map());
      const inner = coerceExpr({ code: `(${expr.code} ${p})`, type: expr.type.cod }, target.cod, at, context);
      return { code: `(fun (${p} : ${leanTypeCode(target.dom)}) => ${inner.code})`, type: target };
    }
    if (
      isOpaqueType(expr.type) &&
      expr.type.name === "any" &&
      isOpaqueType(target) &&
      genericTypeParamOpaques.has(target.name)
    ) {
      const castFn = requireCastParam(expr.type, target);
      return { code: `(${castFn} ${expr.code})`, type: target };
    }
    if (isWorldValType(expr.type) && !isWorldValType(target)) {
      return bindWorld(expr, new Map(), (c, t) =>
        coerceExpr({ code: c, type: t, undefOnly: expr.undefOnly, nullOnly: expr.nullOnly }, target, at, context),
      );
    }
    if (!isWorldValType(expr.type) && isWorldValType(target)) {
      const coerced = coerceExpr(expr, target.snd, at, context);
      return { code: `(${WORLD_VAR}, ${coerced.code})`, type: target };
    }
    if (isWorldValType(expr.type) && isWorldValType(target)) {
      if (isExceptType(expr.type.snd) && isNeverType(expr.type.snd.elem) && isExceptType(target.snd)) {
        return { code: expr.code, type: target };
      }
      return bindWorld(expr, new Map(), (c, t) =>
        coerceExpr({ code: c, type: t, undefOnly: expr.undefOnly, nullOnly: expr.nullOnly }, target.snd, at, context),
      );
    }
    if (isExceptType(target)) {
      if (isExceptType(expr.type)) {
        const v = freshVar("exC", new Map());
        const coercedInner = coerceExpr({ code: v, type: expr.type.elem, undefOnly: expr.undefOnly, nullOnly: expr.nullOnly }, target.elem, at, context);
        if (coercedInner.code === v) return { code: expr.code, type: target };
        return {
          code: `(Except.bind ${expr.code} (fun (${v} : ${leanTypeCode(expr.type.elem)}) => (Except.ok ${coercedInner.code})))`,
          type: target,
        };
      }
      const coerced = coerceExpr(expr, target.elem, at, context);
      return { code: `(Except.ok ${coerced.code})`, type: target };
    }
    return fail(at, `${context}: expected ${leanTypeCode(target)}, got ${leanTypeCode(expr.type)}`);
  };

  /** Unify two branch types (e.g. T and Option T, T and TsAsync T, T and Except TsErr T, or never). */
  const unifyBranches = (a: TypedExpr, b: TypedExpr, at: ts.Node, what: string): [TypedExpr, TypedExpr] => {
    if (sameLeanType(a.type, b.type)) return [a, b];
    if (isNeverType(a.type)) return [{ code: a.code, type: b.type }, b];
    if (isNeverType(b.type)) return [a, { code: b.code, type: a.type }];
    if (isNullishLitType(a.type) && isNullishLitType(b.type)) {
      // Both branches are null/undefined literals with no concrete type yet; keep a sentinel so
      // it is rejected if no concrete non-nullish branch ever appears, or lifted cleanly once one does.
      return [a, b];
    }
    if (isNullishLitType(a.type) && !isNullishLitType(b.type)) {
      const hasUnambiguousOptKind = Boolean(b.undefOnly) !== Boolean(b.nullOnly);
      const liftNullish = (inner: LeanType): LeanType => {
        if (isNullishType(inner)) return inner;
        if (isOptionType(inner)) {
          if (!hasUnambiguousOptKind) {
            return fail(at, `${what}: cannot infer nullable return type mixing 'null'/'undefined' with an Option value whose nullish kind is ambiguous (add an explicit return type annotation)`);
          }
          return nullishType(inner.elem);
        }
        return nullishType(inner);
      };
      if (isWorldValType(b.type)) {
        const wTarget = isExceptType(b.type.snd)
          ? worldValType(exceptType(liftNullish(b.type.snd.elem)))
          : worldValType(liftNullish(b.type.snd));
        return [coerceExpr(a, wTarget, at, what), coerceExpr(b, wTarget, at, what)];
      }
      if (isExceptType(b.type)) {
        const exTarget = exceptType(liftNullish(b.type.elem));
        return [coerceExpr(a, exTarget, at, what), coerceExpr(b, exTarget, at, what)];
      }
      const target = liftNullish(b.type);
      return [coerceExpr(a, target, at, what), coerceExpr(b, target, at, what)];
    }
    if (isNullishLitType(b.type) && !isNullishLitType(a.type)) {
      const [rb, ra] = unifyBranches(b, a, at, what);
      return [ra, rb];
    }
    if (isExceptType(a.type) && isNullishLitType(a.type.elem) && isExceptType(b.type) && !isNullishLitType(b.type.elem)) {
      const inner = b.type.elem;
      const lifted = isNullishType(inner)
        ? inner
        : isOptionType(inner)
        ? ((Boolean(b.undefOnly) !== Boolean(b.nullOnly)) ? nullishType(inner.elem) : fail(at, `${what}: cannot infer nullable return type mixing 'null'/'undefined' with an Option value whose nullish kind is ambiguous (add an explicit return type annotation)`))
        : nullishType(inner);
      const exTarget = exceptType(lifted);
      return [{ code: a.code, type: exTarget }, coerceExpr(b, exTarget, at, what)];
    }
    if (isExceptType(b.type) && isNullishLitType(b.type.elem) && isExceptType(a.type) && !isNullishLitType(a.type.elem)) {
      const [rb, ra] = unifyBranches(b, a, at, what);
      return [ra, rb];
    }
    if (isWorldValType(a.type) && isNullishLitType(a.type.snd) && !isNullishLitType(isWorldValType(b.type) ? b.type.snd : b.type)) {
      const bInner = isWorldValType(b.type) ? b.type.snd : b.type;
      const lifted = isNullishType(bInner)
        ? bInner
        : isOptionType(bInner)
        ? ((Boolean(b.undefOnly) !== Boolean(b.nullOnly)) ? nullishType(bInner.elem) : fail(at, `${what}: cannot infer nullable return type mixing 'null'/'undefined' with an Option value whose nullish kind is ambiguous (add an explicit return type annotation)`))
        : nullishType(bInner);
      const wTarget = worldValType(lifted);
      return [{ code: a.code, type: wTarget }, coerceExpr(b, wTarget, at, what)];
    }
    if (isWorldValType(b.type) && isNullishLitType(b.type.snd) && !isNullishLitType(isWorldValType(a.type) ? a.type.snd : a.type)) {
      const [rb, ra] = unifyBranches(b, a, at, what);
      return [ra, rb];
    }
    if (isNullishType(a.type) && !isNullishType(b.type)) {
      if (isWorldValType(b.type)) {
        const wTarget = worldValType(a.type);
        return [liftToWorldVal(a), coerceExpr(b, wTarget, at, what)];
      }
      if (isExceptType(b.type)) {
        const exTarget = exceptType(a.type);
        return [liftToExceptExpr(a), coerceExpr(b, exTarget, at, what)];
      }
      if (sameLeanType(b.type, a.type.elem) || (isOptionType(b.type) && sameLeanType(b.type.elem, a.type.elem))) {
        return [a, coerceExpr(b, a.type, at, what)];
      }
    }
    if (isNullishType(b.type) && !isNullishType(a.type)) {
      const [rb, ra] = unifyBranches(b, a, at, what);
      return [ra, rb];
    }
    if (isExceptType(a.type) && isNeverType(a.type.elem) && isExceptType(b.type)) {
      return [{ code: a.code, type: b.type }, b];
    }
    if (isExceptType(b.type) && isNeverType(b.type.elem) && isExceptType(a.type)) {
      return [a, { code: b.code, type: a.type }];
    }
    if (isTryExceptType(a.type) && isTryExceptType(b.type) && sameLeanType(a.type.state, b.type.state)) {
      if (isNeverType(a.type.ok)) return [{ code: a.code, type: b.type }, b];
      if (isNeverType(b.type.ok)) return [a, { code: b.code, type: a.type }];
    }
    if (isOutcomeType(a.type) && isOutcomeType(b.type) && sameLeanType(a.type.state, b.type.state)) {
      if (isNeverType(a.type.ret)) return [{ code: a.code, type: b.type }, b];
      if (isNeverType(b.type.ret)) return [a, { code: b.code, type: a.type }];
    }
    if (isWorldValType(a.type) && !isWorldValType(b.type)) {
      return unifyBranches(a, liftToWorldVal(b), at, what);
    }
    if (isWorldValType(b.type) && !isWorldValType(a.type)) {
      return unifyBranches(liftToWorldVal(a), b, at, what);
    }
    if (isWorldValType(a.type) && isWorldValType(b.type)) {
      if (isExceptType(a.type.snd) && isNeverType(a.type.snd.elem)) {
        const tgt = isExceptType(b.type.snd) ? b.type : worldValType(exceptType(b.type.snd));
        return [{ code: a.code, type: tgt }, isExceptType(b.type.snd) ? b : coerceExpr(b, tgt, at, what)];
      }
      if (isExceptType(b.type.snd) && isNeverType(b.type.snd.elem)) {
        const tgt = isExceptType(a.type.snd) ? a.type : worldValType(exceptType(a.type.snd));
        return [isExceptType(a.type.snd) ? a : coerceExpr(a, tgt, at, what), { code: b.code, type: tgt }];
      }
      if (isExceptType(a.type.snd) && !isExceptType(b.type.snd)) {
        return unifyBranches(a, coerceExpr(b, worldValType(exceptType(b.type.snd)), at, what), at, what);
      }
      if (isExceptType(b.type.snd) && !isExceptType(a.type.snd)) {
        return unifyBranches(coerceExpr(a, worldValType(exceptType(a.type.snd)), at, what), b, at, what);
      }
      if (isExceptType(a.type.snd) && isExceptType(b.type.snd)) {
        if (isOptionType(a.type.snd.elem) && sameLeanType(b.type.snd.elem, a.type.snd.elem.elem)) {
          return [a, coerceExpr(b, a.type, at, what)];
        }
        if (isOptionType(b.type.snd.elem) && sameLeanType(a.type.snd.elem, b.type.snd.elem.elem)) {
          return [coerceExpr(a, b.type, at, what), b];
        }
        if (
          isNullishType(a.type.snd.elem) &&
          (sameLeanType(b.type.snd.elem, a.type.snd.elem.elem) ||
            (isOptionType(b.type.snd.elem) && sameLeanType(b.type.snd.elem.elem, a.type.snd.elem.elem)))
        ) {
          return [a, coerceExpr(b, a.type, at, what)];
        }
        if (
          isNullishType(b.type.snd.elem) &&
          (sameLeanType(a.type.snd.elem, b.type.snd.elem.elem) ||
            (isOptionType(a.type.snd.elem) && sameLeanType(a.type.snd.elem.elem, b.type.snd.elem.elem)))
        ) {
          return [coerceExpr(a, b.type, at, what), b];
        }
      }
      if (isOptionType(a.type.snd) && sameLeanType(b.type.snd, a.type.snd.elem)) {
        return [a, coerceExpr(b, a.type, at, what)];
      }
      if (isOptionType(b.type.snd) && sameLeanType(a.type.snd, b.type.snd.elem)) {
        return [coerceExpr(a, b.type, at, what), b];
      }
      if (
        isNullishType(a.type.snd) &&
        (sameLeanType(b.type.snd, a.type.snd.elem) ||
          (isOptionType(b.type.snd) && sameLeanType(b.type.snd.elem, a.type.snd.elem)))
      ) {
        return [a, coerceExpr(b, a.type, at, what)];
      }
      if (
        isNullishType(b.type.snd) &&
        (sameLeanType(a.type.snd, b.type.snd.elem) ||
          (isOptionType(a.type.snd) && sameLeanType(a.type.snd.elem, b.type.snd.elem)))
      ) {
        return [coerceExpr(a, b.type, at, what), b];
      }
    }
    if (isExceptType(a.type) && !isExceptType(b.type)) {
      if (isNeverType(a.type.elem)) {
        const target = exceptType(b.type);
        return [{ code: a.code, type: target }, { code: `(Except.ok ${b.code})`, type: target }];
      }
      return unifyBranches(a, { code: `(Except.ok ${b.code})`, type: exceptType(b.type) }, at, what);
    }
    if (isExceptType(b.type) && !isExceptType(a.type)) {
      if (isNeverType(b.type.elem)) {
        const target = exceptType(a.type);
        return [{ code: `(Except.ok ${a.code})`, type: target }, { code: b.code, type: target }];
      }
      return unifyBranches({ code: `(Except.ok ${a.code})`, type: exceptType(a.type) }, b, at, what);
    }
    if (isExceptType(a.type) && isExceptType(b.type)) {
      if (isOptionType(a.type.elem) && sameLeanType(b.type.elem, a.type.elem.elem)) {
        return [a, coerceExpr(b, a.type, at, what)];
      }
      if (isOptionType(b.type.elem) && sameLeanType(a.type.elem, b.type.elem.elem)) {
        return [coerceExpr(a, b.type, at, what), b];
      }
      if (
        isNullishType(a.type.elem) &&
        (sameLeanType(b.type.elem, a.type.elem.elem) ||
          (isOptionType(b.type.elem) && sameLeanType(b.type.elem.elem, a.type.elem.elem)))
      ) {
        return [a, coerceExpr(b, a.type, at, what)];
      }
      if (
        isNullishType(b.type.elem) &&
        (sameLeanType(a.type.elem, b.type.elem.elem) ||
          (isOptionType(a.type.elem) && sameLeanType(a.type.elem.elem, b.type.elem.elem)))
      ) {
        return [coerceExpr(a, b.type, at, what), b];
      }
    }
    if (isOptionType(a.type) && sameLeanType(b.type, a.type.elem)) {
      return [a, { code: `(some ${b.code})`, type: a.type }];
    }
    if (isOptionType(b.type) && sameLeanType(a.type, b.type.elem)) {
      return [{ code: `(some ${a.code})`, type: b.type }, b];
    }
    if (isAsyncType(a.type) && sameLeanType(b.type, a.type.elem)) {
      return [a, { code: `(TsAsync.sync ${b.code})`, type: a.type }];
    }
    if (isAsyncType(b.type) && sameLeanType(a.type, b.type.elem)) {
      return [{ code: `(TsAsync.sync ${a.code})`, type: b.type }, b];
    }
    return fail(at, `${what} branches must have the same type (got ${leanTypeCode(a.type)} and ${leanTypeCode(b.type)})`);
  };

  interface TermCtx {
    argCodes: string[];
    argTypes: LeanType[];
    argNodes?: readonly ts.Expression[];
    env?: Map<string, LeanType>;
    sctx?: StmtCtx;
    inputVar?: string;
    inputType?: LeanType;
    ccVar?: string;
  }

  const isUndefOnlyExpr = (node: ts.Expression | undefined, env: Map<string, LeanType>, sctx?: StmtCtx): boolean => {
    if (!node) return false;
    let cur = node;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    if (ts.isIdentifier(cur)) {
      return Boolean(sctx?.undefOnlyVars?.has(cur.text) && !sctx.mutVars.has(cur.text));
    }
    if (ts.isElementAccessExpression(cur)) {
      const objRaw = ts.isIdentifier(cur.expression) ? env.get(cur.expression.text) : undefined;
      if (objRaw === "String") return true;
      if (objRaw && isListType(objRaw) && !isOptionType(objRaw.elem)) return true;
    }
    return false;
  };

  /** Soundly lower an exact JS runtime type/nullability predicate on any Lean type.
   *  Rejects `isUndefined` on potentially-`null` `Option T` and `isObject` on `FunLeanType`
   *  (ambiguous between JS functions and `Record<K, V>` maps). Zero custom axioms. */
  const emitRuntimeTypePred = (
    pred: RuntimeTypePredKind,
    argCode: string,
    argType: LeanType,
    argNode: ts.Expression | undefined,
    env: Map<string, LeanType>,
    sctx: StmtCtx | undefined,
    at: ts.Node,
  ): TypedExpr => {
    if (isOpaqueType(argType)) {
      const fnName = requireTypePredParam(pred, argType.name);
      return { code: `(${fnName} ${argCode})`, type: "Bool" };
    }
    if (isOptionType(argType)) {
      const elem = argType.elem;
      if (pred === "nil") {
        if (isOpaqueType(elem)) {
          const v = freshVar("optVal", env);
          const fnName = requireTypePredParam("nil", elem.name);
          return { code: `(Option.elim ${argCode} true (fun (${v} : ${leanTypeCode(elem)}) => (${fnName} ${v})))`, type: "Bool" };
        }
        return { code: `(${argCode}.isNone)`, type: "Bool" };
      }
      if (pred === "undefined") {
        if (!isUndefOnlyExpr(argNode, env, sctx)) {
          return fail(at, "'isUndefined' / 'typeof x === \"undefined\"' is unsound on nullable 'T | null' values because Option does not distinguish null from undefined");
        }
        if (isOpaqueType(elem)) {
          const v = freshVar("optVal", env);
          const fnName = requireTypePredParam("undefined", elem.name);
          return { code: `(Option.elim ${argCode} true (fun (${v} : ${leanTypeCode(elem)}) => (${fnName} ${v})))`, type: "Bool" };
        }
        return { code: `(${argCode}.isNone)`, type: "Bool" };
      }
      // For `object`, `string`, `number`, `boolean`: BOTH `null` and `undefined` yield `false`!
      const v = freshVar("optVal", env);
      const inner = emitRuntimeTypePred(pred, v, elem, undefined, env, sctx, at);
      if (inner.code === "true") return { code: `(${argCode}.isSome)`, type: "Bool" };
      if (inner.code === "false") return { code: "false", type: "Bool" };
      return { code: `(Option.elim ${argCode} false (fun (${v} : ${leanTypeCode(elem)}) => ${inner.code}))`, type: "Bool" };
    }
    if (isFunType(argType)) {
      if (pred === "object") {
        return fail(at, "'isObject' is not supported on function / Record<K, V> map types (ambiguous between JS function and plain object)");
      }
      return { code: "false", type: "Bool" };
    }
    if (isTypeofUnionType(argType)) {
      if (pred === "undefined" || pred === "nil") return { code: "false", type: "Bool" };
      const len = argType.branches.length;
      const arms = argType.branches
        .map((b, i) => `| ${taggedUnionPat(i, len, "_")} => ${b.tag === pred ? "true" : "false"}`)
        .join(" ");
      return { code: `(match ${argCode} with ${arms})`, type: "Bool" };
    }
    switch (pred) {
      case "undefined":
      case "nil":
        return { code: "false", type: "Bool" };
      case "string":
        return { code: argType === "String" ? "true" : "false", type: "Bool" };
      case "number":
        return { code: argType === "Int" ? "true" : "false", type: "Bool" };
      case "boolean":
        return { code: argType === "Bool" ? "true" : "false", type: "Bool" };
      case "object":
        if (
          isRecordType(argType) ||
          isListType(argType) ||
          isProdType(argType) ||
          isTaggedUnionType(argType) ||
          argType === "TsError" ||
          argType === "TsRegExpMatch"
        ) {
          return { code: "true", type: "Bool" };
        }
        if (argType === "Int" || argType === "String" || argType === "Bool") {
          return { code: "false", type: "Bool" };
        }
        return fail(at, `'isObject' is not supported on type ${leanTypeCode(argType)}`);
    }
  };

  const typeAtPath = (base: LeanType, path: number[], at: ts.Node, what: string): LeanType => {
    let t = base;
    for (const idx of path) {
      if (!isProdType(t)) return fail(at, `${what} projects component ${idx} of non-tuple type ${leanTypeCode(t)} in inferred definition`);
      if (idx === 0) t = t.fst;
      else if (idx === 1) t = t.snd;
      else return fail(at, `${what} projects out-of-range component ${idx} in inferred definition`);
    }
    return t;
  };

  const projectionCode = (base: string, path: number[]): string => {
    let code = base;
    for (const idx of path) code = idx === 0 ? `(${code}.1)` : `(${code}.2)`;
    return code;
  };

  const convertTerm = (term: Term, ctx: TermCtx, expected: LeanType | undefined, at: ts.Node): TypedExpr => {
    switch (term.k) {
      case "input": {
        if (!ctx.inputVar || !ctx.inputType) return fail(at, "inferred definition references an input outside a curried definition");
        return { code: projectionCode(ctx.inputVar, term.path), type: typeAtPath(ctx.inputType, term.path, at, "inferred input") };
      }
      case "data": {
        const base = ctx.argTypes[term.i];
        if (base === undefined) return fail(at, "inferred definition references a missing argument");
        return { code: projectionCode(ctx.argCodes[term.i]!, term.path), type: typeAtPath(base, term.path, at, "inferred argument") };
      }
      case "argFn": {
        const t = ctx.argTypes[term.i];
        if (t === undefined) return fail(at, "inferred definition references a missing argument");
        return { code: ctx.argCodes[term.i]!, type: t };
      }
      case "lit": {
        if (typeof term.v === "string") return { code: JSON.stringify(term.v), type: "String" };
        if (typeof term.v === "boolean") return { code: term.v ? "true" : "false", type: "Bool" };
        if (!Number.isInteger(term.v) || !Number.isSafeInteger(term.v)) return fail(at, `inferred literal ${term.v} is not an integer`);
        return { code: `${term.v}`, type: "Int" };
      }
      case "call": {
        const fc = convertTerm(term.fn, ctx, undefined, at);
        if (!isFunType(fc.type)) return fail(at, `inferred definition calls a non-function value of type ${leanTypeCode(fc.type)}`);
        const ac = convertTerm(term.arg, ctx, fc.type.dom, at);
        if (!sameLeanType(ac.type, fc.type.dom)) return fail(at, `inferred call argument has type ${leanTypeCode(ac.type)}, expected ${leanTypeCode(fc.type.dom)}`);
        return { code: `(${fc.code} ${ac.code})`, type: fc.type.cod };
      }
      case "concat": {
        const parts = term.parts.map((p) => {
          const c = convertTerm(p, ctx, "String", at);
          if (c.type === "String") return c.code;
          if (c.type === "Int" || c.type === "Bool") return `(toString ${c.code})`;
          return fail(at, `inferred string concatenation contains ${leanTypeCode(c.type)}`);
        });
        if (parts.length === 0) return { code: `""`, type: "String" };
        return { code: parts.reduce((acc, x) => `(${acc} ++ ${x})`), type: "String" };
      }
      case "array": {
        if (expected && isListType(expected)) {
          const elems = term.elems.map((e) => {
            const c = convertTerm(e, ctx, expected.elem, at);
            if (!sameLeanType(c.type, expected.elem)) return fail(at, `inferred array element has type ${leanTypeCode(c.type)}, expected ${leanTypeCode(expected.elem)}`);
            return c.code;
          });
          return { code: `[${elems.join(", ")}]`, type: expected };
        }
        if (expected && isProdType(expected)) {
          const comps = flattenProd(expected)!;
          if (term.elems.length !== comps.length) return fail(at, `inferred tuple has ${term.elems.length} components, expected ${comps.length}`);
          const elems = term.elems.map((e, i) => {
            const c = convertTerm(e, ctx, comps[i], at);
            if (!sameLeanType(c.type, comps[i]!)) return fail(at, `inferred tuple component ${i + 1} has type ${leanTypeCode(c.type)}, expected ${leanTypeCode(comps[i]!)}`);
            return c.code;
          });
          return { code: tupleExpr(elems), type: expected };
        }
        const elems = term.elems.map((e) => convertTerm(e, ctx, undefined, at));
        if (elems.length === 0) return fail(at, "inferred empty array has ambiguous type");
        if (elems.every((e) => sameLeanType(e.type, elems[0]!.type))) {
          return { code: `[${elems.map((e) => e.code).join(", ")}]`, type: listType(elems[0]!.type) };
        }
        return {
          code: tupleExpr(elems.map((e) => e.code)),
          type: tupleType(elems.map((e) => e.type)),
        };
      }
      case "intercalate": {
        if (!ctx.inputVar || !ctx.inputType || !isListType(ctx.inputType) || ctx.inputType.elem !== "String") {
          return fail(at, "inferred intercalate definition received a non-string-list input");
        }
        if (ctx.argTypes[term.sepIndex] !== "String") return fail(at, "inferred intercalate separator is not a string argument");
        let code = `(tsIntercalate ${ctx.argCodes[term.sepIndex]!} ${ctx.inputVar})`;
        if (term.prefix) code = `(${JSON.stringify(term.prefix)} ++ ${code})`;
        if (term.suffix) code = `(${code} ++ ${JSON.stringify(term.suffix)})`;
        return { code, type: "String" };
      }
      case "not": {
        const inner = convertTerm(term.inner, ctx, "Bool", at);
        if (inner.type !== "Bool") return fail(at, `inferred negation operand has type ${leanTypeCode(inner.type)}, expected Bool`);
        return { code: `(!${inner.code})`, type: "Bool" };
      }
      case "filter": {
        if (!ctx.inputVar || !ctx.inputType || !isListType(ctx.inputType)) {
          return fail(at, "inferred filter definition received a non-list input");
        }
        const predType = ctx.argTypes[term.predArg];
        const predCode = ctx.argCodes[term.predArg];
        if (!predType || !predCode || !isFunType(predType) || !sameLeanType(predType.dom, ctx.inputType.elem) || predType.cod !== "Bool") {
          return fail(at, "inferred filter predicate does not match input list element type");
        }
        return { code: `(List.filter ${predCode} ${ctx.inputVar})`, type: ctx.inputType };
      }
      case "boolComb": {
        if (!ctx.inputVar || !ctx.inputType) return fail(at, "inferred boolean combinator received no input");
        const calls: string[] = [];
        for (const i of term.fns) {
          const ft = ctx.argTypes[i];
          const fc = ctx.argCodes[i];
          if (!ft || !fc || !isFunType(ft) || !sameLeanType(ft.dom, ctx.inputType) || ft.cod !== "Bool") {
            return fail(at, `inferred boolean combinator argument ${i + 1} does not match (${leanTypeCode(ctx.inputType)} → Bool)`);
          }
          calls.push(`(${fc} ${ctx.inputVar})`);
        }
        if (calls.length === 0) return { code: term.op === "and" ? "true" : "false", type: "Bool" };
        const sep = term.op === "and" ? " && " : " || ";
        return { code: `(${calls.join(sep)})`, type: "Bool" };
      }
      case "intRange": {
        if (!ctx.inputVar || !ctx.inputType) return fail(at, "inferred range predicate received no input");
        if (ctx.argTypes[term.loArg] !== "Int" || ctx.argTypes[term.hiArg] !== "Int") {
          return fail(at, "inferred range predicate bounds must be Int");
        }
        const lo = ctx.argCodes[term.loArg]!;
        const hi = ctx.argCodes[term.hiArg]!;
        const loOp = term.loInc ? "≤" : "<";
        const hiOp = term.hiInc ? "≤" : "<";
        if (isCharCodeType(ctx.inputType)) {
          const cv = ctx.ccVar ?? `${ctx.inputVar}_val`;
          return { code: `(match ${ctx.inputVar} with | some ${cv} => (decide (${lo} ${loOp} ${cv}) && decide (${cv} ${hiOp} ${hi})) | none => false)`, type: "Bool" };
        }
        if (ctx.inputType !== "Int") return fail(at, `inferred range predicate expects Int input (got ${leanTypeCode(ctx.inputType)})`);
        return { code: `(decide (${lo} ${loOp} ${ctx.inputVar}) && decide (${ctx.inputVar} ${hiOp} ${hi}))`, type: "Bool" };
      }
      case "eqPred": {
        if (!ctx.inputVar || !ctx.inputType) return fail(at, "inferred equality predicate received no input");
        const valT = ctx.argTypes[term.valArg];
        const valCode = ctx.argCodes[term.valArg];
        if (!valT || !valCode) return fail(at, "inferred equality predicate is missing its comparison value");
        if (isCharCodeType(ctx.inputType) && valT === "Int") {
          const cv = ctx.ccVar ?? `${ctx.inputVar}_val`;
          return { code: `(match ${ctx.inputVar} with | some ${cv} => decide (${cv} = ${valCode}) | none => false)`, type: "Bool" };
        }
        if (!sameLeanType(ctx.inputType, valT)) {
          return fail(at, `inferred equality predicate expects ${leanTypeCode(valT)} input (got ${leanTypeCode(ctx.inputType)})`);
        }
        return { code: `(decide (${ctx.inputVar} = ${valCode}))`, type: "Bool" };
      }
      case "typePred": {
        const argCode = ctx.argCodes[term.argIndex];
        const argType = ctx.argTypes[term.argIndex];
        if (!argCode || !argType) return fail(at, "inferred type predicate is missing its argument");
        return emitRuntimeTypePred(
          term.pred,
          argCode,
          argType,
          ctx.argNodes?.[term.argIndex],
          ctx.env ?? new Map(),
          ctx.sctx,
          at,
        );
      }
    }
  };

  const emptyCtx: StmtCtx = { mutVars: new Set(), mutArrays: new Set(), unaliasedArrays: new Set(), inAsync: false };
  interface PointFreeFn {
    name: string;
    leanName: string;
    init: ts.Expression;
    type: LeanType;
    node: ts.Node;
  }
  const pointFreeFns = new Map<string, PointFreeFn>();
  let specializeCharCodeHelper!: (
    name: string,
    ccMask: boolean[],
    at: ts.Node,
  ) => { leanName: string; params: ParamMeta[]; returnType: LeanType; abstractParams?: ParamMeta[] };
  let specializePointFreeCharCode!: (
    name: string,
    at: ts.Node,
  ) => { leanName: string; type: FunLeanType };
  let specializeGenericHelper!: (
    canon: string,
    tpBindings: Map<string, LeanType>,
    at: ts.Node,
  ) => { leanName: string; params: ParamMeta[]; returnType: LeanType; abstractParams: ParamMeta[] };

  const isLocalPureHelper = (name: string, env: Map<string, LeanType>): boolean =>
    name !== entryName &&
    fnLikes.has(name) &&
    sigs.has(name) &&
    !env.has(name) &&
    !globals.has(name) &&
    !sigs.get(name)!.isVoidEffect &&
    !fnLikes.get(name)!.isAsync;

  const isCharCodeParamCandidate = (sig: Sig, i: number, argType: LeanType): boolean =>
    isCharCodeType(argType) &&
    sig.params[i]!.type === "Int" &&
    ts.isIdentifier(sig.paramNodes[i]!.name) &&
    !sig.defaultInits[i];

  const isCharCodePredType = (t: LeanType | undefined): t is FunLeanType =>
    t !== undefined && isFunType(t) && isCharCodeType(t.dom) && t.cod === "Bool";

  let currentDtsNonPrimCalls: { callNode: ts.Node; argType: LeanType }[] | undefined;
  let currentDtsReturnedNonPrims: { callNode: ts.Node; retType: LeanType }[] | undefined;
  let currentAllDtsCallNodes: ts.Node[] | undefined;
  let currentPureNonPrimReads: { readNode: ts.Node; recvType: LeanType }[] | undefined;
  const dtsWorldLibCache = new Map<string, boolean>();

  const isStrictlyImmutableType = (t: LeanType): boolean => {
    if (t === "Int" || t === "String" || t === "Bool" || t === "Unit") return true;
    if (typeof t === "string") return false;
    switch (t.kind) {
      case "charcode": return true;
      case "option":
      case "nullish": return isStrictlyImmutableType(t.elem);
      case "typeofUnion": return t.branches.every((b) => isStrictlyImmutableType(b.type));
      default: return false;
    }
  };
  const typeContainsFun = (t: LeanType): boolean => {
    if (typeof t === "string") return false;
    switch (t.kind) {
      case "fun": return true;
      case "prod": return typeContainsFun(t.fst) || typeContainsFun(t.snd);
      case "list":
      case "jsSet":
      case "option":
      case "nullish":
      case "async":
      case "except": return typeContainsFun(t.elem);
      case "record": return t.fields.some((f) => typeContainsFun(f.type));
      case "taggedUnion": return t.branches.some((b) => typeContainsFun(b.payload));
      case "typeofUnion": return t.branches.some((b) => typeContainsFun(b.type));
      default: return false;
    }
  };
  const collectNonPrimTypeKeys = (t: LeanType, out: Set<string>): void => {
    if (isStrictlyImmutableType(t)) return;
    if (typeof t === "string") {
      out.add(t);
      return;
    }
    switch (t.kind) {
      case "option":
      case "nullish":
      case "async":
      case "except":
        collectNonPrimTypeKeys(t.elem, out);
        return;
      case "list":
      case "jsSet":
        out.add(typeKey(t));
        collectNonPrimTypeKeys(t.elem, out);
        return;
      case "prod":
        out.add(typeKey(t));
        collectNonPrimTypeKeys(t.fst, out);
        collectNonPrimTypeKeys(t.snd, out);
        return;
      case "record":
        out.add(typeKey(t));
        for (const f of t.fields) collectNonPrimTypeKeys(f.type, out);
        return;
      case "taggedUnion":
        out.add(typeKey(t));
        for (const b of t.branches) collectNonPrimTypeKeys(b.payload, out);
        return;
      case "typeofUnion":
        for (const b of t.branches) collectNonPrimTypeKeys(b.type, out);
        return;
      case "opaque":
        if (t.name === "any" || t.name === "unknown") out.add("__ANY_NONPRIM__");
        else out.add(typeKey(t));
        return;
      default:
        out.add(typeKey(t));
    }
  };
  const typesMayAlias = (a: LeanType, b: LeanType): boolean => {
    if (isStrictlyImmutableType(a) || isStrictlyImmutableType(b)) return false;
    const ka = new Set<string>();
    const kb = new Set<string>();
    collectNonPrimTypeKeys(a, ka);
    collectNonPrimTypeKeys(b, kb);
    if (ka.has("__ANY_NONPRIM__") || kb.has("__ANY_NONPRIM__")) return true;
    for (const k of ka) if (kb.has(k)) return true;
    return false;
  };
  const recordPureNonPrimRead = (readNode: ts.Node, recvType: LeanType): void => {
    if (!currentPureNonPrimReads || isStrictlyImmutableType(recvType)) return;
    currentPureNonPrimReads.push({ readNode, recvType });
  };
  const readCanExecuteAfterCall = (root: ts.Node, callNode: ts.Node, readNode: ts.Node): boolean => {
    // Collect ancestor chains from callNode and readNode up to root.
    const ancestorsOf = (n: ts.Node): ts.Node[] => {
      const chain: ts.Node[] = [];
      let cur: ts.Node | undefined = n;
      while (cur) {
        chain.push(cur);
        if (cur === root) break;
        cur = cur.parent;
      }
      return chain;
    };
    const callChain = ancestorsOf(callNode);
    const readChain = ancestorsOf(readNode);
    // If readNode or callNode is nested inside a closure/local function below root, execution
    // order (later invocation or hoisted function declaration) may defy textual source order.
    const hasNestedFn = (chain: ts.Node[]): boolean => {
      for (let i = 0; i < chain.length; i++) {
        const a = chain[i]!;
        if (a === root) break;
        if (
          ts.isArrowFunction(a) ||
          ts.isFunctionExpression(a) ||
          ts.isFunctionDeclaration(a) ||
          ts.isMethodDeclaration(a)
        ) {
          return true;
        }
      }
      return false;
    };
    if (hasNestedFn(readChain) || hasNestedFn(callChain)) return true;
    const callSet = new Set(callChain);
    let lcaIdxInRead = -1;
    for (let i = 0; i < readChain.length; i++) {
      if (callSet.has(readChain[i]!)) {
        lcaIdxInRead = i;
        break;
      }
    }
    const lca = lcaIdxInRead >= 0 ? readChain[lcaIdxInRead]! : root;
    const lcaIdxInCall = callChain.indexOf(lca);
    const callChild = lcaIdxInCall > 0 ? callChain[lcaIdxInCall - 1] : undefined;
    const readChild = lcaIdxInRead > 0 ? readChain[lcaIdxInRead - 1] : undefined;
    // If callNode is inside any loop that ALSO encloses readNode (including callNode === readNode
    // for a helper call inside a loop that both reads and passes an object to a .d.ts call),
    // a later iteration can execute readNode after callNode even if readNode is textually earlier.
    for (let i = lcaIdxInRead; i < readChain.length; i++) {
      const a = readChain[i]!;
      if (ts.isForStatement(a) || ts.isForOfStatement(a) || ts.isForInStatement(a) || ts.isWhileStatement(a) || ts.isDoStatement(a)) {
        return true;
      }
    }
    if (callNode === readNode) return false;
    // Mutually exclusive branches of the same if / conditional / switch cannot execute sequentially.
    if (ts.isIfStatement(lca) && callChild && readChild && callChild !== readChild) {
      const inThen = (c: ts.Node) => c === lca.thenStatement;
      const inElse = (c: ts.Node) => lca.elseStatement !== undefined && c === lca.elseStatement;
      if ((inThen(callChild) && inElse(readChild)) || (inElse(callChild) && inThen(readChild))) {
        return false;
      }
    }
    if (ts.isConditionalExpression(lca) && callChild && readChild && callChild !== readChild) {
      if ((callChild === lca.whenTrue && readChild === lca.whenFalse) || (callChild === lca.whenFalse && readChild === lca.whenTrue)) {
        return false;
      }
    }
    if (ts.isCaseBlock(lca) && callChild && readChild && callChild !== readChild) {
      const clauses = lca.clauses;
      const callIdx = clauses.findIndex((c) => c === callChild);
      const readIdx = clauses.findIndex((c) => c === readChild);
      if (callIdx >= 0 && readIdx >= 0) {
        if (readIdx < callIdx) return false;
        const noFallthrough = clauses.slice(callIdx, readIdx).every((cl) => {
          const last = cl.statements[cl.statements.length - 1];
          return last !== undefined && (ts.isReturnStatement(last) || ts.isThrowStatement(last) || ts.isBreakStatement(last));
        });
        if (noFallthrough) return false;
      }
    }
    // Conservative source-order check (including readNode nested inside callNode's later arguments).
    return readNode.getEnd() > callNode.getStart();
  };

  const isFreshImmutableLiteral = (node: ts.Expression, t: LeanType): boolean => {
    let cur = node;
    while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur)) cur = cur.expression;
    if (ts.isObjectLiteralExpression(cur)) {
      return cur.properties.every((p) => {
        if (ts.isPropertyAssignment(p)) {
          let v = p.initializer;
          while (ts.isParenthesizedExpression(v)) v = v.expression;
          return ts.isStringLiteral(v) || ts.isNumericLiteral(v) || v.kind === ts.SyntaxKind.TrueKeyword || v.kind === ts.SyntaxKind.FalseKeyword || v.kind === ts.SyntaxKind.NullKeyword;
        }
        return false;
      });
    }
    return isStrictlyImmutableType(t);
  };

  const tryTransDtsWorldCall = (
    name: string,
    spec: string,
    expr: ts.CallExpression,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    memberName?: string,
  ): TypedExpr | undefined => {
    if ((!sctx.canUseWorldState && !sctx.inVoidEffect) || sctx.inAsync || sctx.tryTarget) return undefined;
    const dts = resolvePackageDtsExport(typeLoader, currentMod.dir, spec, name);
    if (!dts) return undefined;
    let decls: ts.FunctionDeclaration[] | undefined;
    let declEnv = dts.env;
    if (memberName === undefined && dts.kind === "function") {
      decls = dts.decls;
    } else if (memberName !== undefined && dts.kind === "namespace") {
      const found: ts.FunctionDeclaration[] = [];
      const scanNs = (body: ts.ModuleBody | undefined): void => {
        if (!body) return;
        if (ts.isModuleBlock(body)) {
          for (const st of body.statements) {
            if (ts.isFunctionDeclaration(st) && st.name?.text === memberName) found.push(st);
          }
        } else if (ts.isModuleDeclaration(body)) {
          scanNs(body.body);
        }
      };
      for (const nsDecl of dts.decls) scanNs(nsDecl.body);
      if (found.length > 0) decls = found;
    }
    if (!decls || decls.length === 0) return undefined;

    for (const decl of decls) {
      if (decl.typeParameters && decl.typeParameters.length > 0) continue;
      if (decl.parameters.some((p) => p.dotDotDotToken)) continue;
      const minArgs = decl.parameters.filter((p) => !p.questionToken && !p.initializer).length;
      if (expr.arguments.length < minArgs || expr.arguments.length > decl.parameters.length) continue;
      let retType: LeanType | undefined;
      try {
        retType = annotationType(decl.type, `return type of '${name}'`, expr, new Set(), declEnv);
      } catch {
        continue;
      }
      if (!retType) continue;
      if (retType === "Unit" && !sctx.inVoidEffect) continue;
      const typeHasDisallowedDtsRet = (t: LeanType): boolean => {
        if (typeof t === "string") return false;
        if (isNullishLitType(t)) return true;
        switch (t.kind) {
          case "fun":
          case "async":
          case "except":
          case "never":
          case "nullish":
          case "tryExcept":
          case "outcome":
          case "jsSet":
            return true;
          case "opaque":
          case "charcode":
            return false;
          case "list":
          case "option":
            return typeHasDisallowedDtsRet(t.elem);
          case "prod":
            return sameLeanType(t.fst, WORLD_TYPE) || typeHasDisallowedDtsRet(t.fst) || typeHasDisallowedDtsRet(t.snd);
          case "record":
            return t.fields.some((f) => typeHasDisallowedDtsRet(f.type));
          case "taggedUnion":
            return t.branches.some((b) => b.payload.fields.some((f) => typeHasDisallowedDtsRet(f.type)));
          case "typeofUnion":
            return t.branches.some((b) => typeHasDisallowedDtsRet(b.type));
        }
      };
      if (typeHasDisallowedDtsRet(retType)) {
        continue;
      }
      const paramTypes: LeanType[] = [];
      let paramsOk = true;
      for (let i = 0; i < expr.arguments.length; i++) {
        const p = decl.parameters[i]!;
        let pt: LeanType | undefined;
        try {
          pt = annotationType(p.type, `parameter ${i + 1} of '${name}'`, expr, new Set(), declEnv);
        } catch {
          paramsOk = false;
          break;
        }
        if (!pt || typeContainsFun(pt)) {
          paramsOk = false;
          break;
        }
        if (
          p.questionToken &&
          !isOptionType(pt) &&
          pt !== "TsErr" &&
          !(isOpaqueType(pt) && (pt.name === "any" || pt.name === "unknown"))
        ) {
          pt = optionType(pt);
        }
        paramTypes.push(pt);
      }
      if (!paramsOk) continue;

      // Translate and coerce arguments against this overload's expected parameter types.
      const savedAbstracts = currentAbstracts ? new Map(currentAbstracts) : undefined;
      const savedWorldUsed = currentWorldUsedRef?.used;
      const savedDtsCalls = currentDtsNonPrimCalls ? [...currentDtsNonPrimCalls] : undefined;
      const savedDtsRetNonPrims = currentDtsReturnedNonPrims ? [...currentDtsReturnedNonPrims] : undefined;
      const savedAllDtsCalls = currentAllDtsCallNodes ? [...currentAllDtsCallNodes] : undefined;
      const savedPureReads = currentPureNonPrimReads ? [...currentPureNonPrimReads] : undefined;
      const mutContainers = new Set<string>([...sctx.mutArrays, ...(sctx.mutMaps ?? [])]);
      const exprRefsAnyMutContainer = (n: ts.Node): boolean => {
        if (mutContainers.size === 0) return false;
        let hit = false;
        const visit = (cur: ts.Node): void => {
          if (hit) return;
          if (ts.isIdentifier(cur)) {
            const p = cur.parent;
            if (p && ts.isPropertyAccessExpression(p) && p.name === cur) return;
            if (p && ts.isPropertyAssignment(p) && p.name === cur) return;
            if (mutContainers.has(cur.text)) {
              hit = true;
              return;
            }
          }
          ts.forEachChild(cur, visit);
        };
        visit(n);
        return hit;
      };
      let argTs: TypedExpr[] | undefined;
      try {
        argTs = expr.arguments.map((a, i) => transExpr(a, env, paramTypes[i], { ...sctx, allowNarrowedUnionMat: false }));
        // Validate every argument can coerce cleanly to paramTypes[i] and does not pass local mutable containers.
        for (let i = 0; i < argTs.length; i++) {
          const a = argTs[i]!;
          const rawArgNode = expr.arguments[i]!;
          const unwrappedType = isWorldExceptType(a.type)
            ? (a.type.snd as ExceptLeanType).elem
            : isWorldValType(a.type)
            ? a.type.snd
            : isExceptType(a.type)
            ? a.type.elem
            : a.type;
          if (typeContainsFun(unwrappedType)) {
            argTs = undefined;
            break;
          }
          if (exprRefsAnyMutContainer(rawArgNode)) {
            argTs = undefined;
            break;
          }
          coerceExpr({ code: "x", type: unwrappedType }, paramTypes[i]!, rawArgNode, `argument ${i + 1} of '${name}'`);
        }
      } catch {
        argTs = undefined;
      }
      if (!argTs) {
        if (savedAbstracts && currentAbstracts) {
          currentAbstracts.clear();
          for (const [k, v] of savedAbstracts) currentAbstracts.set(k, v);
        }
        if (currentWorldUsedRef && savedWorldUsed !== undefined) currentWorldUsedRef.used = savedWorldUsed;
        if (savedDtsCalls && currentDtsNonPrimCalls) {
          currentDtsNonPrimCalls.length = 0;
          currentDtsNonPrimCalls.push(...savedDtsCalls);
        }
        if (savedDtsRetNonPrims && currentDtsReturnedNonPrims) {
          currentDtsReturnedNonPrims.length = 0;
          currentDtsReturnedNonPrims.push(...savedDtsRetNonPrims);
        }
        if (savedAllDtsCalls && currentAllDtsCallNodes) {
          currentAllDtsCallNodes.length = 0;
          currentAllDtsCallNodes.push(...savedAllDtsCalls);
        }
        if (savedPureReads && currentPureNonPrimReads) {
          currentPureNonPrimReads.length = 0;
          currentPureNonPrimReads.push(...savedPureReads);
        }
        continue;
      }

      const fullExport = memberName ? `${name}.${memberName}` : name;
      const sigHash = createHash("sha256")
        .update(`dts:${dts.pkgName}@${dts.pkgVersion}\0${dts.contentHash}\0${fullExport}\0${paramTypes.map(typeKey).join(",")}\0${typeKey(retType)}`)
        .digest("hex")
        .slice(0, 14);
      const absName = leanIdent(`tsDts_${fullExport.replace(/[^A-Za-z0-9_]/g, "_")}_${sigHash}`);

      return bindExceptList(argTs, env, (codes, types) => {
        const coercedCodes = codes.map((c, i) =>
          coerceExpr({ code: c, type: types[i]! }, paramTypes[i]!, expr.arguments[i]!, `argument ${i + 1} of '${fullExport}'`).code,
        );
        currentAllDtsCallNodes?.push(expr);
        for (let i = 0; i < paramTypes.length; i++) {
          const pt = paramTypes[i]!;
          if (!isStrictlyImmutableType(pt) && !isFreshImmutableLiteral(expr.arguments[i]!, types[i]!)) {
            currentDtsNonPrimCalls?.push({ callNode: expr, argType: pt });
          }
        }
        if (!isStrictlyImmutableType(retType!)) {
          currentDtsReturnedNonPrims?.push({ callNode: expr, retType: retType! });
        }
        if (sctx.inVoidEffect && retType === "Unit") {
          const fnType = funTypeOfSig([WORLD_TYPE, ...paramTypes], WORLD_TYPE);
          currentAbstracts?.set(absName, { tsName: absName, leanName: absName, type: fnType });
          return {
            code: `(fun (${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)}) => (${absName} ${[WORLD_VAR, ...coercedCodes].join(" ")}))`,
            type: funType(WORLD_TYPE, WORLD_TYPE),
          };
        }
        markWorldUsed();
        const fnType = funTypeOfSig([WORLD_TYPE, ...paramTypes], worldValType(retType!));
        currentAbstracts?.set(absName, { tsName: absName, leanName: absName, type: fnType });
        const declRetNullOnly =
          decl.type !== undefined &&
          ts.isUnionTypeNode(decl.type) &&
          decl.type.types.some((m) => m.kind === ts.SyntaxKind.NullKeyword || (ts.isLiteralTypeNode(m) && m.literal.kind === ts.SyntaxKind.NullKeyword)) &&
          !decl.type.types.some((m) => m.kind === ts.SyntaxKind.UndefinedKeyword);
        const declRetUndefOnly = isUndefOnlyTypeNode(decl.type);
        return {
          code: `(${absName} ${[WORLD_VAR, ...coercedCodes].join(" ")})`,
          type: worldValType(retType!),
          ...(declRetNullOnly ? { nullOnly: true } : {}),
          ...(declRetUndefOnly ? { undefOnly: true } : {}),
        };
      });
    }
    return undefined;
  };

  const transLibraryCall = (
    name: string,
    spec: string,
    expr: ts.CallExpression,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    expected?: LeanType,
    expectedCod?: LeanType,
  ): TypedExpr => {
    const savedAbstracts = currentAbstracts ? new Map(currentAbstracts) : undefined;
    const savedWorldUsed = currentWorldUsedRef?.used;
    const savedDtsCalls = currentDtsNonPrimCalls ? [...currentDtsNonPrimCalls] : undefined;
    const savedDtsRetNonPrims = currentDtsReturnedNonPrims ? [...currentDtsReturnedNonPrims] : undefined;
    const savedAllDtsCalls = currentAllDtsCallNodes ? [...currentAllDtsCallNodes] : undefined;
    const savedPureReads = currentPureNonPrimReads ? [...currentPureNonPrimReads] : undefined;
    const restoreLibState = (): void => {
      if (savedAbstracts && currentAbstracts) {
        currentAbstracts.clear();
        for (const [k, v] of savedAbstracts) currentAbstracts.set(k, v);
      }
      if (currentWorldUsedRef && savedWorldUsed !== undefined) currentWorldUsedRef.used = savedWorldUsed;
      if (savedDtsCalls && currentDtsNonPrimCalls) {
        currentDtsNonPrimCalls.length = 0;
        currentDtsNonPrimCalls.push(...savedDtsCalls);
      }
      if (savedDtsRetNonPrims && currentDtsReturnedNonPrims) {
        currentDtsReturnedNonPrims.length = 0;
        currentDtsReturnedNonPrims.push(...savedDtsRetNonPrims);
      }
      if (savedAllDtsCalls && currentAllDtsCallNodes) {
        currentAllDtsCallNodes.length = 0;
        currentAllDtsCallNodes.push(...savedAllDtsCalls);
      }
      if (savedPureReads && currentPureNonPrimReads) {
        currentPureNonPrimReads.length = 0;
        currentPureNonPrimReads.push(...savedPureReads);
      }
    };
    let argTs: TypedExpr[] | undefined;
    try {
      argTs = expr.arguments.map((a) => transExpr(a, env, undefined, sctx));
    } catch (argErr) {
      restoreLibState();
      const dtsFallback = tryTransDtsWorldCall(name, spec, expr, env, sctx);
      if (dtsFallback) return dtsFallback;
      throw argErr;
    }
    const dir = dirname(resolve(fileName));
    const infer = (types: LeanType[]): ReturnType<typeof inferLibraryFunction> | undefined => {
      try {
        return inferLibraryFunction(spec, name, types, dir);
      } catch (e) {
        if (e instanceof InferError) return undefined;
        throw e;
      }
    };
    const pureArgTypes = argTs.map((t) => t.type);
    const hasWorldArg = pureArgTypes.some((t) => isWorldValType(t) || isExceptType(t));
    let def = hasWorldArg ? undefined : infer(pureArgTypes);
    if (!def) {
      restoreLibState();
      const dtsFallback = tryTransDtsWorldCall(name, spec, expr, env, sctx);
      if (dtsFallback) return dtsFallback;
      // Re-run inferLibraryFunction to surface its exact InferError diagnostic.
      try {
        def = inferLibraryFunction(spec, name, pureArgTypes, dir);
      } catch (e) {
        if (e instanceof InferError) return fail(expr, e.message);
        throw e;
      }
    }
    let inputType = def.kind === "curried" ? def.inputType! : undefined;
    // Propagate charCodeType (Option Int) domain expectations into inferred predicates
    // and predicate combinators, re-verifying combinators against NaN pass-through.
    if (def.kind === "curried" && isCharCodePredType(expected)) {
      if (def.term.k === "intRange" || (def.term.k === "eqPred" && def.inputType === "Int")) {
        inputType = charCodeType;
      } else if (
        (def.term.k === "boolComb" || def.term.k === "not") &&
        def.inputType === "Int"
      ) {
        const specArgs = expr.arguments.map((a) => transExpr(a, env, expected, sctx));
        if (specArgs.every((t) => isCharCodePredType(t.type))) {
          const specDef = infer(specArgs.map((t) => t.type));
          if (specDef && specDef.kind === "curried" && specDef.term.k === def.term.k) {
            argTs = specArgs;
            def = specDef;
            inputType = charCodeType;
          }
        }
      }
    }
    const ctx: TermCtx = {
      argCodes: argTs.map((t) => t.code),
      argTypes: argTs.map((t) => t.type),
      argNodes: expr.arguments,
      env,
      sctx,
    };
    if (def.kind === "direct") return convertTerm(def.term, ctx, expected, expr);
    const v = freshVar("libArg", env);
    const bodyExpected = expectedCod ?? (expected && isFunType(expected) ? expected.cod : undefined);
    const body = convertTerm(def.term, { ...ctx, inputVar: v, inputType: inputType!, ccVar: `${v}_val` }, bodyExpected, expr);
    return { code: `(fun (${v} : ${leanTypeCode(inputType!)}) => ${body.code})`, type: funType(inputType!, body.type) };
  };

  const transLambda = (
    node: ts.ArrowFunction | ts.FunctionExpression,
    env: Map<string, LeanType>,
    overrides?: Map<string, LeanType>,
    expectedRet?: LeanType,
    outerSctx: StmtCtx = emptyCtx,
  ): TypedExpr => {
    if (ts.isFunctionExpression(node) && node.name) fail(node, "named function expressions are not supported");
    if (node.parameters.length === 0) fail(node, "lambdas need at least 1 parameter");
    const isAsync = hasAsyncModifier(node);
    const paramTypes: LeanType[] = [];
    const env2 = new Map(env);
    const binders: string[] = [];
    const seen = new Set<string>();
    const destructBindings: { code: (inner: string) => string }[] = [];
    const lambdaProtoFree = new Set(outerSctx.protoFreeStrings ?? protoFreeGlobals);
    const lambdaStaticMaps = new Map(outerSctx.localStaticMaps ?? []);
    const lambdaStaticRecords = new Map(outerSctx.localStaticRecords ?? []);
    const lambdaLocalRegexes = new Map(outerSctx.localRegexes ?? []);
    const lambdaLocalJsMaps = new Map(outerSctx.localJsMaps ?? []);
    const lambdaClosedStrings = new Map(outerSctx.closedStringSets ?? []);
    const lambdaNarrowedUnion = new Map(outerSctx.narrowedUnion ?? []);

    for (let pi = 0; pi < node.parameters.length; pi++) {
      const p = node.parameters[pi]!;
      if (p.dotDotDotToken) fail(p, "rest parameters are not supported in lambdas");
      if (p.initializer) fail(p, "default parameter values are not supported in lambdas");
      if (ts.isIdentifier(p.name)) {
        const pName = p.name;
        if (seen.has(pName.text)) fail(p, `duplicate lambda parameter '${pName.text}'`);
        seen.add(pName.text);
        const annotatedRaw = annotationType(p.type, `lambda parameter '${pName.text}'`, p);
        const annotated =
          p.questionToken && annotatedRaw && !isOptionType(annotatedRaw) && annotatedRaw !== "TsErr"
            ? optionType(annotatedRaw)
            : annotatedRaw;
        const locked = overrides?.get(pName.text);
        const t = locked ?? annotated;
        if (!t) return fail(p, `lambda parameter '${pName.text}' needs a type annotation`);
        if (locked && annotated && !sameLeanType(locked, annotated) && !sameLeanType(locked, mapOpaqueRegExpToStateless(annotated))) {
          fail(p, `lambda parameter '${pName.text}' is annotated ${leanTypeCode(annotated)} but the context expects ${leanTypeCode(locked)}`);
        }
        paramTypes.push(t);
        env2.set(pName.text, t);
        lambdaStaticMaps.delete(pName.text);
        lambdaStaticRecords.delete(pName.text);
        lambdaLocalRegexes.delete(pName.text);
        lambdaLocalJsMaps.delete(pName.text);
        lambdaClosedStrings.delete(pName.text);
        lambdaNarrowedUnion.delete(pName.text);
        if (t === "String" && isProtoFreeStringType(p.type)) lambdaProtoFree.add(pName.text);
        else lambdaProtoFree.delete(pName.text);
        if (t === "String" && !p.questionToken) {
          const closedKeys = extractClosedStringUnion(p.type, currentMod.typeEnv);
          if (closedKeys && closedKeys.length > 0) lambdaClosedStrings.set(pName.text, new Set(closedKeys));
        }
        binders.push(`(${leanIdent(pName.text)} : ${leanTypeCode(t)})`);
      } else {
        if (p.questionToken) fail(p, "optional destructured parameters are not supported in lambdas");
        // Destructured lambda parameter, e.g. ([a, b]) => ... or ({ x, y }) => ...
        const annotated = annotationType(p.type, "destructured lambda parameter", p);
        const locked = overrides?.get(`__param${pi}__`);
        const t = locked ?? annotated;
        if (!t) return fail(p, "destructured lambda parameter needs a type annotation or contextual element type");
        const tmp = freshVar("param", env2);
        paramTypes.push(t);
        binders.push(`(${tmp} : ${leanTypeCode(t)})`);
        const bound = new Set<string>();
        collectBindingNames(p.name, bound);
        for (const bn of bound) {
          lambdaProtoFree.delete(bn);
          lambdaStaticMaps.delete(bn);
          lambdaStaticRecords.delete(bn);
          lambdaLocalRegexes.delete(bn);
          lambdaLocalJsMaps.delete(bn);
          lambdaClosedStrings.delete(bn);
          lambdaNarrowedUnion.delete(bn);
        }
        const wrap = preparePattern(p.name, tmp, t, env2, p);
        destructBindings.push({ code: wrap });
      }
    }
    const retAnn = annotationType(node.type, "lambda return type", node) ?? expectedRet;
    const lambdaInExcept = Boolean(
      (retAnn && isExceptType(retAnn)) || nodeContainsTryOrThrow(node.body),
    );
    if (lambdaInExcept && isAsync) {
      fail(node, "'try'/'catch'/'throw' inside async lambdas is not yet modelled in the Lean subset");
    }
    const plainLambdaParams = new Set<string>();
    for (const p of node.parameters) {
      if (ts.isIdentifier(p.name)) plainLambdaParams.add(p.name.text);
    }
    const bodyCtx: StmtCtx = {
      mutVars: collectReassignedParams(node.body, plainLambdaParams),
      mutArrays: new Set(),
      unaliasedArrays: new Set(),
      inAsync: isAsync,
      canUseWorldState: Boolean(outerSctx.canUseWorldState && !isAsync && !lambdaInExcept),
      inExcept: lambdaInExcept,
      expectedReturn: retAnn,
      ...(node.type ? { expectedReturnNode: { node: node.type, env: currentMod.typeEnv } } : {}),
      narrowedUnion: lambdaNarrowedUnion,
      localStaticMaps: lambdaStaticMaps,
      localStaticRecords: lambdaStaticRecords,
      protoFreeStrings: lambdaProtoFree,
      localRegexes: lambdaLocalRegexes,
      localJsMaps: lambdaLocalJsMaps,
      closedStringSets: lambdaClosedStrings,
    };
    if (bodyCtx.canUseWorldState && !env2.has(WORLD_VAR)) {
      env2.set(WORLD_VAR, WORLD_TYPE);
    }
    const rawBody = ts.isBlock(node.body)
      ? transStmts(node.body.statements, env2, bodyCtx)
      : (() => {
        const expInner = isAsync && retAnn && isAsyncType(retAnn)
          ? retAnn.elem
          : lambdaInExcept && retAnn && isExceptType(retAnn)
          ? retAnn.elem
          : retAnn;
        const e = transExpr(node.body, env2, expInner, bodyCtx);
        if (lambdaInExcept) {
          return retAnn ? coerceExpr(e, isExceptType(retAnn) ? retAnn : exceptType(retAnn), node.body, "lambda return") : liftToExceptExpr(e);
        }
        if (!isAsync) return retAnn ? coerceExpr(e, retAnn, node.body, "lambda return") : e;
        if (isAsyncType(e.type)) return { code: `(tsWrapPromise ${e.code})`, type: e.type };
        return { code: `(TsAsync.ok ${e.code})`, type: asyncType(e.type) };
      })();
    if (isNullishLitType(rawBody.type) || (isExceptType(rawBody.type) && isNullishLitType(rawBody.type.elem))) {
      fail(node, "'null'/'undefined' requires an expected nullable type (e.g. ': number | null')");
    }
    let bodyCode = rawBody.code;
    for (let i = destructBindings.length - 1; i >= 0; i--) {
      bodyCode = destructBindings[i]!.code(bodyCode);
    }
    return { code: `(fun ${binders.join(" ")} => ${bodyCode})`, type: funTypeOfSig(paramTypes, rawBody.type) };
  };

  /** Check if `expr` references any identifier in `forbidden` that is not shadowed
   *  by a nested function/variable binding inside `expr`. Used to enforce JS TDZ on
   *  uninitialized sibling bindings in destructuring defaults (e.g. `{ a = b, b = 1 }`). */
  const exprReferencesAnyFreeId = (expr: ts.Expression, forbidden: ReadonlySet<string>): string | undefined => {
    if (forbidden.size === 0) return undefined;
    let hit: string | undefined;
    const walk = (n: ts.Node, shadowed: ReadonlySet<string>): void => {
      if (hit || ts.isTypeNode(n)) return;
      if (ts.isFunctionExpression(n) || ts.isArrowFunction(n)) {
        const inner = new Set(shadowed);
        if (ts.isFunctionExpression(n) && n.name) inner.add(n.name.text);
        for (const p of n.parameters) {
          if (p.initializer) walk(p.initializer, inner);
          collectBindingNames(p.name, inner);
        }
        walk(n.body, inner);
        return;
      }
      if (ts.isIdentifier(n)) {
        if (!forbidden.has(n.text) || shadowed.has(n.text)) return;
        const p = n.parent;
        if (p) {
          if (ts.isPropertyAccessExpression(p) && p.name === n) return;
          if (ts.isPropertyAssignment(p) && p.name === n) return;
          if (ts.isBindingElement(p) && p.propertyName === n) return;
        }
        hit = n.text;
        return;
      }
      ts.forEachChild(n, (ch) => walk(ch, shadowed));
    };
    walk(expr, new Set());
    return hit;
  };

  /** Register bindings for a destructuring pattern into `env` immediately,
   *  returning a wrapper that surrounds `innerCode` in nested `let`s. */
  const preparePattern = (
    pat: ts.BindingName,
    srcCode: string,
    srcType: LeanType,
    env: Map<string, LeanType>,
    at: ts.Node,
    sctx: StmtCtx = emptyCtx,
    freshArraysOut?: Set<string>,
    undefOnlyOut?: Set<string>,
    nullOnlyOut?: Set<string>,
  ): ((innerCode: string) => string) => {
    if (ts.isIdentifier(pat)) {
      env.set(pat.text, srcType);
      const vn = leanIdent(pat.text);
      const vt = leanTypeCode(srcType);
      return (innerCode) => `(let ${vn} : ${vt} := ${srcCode}; ${innerCode})`;
    }
    const bindElem = (
      name: ts.BindingName,
      valCode: string,
      valType: LeanType,
      elAt: ts.Node,
      elemCtx: StmtCtx = sctx,
      elemNullability?: "undef" | "null",
    ): ((innerCode: string) => string) => {
      if (ts.isIdentifier(name)) {
        env.set(name.text, valType);
        if (isOptionType(valType)) {
          if (elemNullability === "undef") undefOnlyOut?.add(name.text);
          else if (elemNullability === "null") nullOnlyOut?.add(name.text);
        }
        const vn = leanIdent(name.text);
        const vt = leanTypeCode(valType);
        return (innerCode) => `(let ${vn} : ${vt} := ${valCode}; ${innerCode})`;
      }
      const subTmp = freshVar("sub", env);
      const subWrap = preparePattern(name, subTmp, valType, env, elAt, elemCtx, freshArraysOut, undefOnlyOut, nullOnlyOut);
      const vt = leanTypeCode(valType);
      return (innerCode) => `(let ${subTmp} : ${vt} := ${valCode}; ${subWrap(innerCode)})`;
    };
    const composeWraps = (wraps: ((innerCode: string) => string)[]): ((innerCode: string) => string) =>
      (innerCode) => {
        let out = innerCode;
        for (let i = wraps.length - 1; i >= 0; i--) out = wraps[i]!(out);
        return out;
      };
    if (ts.isObjectBindingPattern(pat)) {
      if (!isRecordType(srcType)) return fail(at, `object destructuring requires a record type (got ${leanTypeCode(srcType)})`);
      recordPureNonPrimRead(at, srcType);
      const elemBoundNames = pat.elements.map((el) => {
        const names = new Set<string>();
        collectBindingNames(el.name, names);
        return names;
      });
      const boundSoFar = new Set<string>();
      const wraps: ((innerCode: string) => string)[] = [];
      for (let ei = 0; ei < pat.elements.length; ei++) {
        const el = pat.elements[ei]!;
        if (el.dotDotDotToken) return fail(el, "rest element in object destructuring is not supported");
        const fieldName = el.propertyName
          ? (ts.isIdentifier(el.propertyName) || ts.isStringLiteral(el.propertyName)
            ? el.propertyName.text
            : fail(el.propertyName, "computed property names in destructuring are not supported"))
          : ts.isIdentifier(el.name)
          ? el.name.text
          : fail(el, "nested object destructuring requires a property name");
        const idx = srcType.fields.findIndex((f) => f.name === fieldName);
        if (idx === -1) return fail(el, `record has no field '${fieldName}' (available: ${srcType.fields.map((f) => f.name).join(", ")})`);
        const field = srcType.fields[idx]!;
        const ft = field.type;
        const proj = tupleProj(srcCode, idx, srcType.fields.length);
        const elemCtx = boundSoFar.size > 0 ? stripShadowedFromCtx(sctx, boundSoFar) : sctx;
        if (!el.initializer) {
          wraps.push(bindElem(el.name, proj, ft, el, elemCtx, field.nullability));
          for (const n of elemBoundNames[ei]!) boundSoFar.add(n);
          continue;
        }
        // JS TDZ guard: defaults cannot reference the current or any later binding in the same pattern.
        const uninitialized = new Set<string>();
        for (let j = ei; j < elemBoundNames.length; j++) {
          for (const n of elemBoundNames[j]!) uninitialized.add(n);
        }
        const tdzHit = exprReferencesAnyFreeId(el.initializer, uninitialized);
        if (tdzHit) {
          return fail(
            el.initializer,
            `default value for '${fieldName}' in object destructuring references uninitialized binding '${tdzHit}' in the same pattern (JS throws ReferenceError)`,
          );
        }
        const defCtx: StmtCtx = { ...elemCtx, inExcept: false, canUseWorldState: false };
        if (isOptionType(ft) && field.nullability === "undef") {
          const innerT = ft.elem;
          const initRaw = transExpr(el.initializer, env, innerT, defCtx);
          if (
            isExceptType(initRaw.type) ||
            isWorldValType(initRaw.type) ||
            isWorldExceptType(initRaw.type) ||
            isAsyncType(initRaw.type)
          ) {
            return fail(el.initializer, `default value for '${fieldName}' in object destructuring must be a pure non-throwing expression`);
          }
          const init = coerceExpr(initRaw, innerT, el.initializer, "object destructuring default");
          wraps.push(bindElem(el.name, `(Option.getD ${proj} ${init.code})`, innerT, el, elemCtx));
        } else if (isNullishType(ft)) {
          const innerT = ft.elem;
          const v = freshVar("destrV", env);
          let valCode: string;
          if (isNullExpr(el.initializer) && !env.has("null")) {
            valCode = `(match ${proj} with | TsNullish.val ${v} => some ${v} | TsNullish.nullVal => none | TsNullish.undefVal => none)`;
          } else {
            const initRaw = transExpr(el.initializer, env, innerT, defCtx);
            if (
              isExceptType(initRaw.type) ||
              isWorldValType(initRaw.type) ||
              isWorldExceptType(initRaw.type) ||
              isAsyncType(initRaw.type)
            ) {
              return fail(el.initializer, `default value for '${fieldName}' in object destructuring must be a pure non-throwing expression`);
            }
            if (isOptionType(initRaw.type) && initRaw.nullOnly && sameLeanType(initRaw.type.elem, innerT)) {
              valCode = `(match ${proj} with | TsNullish.val ${v} => some ${v} | TsNullish.nullVal => none | TsNullish.undefVal => ${initRaw.code})`;
            } else {
              const init = coerceExpr(initRaw, innerT, el.initializer, "object destructuring default");
              valCode = `(match ${proj} with | TsNullish.val ${v} => some ${v} | TsNullish.nullVal => none | TsNullish.undefVal => some ${init.code})`;
            }
          }
          wraps.push(bindElem(el.name, valCode, optionType(innerT), el, elemCtx, "null"));
        } else if (isOptionType(ft)) {
          return fail(
            el,
            `default values in object destructuring on nullable field '${fieldName}' (which may be null) are not supported because JS only applies defaults on undefined, not null`,
          );
        } else {
          return fail(
            el,
            `default values in object destructuring are only supported on optional or undefined-union fields (field '${fieldName}' has type ${leanTypeCode(ft)})`,
          );
        }
        for (const n of elemBoundNames[ei]!) boundSoFar.add(n);
      }
      return composeWraps(wraps);
    }
    if (ts.isArrayBindingPattern(pat)) {
      recordPureNonPrimRead(at, srcType);
      if (isProdType(srcType)) {
        const comps = flattenProd(srcType)!;
        if (pat.elements.length > comps.length) return fail(at, `tuple destructuring has ${pat.elements.length} bindings, but tuple has ${comps.length} elements`);
        const wraps: ((innerCode: string) => string)[] = [];
        for (let i = 0; i < pat.elements.length; i++) {
          const el = pat.elements[i]!;
          if (ts.isOmittedExpression(el)) continue;
          if (el.dotDotDotToken) return fail(el, "rest element in tuple destructuring is not supported");
          if (el.initializer) return fail(el, "default values in tuple destructuring are not supported");
          const ct = comps[i]!;
          wraps.push(bindElem(el.name, tupleProj(srcCode, i, comps.length), ct, el));
        }
        return composeWraps(wraps);
      }
      if (isListType(srcType)) {
        const elem = srcType.elem;
        const wraps: ((innerCode: string) => string)[] = [];
        for (let i = 0; i < pat.elements.length; i++) {
          const el = pat.elements[i]!;
          if (ts.isOmittedExpression(el)) continue;
          if (el.dotDotDotToken) {
            if (i !== pat.elements.length - 1) return fail(el, "rest element must be last in array destructuring");
            if (el.initializer) return fail(el, "rest element cannot have a default value");
            const restCode = i === 0 ? srcCode : `(List.drop ${i} ${srcCode})`;
            if (ts.isIdentifier(el.name)) freshArraysOut?.add(el.name.text);
            wraps.push(bindElem(el.name, restCode, srcType, el));
            continue;
          }
          let dfltCode: string;
          if (el.initializer) {
            if (isOptionType(elem)) {
              return fail(el, "default values in array destructuring on nullable element types are not supported (JS treats null and undefined differently)");
            }
            const initRaw = transExpr(el.initializer, env, elem, sctx);
            const init = coerceExpr(initRaw, elem, el.initializer, "array destructuring default");
            dfltCode = init.code;
          } else {
            const dflt = defaultCode(elem);
            if (dflt === undefined) {
              return fail(el, `array destructuring on list of ${leanTypeCode(elem)} is not supported (no out-of-bounds default; JS gives undefined)`);
            }
            dfltCode = dflt;
          }
          wraps.push(bindElem(el.name, `(tsListGetD ${srcCode} ${i} ${dfltCode})`, elem, el));
        }
        return composeWraps(wraps);
      }
      return fail(at, `array destructuring requires a tuple or array type (got ${leanTypeCode(srcType)})`);
    }
    return fail(at, "unsupported binding pattern");
  };

  /** Translate `.sort(cmp)` / `.toSorted(cmp)` with a pure 2-arg numeric comparator. */
  const transSortCall = (
    expr: ts.CallExpression,
    recvCode: string,
    recvType: { kind: "list"; elem: LeanType },
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    disallowIdent?: string,
  ): TypedExpr => {
    if (expr.arguments.length === 0) {
      return fail(
        expr,
        `.${ts.isPropertyAccessExpression(expr.expression) ? expr.expression.name.text : "sort"}() without a comparator sorts lexicographically by string coercion and is not supported; pass an explicit pure numeric comparator (a, b) => ...`,
      );
    }
    if (expr.arguments.length !== 1) {
      return fail(expr, `.sort()/.toSorted() takes exactly 1 comparator argument`);
    }
    const elemType = recvType.elem;
    if (canSortElemBeUndefined(elemType)) {
      return fail(
        expr,
        `.sort()/.toSorted() on arrays with nullable/optional/unknown elements (${leanTypeCode(elemType)}) is not supported (JS moves undefined elements to the end without calling the comparator)`,
      );
    }
    const cbNode = expr.arguments[0]!;
    if (disallowIdent && exprReferencesAny(cbNode, new Set([disallowIdent]))) {
      return fail(
        cbNode,
        `.sort() comparator cannot read '${disallowIdent}' while it is being sorted in place (intermediate array state is implementation-defined in JS)`,
      );
    }
    const cmpSctx: StmtCtx = {
      ...sctx,
      canUseWorldState: false,
      mutArrays: new Set(),
      unaliasedArrays: new Set(),
      mutMaps: undefined,
    };
    let cmpCode: string;
    if (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) {
      if (hasAsyncModifier(cbNode)) {
        return fail(cbNode, "async comparators inside .sort()/.toSorted() are not supported");
      }
      if (cbNode.parameters.length !== 2) {
        return fail(cbNode, ".sort()/.toSorted() comparator must take exactly 2 parameters (a, b)");
      }
      const p0 = cbNode.parameters[0]!;
      const p1 = cbNode.parameters[1]!;
      if (
        p0.dotDotDotToken ||
        p1.dotDotDotToken ||
        p0.initializer ||
        p1.initializer ||
        p0.questionToken ||
        p1.questionToken
      ) {
        return fail(cbNode, ".sort()/.toSorted() comparator rest/default/optional parameters are not supported");
      }
      const overrides = new Map<string, LeanType>();
      if (ts.isIdentifier(p0.name)) overrides.set(p0.name.text, elemType);
      else overrides.set("__param0__", elemType);
      if (ts.isIdentifier(p1.name)) overrides.set(p1.name.text, elemType);
      else overrides.set("__param1__", elemType);
      const cb = transLambda(cbNode, env, overrides, "Int", cmpSctx);
      const t1 = cb.type as FunLeanType;
      const t2 = t1.cod as FunLeanType;
      if (isExceptType(t2.cod) || isWorldValType(t2.cod) || isAsyncType(t2.cod)) {
        return fail(cbNode, "throwing, async, or effectful comparators inside .sort()/.toSorted() are not supported");
      }
      if (t2.cod !== "Int") {
        return fail(cbNode, `.sort()/.toSorted() comparator must return a finite number (got ${leanTypeCode(t2.cod)})`);
      }
      cmpCode = cb.code;
    } else {
      const cb = transExpr(cbNode, env, funType(elemType, funType(elemType, "Int")), cmpSctx);
      if (isExceptType(cb.type) || isWorldValType(cb.type) || isAsyncType(cb.type)) {
        return fail(cbNode, "throwing, async, or effectful comparators inside .sort()/.toSorted() are not supported");
      }
      if (
        !isFunType(cb.type) ||
        !isFunType(cb.type.cod) ||
        !sameLeanType(cb.type.dom, elemType) ||
        !sameLeanType(cb.type.cod.dom, elemType) ||
        cb.type.cod.cod !== "Int"
      ) {
        return fail(
          cbNode,
          `.sort()/.toSorted() comparator must be a pure 2-argument numeric function (${leanTypeCode(elemType)} -> ${leanTypeCode(elemType)} -> Int)`,
        );
      }
      cmpCode = cb.code;
    }
    const implSortFn = requireSortImplParam(elemType, expr);
    return { code: `(tsListSort ${implSortFn} ${cmpCode} ${recvCode})`, type: recvType };
  };

  /** Match `(localArr).sort(cmp)` when `localArr` is an unaliased local fresh array. */
  const matchUnaliasedLocalSort = (
    rawExpr: ts.Expression,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
  ): { call: ts.CallExpression; vName: string; curType: { kind: "list"; elem: LeanType } } | undefined => {
    let cur = rawExpr;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    if (
      ts.isCallExpression(cur) &&
      ts.isPropertyAccessExpression(cur.expression) &&
      !cur.expression.questionDotToken &&
      cur.expression.name.text === "sort" &&
      ts.isIdentifier(cur.expression.expression)
    ) {
      const vName = cur.expression.expression.text;
      const curType = env.get(vName);
      if (curType && isListType(curType) && sctx.unaliasedArrays?.has(vName)) {
        return { call: cur, vName, curType };
      }
    }
    return undefined;
  };

  /** Translate a 1-arg list callback (used by .map/.filter/.find/.some/.every/.flatMap/.then). */
  const transUnaryCb = (
    cbNode: ts.Expression,
    elem: LeanType,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    methodName: string,
    expectedCod?: LeanType,
    allowWorld = false,
  ): { code: string; cod: LeanType; usesWorld?: boolean } => {
    if (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) {
      if (cbNode.parameters.length > 1) fail(cbNode, `.${methodName}() callbacks with more than 1 parameter are not supported`);
      const cbCanWorld = allowWorld && Boolean(sctx.canUseWorldState);
      const cbSctx: StmtCtx = { ...sctx, canUseWorldState: cbCanWorld };
      if (cbNode.parameters.length === 0) {
        const zeroCbCtx: StmtCtx = {
          ...cbSctx,
          mutVars: new Set(),
          mutArrays: new Set(),
          unaliasedArrays: new Set(),
          mutMaps: undefined,
          inAsync: hasAsyncModifier(cbNode),
          inExcept: false,
          canUseWorldState: cbCanWorld && !hasAsyncModifier(cbNode),
          expectedReturn: expectedCod,
          loopBreak: undefined,
          loopContinueStep: undefined,
          earlyReturn: undefined,
          switchBreakRest: undefined,
          tryTarget: undefined,
        };
        const body = ts.isBlock(cbNode.body)
          ? transStmts(cbNode.body.statements, env, zeroCbCtx)
          : transExpr(cbNode.body, env, expectedCod, zeroCbCtx);
        if (isWorldValType(body.type)) {
          if (!cbCanWorld) {
            return fail(cbNode, `world-effecting callbacks inside .${methodName}() are not supported in the Lean subset`);
          }
          const v = freshVar("cbArg", env);
          return {
            code: `(fun (${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)}) (${v} : ${leanTypeCode(elem)}) => ${body.code})`,
            cod: body.type.snd,
            usesWorld: true,
          };
        }
        const v = freshVar("cbArg", env);
        return { code: `(fun (${v} : ${leanTypeCode(elem)}) => ${body.code})`, cod: body.type };
      }
      const p0 = cbNode.parameters[0]!;
      const overrides = new Map<string, LeanType>();
      if (ts.isIdentifier(p0.name)) overrides.set(p0.name.text, elem);
      else overrides.set("__param0__", elem);
      const cb = transLambda(cbNode, env, overrides, expectedCod, cbSctx);
      const cod = (cb.type as FunLeanType).cod;
      if (isExceptType(cod)) {
        return fail(cbNode, `throwing callbacks inside .${methodName}() are not yet modelled in the Lean subset`);
      }
      if (isWorldValType(cod)) {
        if (!cbCanWorld) {
          return fail(cbNode, `world-effecting callbacks inside .${methodName}() are not supported in the Lean subset`);
        }
        return {
          code: `(fun (${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)}) => ${cb.code})`,
          cod: cod.snd,
          usesWorld: true,
        };
      }
      return { code: cb.code, cod };
    }
    let unwrapped = cbNode;
    while (ts.isParenthesizedExpression(unwrapped)) unwrapped = unwrapped.expression;
    if (ts.isIdentifier(unwrapped) && isCharCodeType(elem) && !env.has(unwrapped.text)) {
      const resolvedCb = resolveIdentInMod(currentMod, unwrapped.text, unwrapped);
      if (resolvedCb?.kind === "global" && pointFreeFns.has(resolvedCb.canon)) {
        const pf = pointFreeFns.get(resolvedCb.canon)!;
        if (isFunType(pf.type) && pf.type.dom === "Int" && pf.type.cod === "Bool") {
          const spec = specializePointFreeCharCode(resolvedCb.canon, unwrapped);
          return { code: spec.leanName, cod: spec.type.cod };
        }
      }
      if (
        resolvedCb?.kind === "fn" &&
        isLocalPureHelper(resolvedCb.canon, env) &&
        sigs.get(resolvedCb.canon)!.params.length === 1 &&
        isCharCodeParamCandidate(sigs.get(resolvedCb.canon)!, 0, elem)
      ) {
        const spec = specializeCharCodeHelper(resolvedCb.canon, [true], unwrapped);
        return { code: spec.leanName, cod: spec.returnType };
      }
    }
    const cb = transExpr(cbNode, env, undefined, sctx);
    if (!isFunType(cb.type)) return fail(cbNode, `.${methodName}() callback must be a function (got ${leanTypeCode(cb.type)})`);
    if (!sameLeanType(cb.type.dom, elem)) return fail(cbNode, `.${methodName}() callback must accept ${leanTypeCode(elem)} (got ${leanTypeCode(cb.type.dom)})`);
    if (isExceptType(cb.type.cod)) {
      return fail(cbNode, `throwing callbacks inside .${methodName}() are not yet modelled in the Lean subset`);
    }
    return { code: cb.code, cod: cb.type.cod };
  };

  const isNullOrUndefinedExpr = (e: ts.Expression): boolean => {
    const u = ts.isParenthesizedExpression(e) ? e.expression : e;
    return u.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(u) && u.text === "undefined");
  };

  const isUndefinedExpr = (e: ts.Expression): boolean => {
    const u = ts.isParenthesizedExpression(e) ? e.expression : e;
    return ts.isIdentifier(u) && u.text === "undefined";
  };

  const isNullExpr = (e: ts.Expression): boolean => {
    const u = ts.isParenthesizedExpression(e) ? e.expression : e;
    return u.kind === ts.SyntaxKind.NullKeyword;
  };

  /** Structural types whose JS runtime values (objects, arrays, tuples, functions) are always truthy. */
  const isStructuralAlwaysTruthyType = (t: LeanType): boolean =>
    isFunType(t) ||
    isRecordType(t) ||
    isProdType(t) ||
    isListType(t) ||
    isJsSetType(t) ||
    isTaggedUnionType(t) ||
    t === "TsError" ||
    t === "TsRegExpMatch" ||
    t === "TsStatelessRegex";

  /** Types whose non-nullish values (inside `Option T`) are always truthy in JS
   *  (structural objects/arrays/tuples/functions plus provably-object opaque classes/interfaces/host objects). */
  const isAlwaysTruthyType = (t: LeanType): boolean =>
    isStructuralAlwaysTruthyType(t) ||
    (isOpaqueType(t) && objectOpaqueTypes.has(t.name));

  /** Convert a translated expression to its exact JavaScript truthiness (`Boolean(x)`),
   *  or negated falsiness (`!x`) when `negate` is true. For opaque types (including
   *  bare non-Option opaque fields that may be uninitialized under non-strictNullChecks,
   *  `any`, `unknown`, unconstrained `<T>`, or unresolved external types), models
   *  truthiness via a universally-quantified abstract predicate `tsTruthy_<name> : TsOpaque_<name> -> Bool`
   *  (zero axioms; `provePair` rejects mismatches when only one side uses truthiness). */
  const toJsBool = (
    code: string,
    type: LeanType,
    env: Map<string, LeanType>,
    node: ts.Node,
    context: string,
    negate = false,
  ): string => {
    if (type === "Bool") return negate ? `(!${code})` : code;
    if (type === "Int") return negate ? `(decide (${code} = 0))` : `(decide (${code} ≠ 0))`;
    if (type === "String") return negate ? `(decide (${code} = ""))` : `(decide (${code} ≠ ""))`;
    if (type === "TsErr") return negate ? `(!(tsErrTruthy ${code}))` : `(tsErrTruthy ${code})`;
    if (isStructuralAlwaysTruthyType(type)) return negate ? "false" : "true";
    if (isOpaqueType(type)) {
      const pred = requireTruthyParam(type.name);
      return negate ? `(!(${pred} ${code}))` : `(${pred} ${code})`;
    }
    if (isCharCodeType(type)) {
      const v = freshVar("ccVal", env);
      return negate
        ? `(match ${code} with | none => true | some ${v} => decide (${v} = 0))`
        : `(match ${code} with | none => false | some ${v} => decide (${v} ≠ 0))`;
    }
    if (isTypeofUnionType(type)) {
      const len = type.branches.length;
      const arms = type.branches.map((b, i) => {
        const v = freshVar("tuVal", env);
        const innerEnv = new Map(env);
        innerEnv.set(v, b.type);
        const bCode = toJsBool(v, b.type, innerEnv, node, context, negate);
        return `| ${taggedUnionPat(i, len, v)} => ${bCode}`;
      }).join(" ");
      return `(match ${code} with ${arms})`;
    }
    if (isOptionType(type)) {
      const elem = type.elem;
      if (isAlwaysTruthyType(elem)) {
        return negate ? `(${code}.isNone)` : `(${code}.isSome)`;
      }
      const v = freshVar("optVal", env);
      const innerEnv = new Map(env);
      innerEnv.set(v, elem);
      const inner = toJsBool(v, elem, innerEnv, node, context, negate);
      return `(Option.elim ${code} ${negate ? "true" : "false"} (fun (${v} : ${leanTypeCode(elem)}) => ${inner}))`;
    }
    if (isNullishType(type)) {
      const elem = type.elem;
      const v = freshVar("nulVal", env);
      const innerEnv = new Map(env);
      innerEnv.set(v, elem);
      const inner = toJsBool(v, elem, innerEnv, node, context, negate);
      const nullRes = negate ? "true" : "false";
      return `(match ${code} with | .nullVal => ${nullRes} | .undefVal => ${nullRes} | .val ${v} => ${inner})`;
    }
    return fail(node, `${context}: JS truthiness of ${leanTypeCode(type)} is not supported`);
  };

  const immutablePropPathKey = (
    expr: ts.PropertyAccessExpression,
    mutVars: ReadonlySet<string>,
  ): string | undefined => {
    const parts: string[] = [];
    let cur: ts.Expression = expr;
    while (ts.isPropertyAccessExpression(cur)) {
      if (cur.questionDotToken) return undefined;
      parts.push(cur.name.text);
      cur = cur.expression;
    }
    if (!ts.isIdentifier(cur) || mutVars.has(cur.text)) return undefined;
    parts.push(cur.text);
    parts.reverse();
    return parts.join(".");
  };

  const immutableIndexPathKey = (
    expr: ts.ElementAccessExpression,
    mutVars: ReadonlySet<string>,
    mutArrays: ReadonlySet<string>,
  ): string | undefined => {
    if (expr.questionDotToken || !ts.isNumericLiteral(expr.argumentExpression)) return undefined;
    const idx = Number(expr.argumentExpression.text);
    if (!Number.isInteger(idx) || idx < 0) return undefined;
    if (ts.isIdentifier(expr.expression) && !mutVars.has(expr.expression.text) && !mutArrays.has(expr.expression.text)) {
      return `${expr.expression.text}[${idx}]`;
    }
    if (ts.isPropertyAccessExpression(expr.expression)) {
      const base = immutablePropPathKey(expr.expression, mutVars);
      if (base) return `${base}[${idx}]`;
    }
    return undefined;
  };

  interface OptPropChainStep {
    propName: string;
    fieldIdx: number;
    recType: RecordLeanType;
    stepOpt: boolean;
    fieldType: LeanType;
  }
  interface OptPropChainCond {
    prefixCond?: ts.Expression;
    negated?: boolean;
    rootName: string;
    steps: OptPropChainStep[];
    leafOpt: boolean;
    leafInner: LeanType;
    stringOp?: "trim" | "toLowerCase" | "toUpperCase";
    isLength: boolean;
  }
  /** Sound optional-chain truthy condition parser (shared by `if` and ternary):
   *  Recognizes `a?.b`, `!a?.b`, `a.b?.c`, `a?.b?.trim()`, `a?.b?.length`, and `prefix && <chain>`.
   *  NEVER narrows the falsy-of-chain branch (since `a` may be `some` with a falsy property value). */
  const parseOptPropChainCond = (
    cNode: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
  ): OptPropChainCond | undefined => {
    const parseChainOnly = (
      node: ts.Expression,
      prefixCond?: ts.Expression,
      negated = false,
    ): OptPropChainCond | undefined => {
      let cur = node;
      while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
      let stringOp: "trim" | "toLowerCase" | "toUpperCase" | undefined;
      let stringOpOptional = false;
      let isLength = false;
      let lengthOptional = false;
      if (
        ts.isCallExpression(cur) &&
        cur.arguments.length === 0 &&
        ts.isPropertyAccessExpression(cur.expression) &&
        (cur.expression.name.text === "trim" ||
          cur.expression.name.text === "toLowerCase" ||
          cur.expression.name.text === "toUpperCase")
      ) {
        stringOp = cur.expression.name.text;
        stringOpOptional = cur.expression.questionDotToken !== undefined;
        cur = cur.expression.expression;
        while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
      } else if (
        ts.isPropertyAccessExpression(cur) &&
        cur.name.text === "length" &&
        ts.isPropertyAccessExpression(cur.expression)
      ) {
        isLength = true;
        lengthOptional = cur.questionDotToken !== undefined;
        cur = cur.expression;
        while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
      }
      const rawSteps: { propName: string; optionalChain: boolean }[] = [];
      while (ts.isPropertyAccessExpression(cur)) {
        rawSteps.push({ propName: cur.name.text, optionalChain: cur.questionDotToken !== undefined });
        cur = cur.expression;
        while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
      }
      if (rawSteps.length === 0 || !ts.isIdentifier(cur)) return undefined;
      rawSteps.reverse();
      const rootName = cur.text;
      if (mutVars.has(rootName)) return undefined;
      const rootT = env.get(rootName);
      if (!rootT) return undefined;
      let curType: LeanType = rootT;
      const steps: OptPropChainStep[] = [];
      let hasAnyOpt = false;
      for (const rs of rawSteps) {
        const stepOpt = isOptionType(curType);
        if (stepOpt) {
          if (!rs.optionalChain) return undefined;
          hasAnyOpt = true;
        }
        const recType: LeanType = isOptionType(curType) ? curType.elem : curType;
        if (!isRecordType(recType)) return undefined;
        const fieldIdx = recType.fields.findIndex((f) => f.name === rs.propName);
        if (fieldIdx < 0) return undefined;
        const fieldType: LeanType = recType.fields[fieldIdx]!.type;
        steps.push({ propName: rs.propName, fieldIdx, recType, stepOpt, fieldType });
        curType = fieldType;
      }
      const leafOpt = isOptionType(curType);
      if (leafOpt) hasAnyOpt = true;
      const leafInner: LeanType = isOptionType(curType) ? curType.elem : curType;
      if (stringOp) {
        if (leafOpt && !stringOpOptional) return undefined;
        if (leafInner !== "String") return undefined;
      }
      if (isLength) {
        if (leafOpt && !lengthOptional) return undefined;
        if (!isListType(leafInner) && leafInner !== "String") return undefined;
      }
      if (!hasAnyOpt) return undefined;
      return { prefixCond, negated, rootName, steps, leafOpt, leafInner, stringOp, isLength };
    };
    let u = cNode;
    while (ts.isParenthesizedExpression(u)) u = u.expression;
    if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
      return parseChainOnly(u.operand, undefined, true);
    }
    if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
      const withPrefix = parseChainOnly(u.right, u.left, false);
      if (withPrefix) return withPrefix;
    }
    return parseChainOnly(u, undefined, false);
  };

  const emitOptPropChainBranch = (
    parsed: OptPropChainCond,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    condNode: ts.Expression,
    context: string,
    transTruthy: (narrowEnv: Map<string, LeanType>, truthyCtx: StmtCtx) => TypedExpr,
    transFalsy: () => TypedExpr,
    unifyAt: ts.Node,
    unifyWhat: string,
    wrapPrefix: (prefixExpr: TypedExpr, build: (pCode: string, pType: LeanType) => TypedExpr) => TypedExpr,
  ): TypedExpr => {
    const { prefixCond, rootName, steps, leafOpt, leafInner, stringOp, isLength } = parsed;
    const rootLean = leanIdent(rootName);
    const narrowEnv = new Map(env);
    const nextNarrowProps = new Map(sctx.narrowedProps ?? []);
    if (steps[0]!.stepOpt) narrowEnv.set(rootName, steps[0]!.recType);

    const stepInfos: { projCode: string; binder?: string; binderType?: LeanType; valCode: string }[] = [];
    let curBaseCode = rootLean;
    let curPath = rootName;
    for (let i = 0; i < steps.length; i++) {
      const st = steps[i]!;
      curPath = `${curPath}.${st.propName}`;
      const projCode = tupleProj(curBaseCode, st.fieldIdx, st.recType.fields.length);
      const isStepUnwrapped = (i < steps.length - 1 && steps[i + 1]!.stepOpt) || (i === steps.length - 1 && leafOpt);
      if (isStepUnwrapped) {
        const innerT = (st.fieldType as Extract<LeanType, { kind: "option" }>).elem;
        const bVar = freshVar("optProp", narrowEnv);
        nextNarrowProps.set(curPath, { code: bVar, type: innerT });
        stepInfos.push({ projCode, binder: bVar, binderType: innerT, valCode: bVar });
        curBaseCode = bVar;
      } else {
        stepInfos.push({ projCode, valCode: projCode });
        curBaseCode = projCode;
      }
    }
    const truthyCtx: StmtCtx = nextNarrowProps.size > (sctx.narrowedProps?.size ?? 0)
      ? { ...sctx, narrowedProps: nextNarrowProps }
      : sctx;

    const buildBody = (prefixCode?: string): TypedExpr => {
      const truthyRaw = transTruthy(narrowEnv, truthyCtx);
      const falsyRaw = transFalsy();
      const [truthyT, falsyT] = unifyBranches(truthyRaw, falsyRaw, unifyAt, unifyWhat);
      const finalValCode = stepInfos[stepInfos.length - 1]!.valCode;
      const testedCode =
        stringOp === "trim"
          ? `((String.trimAscii ${finalValCode}).toString)`
          : stringOp === "toLowerCase"
            ? `(String.toLower ${finalValCode})`
            : stringOp === "toUpperCase"
              ? `(String.toUpper ${finalValCode})`
              : isLength
                ? `(${finalValCode}.length : Int)`
                : finalValCode;
      const testedType: LeanType = stringOp ? "String" : isLength ? "Int" : leafInner;
      const condCode = toJsBool(testedCode, testedType, narrowEnv, condNode, context, false);
      const optCount =
        (steps[0]!.stepOpt ? 1 : 0) +
        stepInfos.filter((si) => si.binder !== undefined).length +
        (prefixCode !== undefined ? 1 : 0);
      const useThunk = optCount >= 1 && (condCode !== "true" || optCount >= 2);
      const falsyThunk = useThunk ? freshVar("optElse", env) : "";
      const falsyRef = useThunk ? `(${falsyThunk} ())` : falsyT.code;
      let body = condCode === "true" ? truthyT.code : `(if ${condCode} then ${truthyT.code} else ${falsyRef})`;
      for (let i = stepInfos.length - 1; i >= 0; i--) {
        const si = stepInfos[i]!;
        if (si.binder && si.binderType) {
          body = `(Option.elim ${si.projCode} ${falsyRef} (fun (${si.binder} : ${leanTypeCode(si.binderType)}) => ${body}))`;
        }
      }
      if (steps[0]!.stepOpt) {
        body = `(Option.elim ${rootLean} ${falsyRef} (fun (${rootLean} : ${leanTypeCode(steps[0]!.recType)}) => ${body}))`;
      }
      if (prefixCode !== undefined) {
        body = `(if ${prefixCode} then ${body} else ${falsyRef})`;
      }
      if (useThunk) {
        body = `(let ${falsyThunk} : Unit → ${leanTypeCode(truthyT.type)} := fun _ => ${falsyT.code}; ${body})`;
      }
      return { code: body, type: truthyT.type };
    };

    if (prefixCond) {
      const prefRaw = transExpr(prefixCond, env, "Bool", sctx);
      return wrapPrefix(prefRaw, (pCode, pType) => {
        const pBool = toJsBool(pCode, pType, env, prefixCond, context, false);
        return buildBody(pBool);
      });
    }
    return buildBody();
  };

  type TruthyOptionGuardKind = "truthy" | "isSafeInteger" | "isFinite" | "isInteger";
  interface TruthyOptionCheck {
    varName: string;
    negated: boolean;
    innerType: LeanType;
    guardKind: TruthyOptionGuardKind;
    isCharCode?: boolean;
  }

  /** Detect `x` / `!x` on an immutable Option variable, or
   *  `Number.isSafeInteger(x)` / `Number.isFinite(x)` / `Number.isInteger(x)` (and `!` negation)
   *  on an immutable `Option Int` / `charcode` variable for sound truthy-only narrowing.
   *  Only the truthy branch narrows `x` to `innerType`; the falsy branch NEVER narrows `x` to `none`. */
  const parseTruthyOptionCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
  ): TruthyOptionCheck | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    let negated = false;
    while (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken) {
      negated = !negated;
      c = c.operand;
      while (ts.isParenthesizedExpression(c)) c = c.expression;
    }
    if (ts.isIdentifier(c) && !mutVars.has(c.text)) {
      const t = env.get(c.text);
      if (t && isOptionType(t)) {
        return { varName: c.text, negated, innerType: t.elem, guardKind: "truthy" };
      }
      return undefined;
    }
    if (
      ts.isCallExpression(c) &&
      c.arguments.length === 1 &&
      ts.isPropertyAccessExpression(c.expression) &&
      !c.expression.questionDotToken &&
      ts.isIdentifier(c.expression.expression) &&
      c.expression.expression.text === "Number" &&
      isUnshadowedBuiltinInMod(currentMod, "Number", env)
    ) {
      const prop = c.expression.name.text;
      if (prop !== "isSafeInteger" && prop !== "isFinite" && prop !== "isInteger") return undefined;
      let arg = c.arguments[0]!;
      while (ts.isParenthesizedExpression(arg)) arg = arg.expression;
      if (!ts.isIdentifier(arg) || mutVars.has(arg.text)) return undefined;
      const t = env.get(arg.text);
      if (!t) return undefined;
      if (isOptionType(t) && t.elem === "Int") {
        return { varName: arg.text, negated, innerType: "Int", guardKind: prop };
      }
      if (isCharCodeType(t)) {
        return { varName: arg.text, negated, innerType: "Int", guardKind: prop, isCharCode: true };
      }
    }
    return undefined;
  };

  const emitOptionGuardInnerCond = (
    check: Pick<TruthyOptionCheck, "guardKind" | "innerType" | "isCharCode">,
    valVar: string,
    valEnv: Map<string, LeanType>,
    condNode: ts.Node,
    context: string,
  ): string => {
    switch (check.guardKind) {
      case "truthy":
        return toJsBool(valVar, check.innerType, valEnv, condNode, context, false);
      case "isSafeInteger":
        return `(decide (-9007199254740991 ≤ ${valVar} ∧ ${valVar} ≤ 9007199254740991))`;
      case "isFinite":
        return `(${requireNumberIsFiniteParam()} ${valVar})`;
      case "isInteger":
        return check.isCharCode ? "true" : `(${requireNumberIsIntegerParam()} ${valVar})`;
    }
  };

  const emitTruthyOptionBranch = (
    check: TruthyOptionCheck,
    truthyCode: string,
    falsyCode: string,
    resultType: LeanType,
    env: Map<string, LeanType>,
    condNode: ts.Node,
    context: string,
  ): TypedExpr => {
    const vLean = leanIdent(check.varName);
    if (check.guardKind === "truthy" && isAlwaysTruthyType(check.innerType)) {
      return {
        code: `(Option.elim ${vLean} ${falsyCode} (fun (${vLean} : ${leanTypeCode(check.innerType)}) => ${truthyCode}))`,
        type: resultType,
      };
    }
    const valVar = freshVar("optVal", env);
    const valEnv = new Map(env);
    valEnv.set(valVar, check.innerType);
    const innerCond = emitOptionGuardInnerCond(check, valVar, valEnv, condNode, context);
    const falsyVar = freshVar("falsyBr", valEnv);
    return {
      code: `(let ${falsyVar} : ${leanTypeCode(resultType)} := ${falsyCode}; match ${vLean} with | none => ${falsyVar} | some ${valVar} => (if ${innerCond} then (let ${vLean} : ${leanTypeCode(check.innerType)} := ${valVar}; ${truthyCode}) else ${falsyVar}))`,
      type: resultType,
    };
  };

  /** Parse a strict equality check (or disjunction of `===` / conjunction of `!==`) comparing an
   *  immutable `Option T` variable against non-nullish primitive literals.
   *  - `x === lit1 || x === lit2`: when TRUE, `x` is guaranteed to be `some v : T` (never `none`).
   *  - `x !== lit1 && x !== lit2`: when FALSE (else branch), `x` is guaranteed to be `some v : T`. */
  const parseStrictPrimEqOptionCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
  ): { varName: string; innerType: LeanType; negated: boolean; matchExprs: string[] } | undefined => {
    const unwrapP = (e: ts.Expression): ts.Expression => {
      let c = e;
      while (ts.isParenthesizedExpression(c)) c = c.expression;
      return c;
    };
    const isPrimEqInner = (t: LeanType): boolean =>
      t === "Bool" ||
      t === "String" ||
      t === "Int" ||
      (isTypeofUnionType(t) && t.branches.every((b) => b.type === "Bool" || b.type === "String" || b.type === "Int"));
    const literalForInner = (litNode: ts.Expression, innerType: LeanType): string | undefined => {
      const u = unwrapP(litNode);
      let litCode: string | undefined;
      let litType: "Bool" | "String" | "Int" | undefined;
      if (u.kind === ts.SyntaxKind.TrueKeyword) {
        litCode = "true";
        litType = "Bool";
      } else if (u.kind === ts.SyntaxKind.FalseKeyword) {
        litCode = "false";
        litType = "Bool";
      } else if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) {
        litCode = JSON.stringify(u.text);
        litType = "String";
      } else {
        const iv = literalIntValue(u);
        if (iv !== undefined) {
          litCode = iv < 0 ? `(${iv})` : `${iv}`;
          litType = "Int";
        }
      }
      if (!litCode || !litType) return undefined;
      if (innerType === litType) return litCode;
      if (isTypeofUnionType(innerType)) {
        const bi = innerType.branches.findIndex((b) => b.type === litType);
        if (bi !== -1) return taggedUnionInj(bi, innerType.branches.length, litCode);
      }
      return undefined;
    };
    const parseAtom = (
      atom: ts.Expression,
      wantOp: ts.SyntaxKind.EqualsEqualsEqualsToken | ts.SyntaxKind.ExclamationEqualsEqualsToken,
    ): { varName: string; innerType: LeanType; rhsCode: string } | undefined => {
      const u = unwrapP(atom);
      if (!ts.isBinaryExpression(u) || u.operatorToken.kind !== wantOp) return undefined;
      const tryPair = (lhs: ts.Expression, rhs: ts.Expression) => {
        const id = unwrapP(lhs);
        if (!ts.isIdentifier(id) || mutVars.has(id.text)) return undefined;
        const t = env.get(id.text);
        if (!t || !isOptionType(t) || !isPrimEqInner(t.elem)) return undefined;
        const rhsCode = literalForInner(rhs, t.elem);
        if (!rhsCode) return undefined;
        return { varName: id.text, innerType: t.elem, rhsCode };
      };
      return tryPair(u.left, u.right) ?? tryPair(u.right, u.left);
    };
    const u = unwrapP(cond);
    if (ts.isBinaryExpression(u)) {
      const op = u.operatorToken.kind;
      if (op === ts.SyntaxKind.EqualsEqualsEqualsToken) {
        const a = parseAtom(u, ts.SyntaxKind.EqualsEqualsEqualsToken);
        if (a) return { varName: a.varName, innerType: a.innerType, negated: false, matchExprs: [a.rhsCode] };
      } else if (op === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
        const a = parseAtom(u, ts.SyntaxKind.ExclamationEqualsEqualsToken);
        if (a) return { varName: a.varName, innerType: a.innerType, negated: true, matchExprs: [a.rhsCode] };
      } else if (op === ts.SyntaxKind.BarBarToken) {
        const parts = flattenLogicalChain(u, ts.SyntaxKind.BarBarToken);
        const first = parseAtom(parts[0]!, ts.SyntaxKind.EqualsEqualsEqualsToken);
        if (!first) return undefined;
        const matchExprs = [first.rhsCode];
        for (let i = 1; i < parts.length; i++) {
          const a = parseAtom(parts[i]!, ts.SyntaxKind.EqualsEqualsEqualsToken);
          if (!a || a.varName !== first.varName) return undefined;
          matchExprs.push(a.rhsCode);
        }
        return { varName: first.varName, innerType: first.innerType, negated: false, matchExprs };
      } else if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
        const parts = flattenLogicalChain(u, ts.SyntaxKind.AmpersandAmpersandToken);
        const first = parseAtom(parts[0]!, ts.SyntaxKind.ExclamationEqualsEqualsToken);
        if (!first) return undefined;
        const matchExprs = [first.rhsCode];
        for (let i = 1; i < parts.length; i++) {
          const a = parseAtom(parts[i]!, ts.SyntaxKind.ExclamationEqualsEqualsToken);
          if (!a || a.varName !== first.varName) return undefined;
          matchExprs.push(a.rhsCode);
        }
        return { varName: first.varName, innerType: first.innerType, negated: true, matchExprs };
      }
    }
    return undefined;
  };

  const emitStrictPrimEqOptionBranch = (
    check: { varName: string; innerType: LeanType; negated: boolean; matchExprs: string[] },
    matchedCode: string,
    unmatchedCode: string,
    resultType: LeanType,
    env: Map<string, LeanType>,
  ): TypedExpr => {
    const vLean = leanIdent(check.varName);
    const valVar = freshVar("optVal", env);
    const unmatchedVar = freshVar("unmatchBr", env);
    const condCode = check.matchExprs.map((m) => `(decide (${valVar} = ${m}))`).join(" || ");
    return {
      code: `(let ${unmatchedVar} : ${leanTypeCode(resultType)} := ${unmatchedCode}; match ${vLean} with | none => ${unmatchedVar} | some ${valVar} => (if (${condCode}) then (let ${vLean} : ${leanTypeCode(check.innerType)} := ${valVar}; ${matchedCode}) else ${unmatchedVar}))`,
      type: resultType,
    };
  };

  const flattenLogicalChain = (
    e: ts.Expression,
    kind: ts.SyntaxKind.AmpersandAmpersandToken | ts.SyntaxKind.BarBarToken,
  ): ts.Expression[] => {
    let cur = e;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    if (ts.isBinaryExpression(cur) && cur.operatorToken.kind === kind) {
      return [...flattenLogicalChain(cur.left, kind), ...flattenLogicalChain(cur.right, kind)];
    }
    return [cur];
  };

  /** Sound truthy-only narrowing across `&&` / `||` condition chains containing
   *  `Number.isSafeInteger(x)` / `Number.isFinite(x)` / `Number.isInteger(x)` (or Option truthiness).
   *  - For `&&`: narrows `x` to `innerType` along subsequent conjuncts and into `then`, NEVER into `else`.
   *  - For `||` with negated guard (`!Number.isSafeInteger(x) || rhs`): narrows `x` along subsequent
   *    disjuncts and into `else`, NEVER into `then`. */
  const tryEmitOptionGuardChainBranch = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    at: ts.Node,
    context: string,
    transThen: (thenEnv: Map<string, LeanType>) => TypedExpr,
    transElse: (elseEnv: Map<string, LeanType>, thenType: LeanType) => TypedExpr,
    loopStateVars?: string[],
  ): TypedExpr | undefined => {
    let u = cond;
    while (ts.isParenthesizedExpression(u)) u = u.expression;
    if (!ts.isBinaryExpression(u)) return undefined;
    const op = u.operatorToken.kind;
    if (op !== ts.SyntaxKind.AmpersandAmpersandToken && op !== ts.SyntaxKind.BarBarToken) return undefined;
    const isAnd = op === ts.SyntaxKind.AmpersandAmpersandToken;
    const parts = flattenLogicalChain(u, op);
    if (parts.length < 2) return undefined;

    type ChainStep =
      | { kind: "optGuard"; part: ts.Expression; check: TruthyOptionCheck }
      | { kind: "nullCheck"; part: ts.Expression; varName: string; innerType: LeanType }
      | { kind: "expr"; part: ts.Expression; typed: TypedExpr; stepEnv: Map<string, LeanType> };

    // First scan to check if any part introduces a truthy-only option guard (or a multi-part null-check chain).
    const scanEnv = new Map(env);
    let hasNarrowingStep = false;
    for (const part of parts) {
      const tc = parseTruthyOptionCheck(part, scanEnv, sctx.mutVars);
      if (tc && (isAnd ? !tc.negated : tc.negated)) {
        if (tc.guardKind !== "truthy" || !isAlwaysTruthyType(tc.innerType) || parts.length >= 3) {
          hasNarrowingStep = true;
        }
        scanEnv.set(tc.varName, tc.innerType);
        continue;
      }
      const nc = parseNullCheck(part, scanEnv);
      if (nc && (isAnd ? !nc.isNullCheck : nc.isNullCheck)) {
        if (parts.length >= 3) hasNarrowingStep = true;
        scanEnv.set(nc.varName, nc.innerType);
      }
    }
    if (!hasNarrowingStep) return undefined;

    const steps: ChainStep[] = [];
    const curEnv = new Map(env);
    let hasWorldCond = false;
    let hasExceptCond = false;
    for (const part of parts) {
      const tc = parseTruthyOptionCheck(part, curEnv, sctx.mutVars);
      if (tc && (isAnd ? !tc.negated : tc.negated)) {
        steps.push({ kind: "optGuard", part, check: tc });
        curEnv.set(tc.varName, tc.innerType);
        continue;
      }
      const nc = parseNullCheck(part, curEnv);
      if (nc && (isAnd ? !nc.isNullCheck : nc.isNullCheck)) {
        steps.push({ kind: "nullCheck", part, varName: nc.varName, innerType: nc.innerType });
        curEnv.set(nc.varName, nc.innerType);
        continue;
      }
      const typed = transExpr(part, curEnv, "Bool", sctx);
      if (isWorldValType(typed.type)) hasWorldCond = true;
      if (isExceptType(typed.type)) hasExceptCond = true;
      steps.push({ kind: "expr", part, typed, stepEnv: new Map(curEnv) });
    }
    if (hasWorldCond && hasExceptCond) {
      return fail(cond, "mixing throwing and stateful world-threaded conditions in a narrowed logical chain is not supported");
    }

    const thenRaw = transThen(isAnd ? curEnv : new Map(env));
    const elseRaw = transElse(isAnd ? new Map(env) : curEnv, thenRaw.type);
    let thenAdj = thenRaw;
    let elseAdj = elseRaw;
    if (hasWorldCond && !loopStateVars) {
      thenAdj = liftToWorldVal(thenAdj);
      elseAdj = liftToWorldVal(elseAdj);
    }
    if (hasExceptCond) {
      const liftEx = (e: TypedExpr): TypedExpr =>
        isExceptType(e.type) ? e : { code: `(Except.ok ${e.code})`, type: exceptType(e.type) };
      thenAdj = liftEx(thenAdj);
      elseAdj = liftEx(elseAdj);
    }
    const [thenT, elseT] = unifyBranches(thenAdj, elseAdj, at, context);
    const resultType = thenT.type;
    const narrowedCode = isAnd ? thenT.code : elseT.code;
    const shortCode = isAnd ? elseT.code : thenT.code;

    const shortRef = hasWorldCond ? freshVar("shortBrFn", env) : freshVar("shortBr", env);
    const emitShort = (): string => (hasWorldCond ? `(${shortRef} ${WORLD_VAR})` : shortRef);

    let body = narrowedCode;
    for (let i = steps.length - 1; i >= 0; i--) {
      const st = steps[i]!;
      if (st.kind === "optGuard") {
        const vLean = leanIdent(st.check.varName);
        const valVar = freshVar("optVal", env);
        const valEnv = new Map(env);
        valEnv.set(valVar, st.check.innerType);
        const innerCond = emitOptionGuardInnerCond(st.check, valVar, valEnv, st.part, context);
        body = `(match ${vLean} with | none => ${emitShort()} | some ${valVar} => (if ${innerCond} then (let ${vLean} : ${leanTypeCode(st.check.innerType)} := ${valVar}; ${body}) else ${emitShort()}))`;
      } else if (st.kind === "nullCheck") {
        const vLean = leanIdent(st.varName);
        body = `(Option.elim ${vLean} ${emitShort()} (fun (${vLean} : ${leanTypeCode(st.innerType)}) => ${body}))`;
      } else {
        const wrapBool = (c: string, t: LeanType): string =>
          t === "Bool" ? c : toJsBool(c, t, st.stepEnv, st.part, context, false);
        if (isWorldValType(st.typed.type)) {
          const pVar = freshVar("wRes", st.stepEnv);
          const bv = freshVar("wVal", st.stepEnv);
          const condBool = wrapBool(bv, st.typed.type.snd);
          const stepIf = isAnd
            ? `(if ${condBool} then ${body} else ${emitShort()})`
            : `(if ${condBool} then ${emitShort()} else ${body})`;
          body = `(let ${pVar} : ${leanTypeCode(st.typed.type)} := ${st.typed.code}; let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := ${pVar}.1; let ${bv} : ${leanTypeCode(st.typed.type.snd)} := ${pVar}.2; ${stepIf})`;
        } else if (isExceptType(st.typed.type)) {
          const ev = freshVar("exCond", st.stepEnv);
          const errV = freshVar("exErr", st.stepEnv);
          const condBool = wrapBool(ev, st.typed.type.elem);
          const stepIf = isAnd
            ? `(if ${condBool} then ${body} else ${emitShort()})`
            : `(if ${condBool} then ${emitShort()} else ${body})`;
          body = `(match ${st.typed.code} with | Except.error ${errV} => Except.error ${errV} | Except.ok ${ev} => ${stepIf})`;
        } else {
          const condBool = wrapBool(st.typed.code, st.typed.type);
          body = isAnd
            ? `(if ${condBool} then ${body} else ${emitShort()})`
            : `(if ${condBool} then ${emitShort()} else ${body})`;
        }
      }
    }
    if (hasWorldCond) {
      return {
        code: `(let ${shortRef} : ${leanTypeCode(WORLD_TYPE)} → ${leanTypeCode(resultType)} := fun (${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)}) => ${shortCode}; ${body})`,
        type: resultType,
      };
    }
    return {
      code: `(let ${shortRef} : ${leanTypeCode(resultType)} := ${shortCode}; ${body})`,
      type: resultType,
    };
  };

  const resolveTaggedLiteralKey = (
    node: ts.Expression,
    tagType: "Bool" | "String",
    env: Map<string, LeanType>,
  ): string | undefined => {
    let lit = node;
    while (ts.isParenthesizedExpression(lit)) lit = lit.expression;
    if (tagType === "Bool") {
      if (lit.kind === ts.SyntaxKind.TrueKeyword) return "true";
      if (lit.kind === ts.SyntaxKind.FalseKeyword) return "false";
      return undefined;
    }
    if (ts.isStringLiteral(lit) || ts.isNoSubstitutionTemplateLiteral(lit)) return lit.text;
    if (ts.isPropertyAccessExpression(lit) && ts.isIdentifier(lit.expression) && !env.has(lit.expression.text)) {
      const eInfo = resolveEnumInTypeEnv(currentMod.typeEnv, lit.expression.text);
      if (eInfo && eInfo.kind === "string") {
        const val = eInfo.members.get(lit.name.text);
        if (typeof val === "string") return val;
      }
    }
    return undefined;
  };

  /** Detect discriminated-union tag checks like `res.ok`, `!res.ok`, `res.ok === true`,
   *  `res.ok === false`, `res.kind === "ok"`, `res.kind !== "err"`. */
  const parseTaggedUnionCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
  ): { varName: string; unionType: TaggedUnionLeanType; matchIdx: number; negated: boolean } | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    let negated = false;
    if (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken) {
      negated = true;
      c = c.operand;
      while (ts.isParenthesizedExpression(c)) c = c.expression;
    }
    const checkPropAccess = (e: ts.Expression): { varName: string; unionType: TaggedUnionLeanType } | undefined => {
      let u = e;
      while (ts.isParenthesizedExpression(u)) u = u.expression;
      if (!ts.isPropertyAccessExpression(u) || !ts.isIdentifier(u.expression)) return undefined;
      const varName = u.expression.text;
      if (mutVars.has(varName)) return undefined;
      const t = env.get(varName);
      if (!t || !isTaggedUnionType(t) || u.name.text !== t.tagField) return undefined;
      return { varName, unionType: t };
    };
    // Direct `res.ok` or `!res.ok`
    const direct = checkPropAccess(c);
    if (direct && direct.unionType.tagType === "Bool") {
      const trueIdx = direct.unionType.branches.findIndex((b) => b.tagKey === "true");
      if (trueIdx === -1) return undefined;
      return { varName: direct.varName, unionType: direct.unionType, matchIdx: trueIdx, negated };
    }
    // Comparison `res.tag === lit` / `res.tag !== lit`
    if (ts.isBinaryExpression(c)) {
      const op = c.operatorToken.kind;
      const isEq = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken;
      const isNeq = op === ts.SyntaxKind.ExclamationEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
      if (!isEq && !isNeq) return undefined;
      const leftInfo = checkPropAccess(c.left);
      const rightInfo = checkPropAccess(c.right);
      const info = leftInfo ?? rightInfo;
      const litNode = leftInfo ? c.right : c.left;
      if (!info) return undefined;
      const tagKey = resolveTaggedLiteralKey(litNode, info.unionType.tagType, env);
      if (tagKey === undefined) return undefined;
      const matchIdx = info.unionType.branches.findIndex((b) => b.tagKey === tagKey);
      if (matchIdx === -1) return undefined;
      return {
        varName: info.varName,
        unionType: info.unionType,
        matchIdx,
        negated: negated ? isEq : isNeq,
      };
    }
    return undefined;
  };

  /** Detect `typeof x === "string"` / `typeof x !== "string"` / `Array.isArray(x)` (and `!` negation)
   *  on an immutable `typeofUnion`-typed variable for sound branch narrowing. */
  const parseTypeofUnionCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
    uncheckedCastVars?: ReadonlySet<string>,
  ): { varName: string; unionType: TypeofUnionLeanType; matchIdx: number; negated: boolean } | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    let negated = false;
    if (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken) {
      negated = true;
      c = c.operand;
      while (ts.isParenthesizedExpression(c)) c = c.expression;
    }
    // Sound `Array.isArray(x)` narrowing when exactly one branch is an array and every other branch is provably non-array.
    if (
      ts.isCallExpression(c) &&
      c.arguments.length === 1 &&
      ts.isPropertyAccessExpression(c.expression) &&
      ts.isIdentifier(c.expression.expression) &&
      c.expression.expression.text === "Array" &&
      !env.has("Array") &&
      c.expression.name.text === "isArray"
    ) {
      let inner: ts.Expression = c.arguments[0]!;
      while (ts.isParenthesizedExpression(inner)) inner = inner.expression;
      if (ts.isIdentifier(inner) && !mutVars.has(inner.text) && !uncheckedCastVars?.has(inner.text)) {
        const t = env.get(inner.text);
        if (t && isTypeofUnionType(t)) {
          const listBranches = t.branches
            .map((b, i) => ({ b, i }))
            .filter(({ b }) => isListType(b.type) || isProdType(b.type) || b.type === "TsRegExpMatch");
          const nonArrayBranches = t.branches.filter(
            (b) =>
              b.type === "String" ||
              b.type === "Int" ||
              b.type === "Bool" ||
              b.type === "Unit" ||
              b.type === "TsError" ||
              isRecordType(b.type) ||
              isTaggedUnionType(b.type),
          );
          if (listBranches.length === 1 && nonArrayBranches.length === t.branches.length - 1) {
            return {
              varName: inner.text,
              unionType: t,
              matchIdx: listBranches[0]!.i,
              negated,
            };
          }
        }
      }
    }
    if (!ts.isBinaryExpression(c)) return undefined;
    const op = c.operatorToken.kind;
    const isEq = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken;
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    if (!isEq && !isNeq) return undefined;
    const checkSide = (a: ts.Expression, b: ts.Expression): { varName: string; unionType: TypeofUnionLeanType; tag: string } | undefined => {
      let ua = a;
      let ub = b;
      while (ts.isParenthesizedExpression(ua)) ua = ua.expression;
      while (ts.isParenthesizedExpression(ub)) ub = ub.expression;
      if (!ts.isTypeOfExpression(ua) || !ts.isStringLiteral(ub)) return undefined;
      let inner: ts.Expression = ua.expression;
      while (ts.isParenthesizedExpression(inner)) inner = inner.expression;
      if (!ts.isIdentifier(inner) || mutVars.has(inner.text)) return undefined;
      const t = env.get(inner.text);
      if (!t || !isTypeofUnionType(t)) return undefined;
      return { varName: inner.text, unionType: t, tag: ub.text };
    };
    const info = checkSide(c.left, c.right) ?? checkSide(c.right, c.left);
    if (!info) return undefined;
    const matchIdx = info.unionType.branches.findIndex((b) => b.tag === info.tag);
    if (matchIdx === -1) return undefined;
    return {
      varName: info.varName,
      unionType: info.unionType,
      matchIdx,
      negated: negated ? isEq : isNeq,
    };
  };

  /** Build a `match` over a `typeofUnion` variable, narrowing `varName` in every branch arm. */
  const emitTypeofUnionMatch = (
    varName: string,
    unionType: TypeofUnionLeanType,
    env: Map<string, LeanType>,
    at: ts.Node,
    what: string,
    buildArm: (branchIdx: number, armEnv: Map<string, LeanType>) => TypedExpr,
  ): TypedExpr => {
    const vLean = leanIdent(varName);
    const len = unionType.branches.length;
    const armResults: { pat: string; expr: TypedExpr }[] = [];
    for (let bi = 0; bi < len; bi++) {
      const armEnv = new Map(env);
      armEnv.set(varName, unionType.branches[bi]!.type);
      const armExpr = buildArm(bi, armEnv);
      armResults.push({ pat: taggedUnionPat(bi, len, vLean), expr: armExpr });
    }
    const unifiedArms = armResults.map((a) => a.expr);
    for (let i = 1; i < unifiedArms.length; i++) {
      const [u0, ui] = unifyBranches(unifiedArms[0]!, unifiedArms[i]!, at, what);
      unifiedArms[0] = u0;
      unifiedArms[i] = ui;
    }
    const unifiedType = unifiedArms[0]!.type;
    for (let i = 0; i < unifiedArms.length; i++) {
      if (!sameLeanType(unifiedArms[i]!.type, unifiedType)) {
        unifiedArms[i] = coerceExpr(unifiedArms[i]!, unifiedType, at, what);
      }
    }
    const armsCode = armResults.map((a, i) => `| ${a.pat} => ${unifiedArms[i]!.code}`).join(" ");
    return { code: `(match ${vLean} with ${armsCode})`, type: unifiedType };
  };

  /** Collect every validated Error subclass ctorTag whose inheritance chain contains `targetTag`. */
  const collectMatchingErrorTags = (targetTag: string): string[] => {
    for (const mod of loadedModules.values()) {
      for (const clsName of mod.errorClasses.keys()) {
        validateErrorSubclass(mod, clsName, mod.sf);
      }
    }
    const tags = [targetTag];
    for (const info of validatedErrorClasses.values()) {
      if (info.ctorTag !== targetTag && info.ancestorTags.includes(targetTag)) {
        tags.push(info.ctorTag);
      }
    }
    return tags;
  };

  /** Resolve `Error` / `TypeError` / `RangeError` / `SyntaxError` / validated `Error` subclass in `instanceof`. */
  const resolveInstanceOfErrorTarget = (
    rhs: ts.Expression,
    env: Map<string, LeanType>,
  ): { isBaseError: boolean; targetTag: string } | undefined => {
    if (!ts.isIdentifier(rhs) || env.has(rhs.text)) return undefined;
    const name = rhs.text;
    const res = resolveIdentInMod(currentMod, name, rhs);
    if (res?.kind === "errorClass") {
      return { isBaseError: false, targetTag: res.info.ctorTag };
    }
    if (!res && BUILTIN_ERROR_CTORS.has(name)) {
      return { isBaseError: name === "Error", targetTag: name };
    }
    return undefined;
  };

  /** Parse `typeof x === "object"` / `typeof x !== "object"` (with optional `!` negation)
   *  on an immutable `Option (TypeofUnion)` or `Option Record` variable. */
  const parseTypeofObjectOnOption = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
  ): { varName: string; innerType: LeanType; negated: boolean } | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    let negated = false;
    if (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken) {
      negated = true;
      c = c.operand;
      while (ts.isParenthesizedExpression(c)) c = c.expression;
    }
    if (!ts.isBinaryExpression(c)) return undefined;
    const op = c.operatorToken.kind;
    const isEq = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken;
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    if (!isEq && !isNeq) return undefined;
    const matchSide = (a: ts.Expression, b: ts.Expression): { varName: string; innerType: LeanType } | undefined => {
      let ua = a;
      let ub = b;
      while (ts.isParenthesizedExpression(ua)) ua = ua.expression;
      while (ts.isParenthesizedExpression(ub)) ub = ub.expression;
      if (!ts.isTypeOfExpression(ua) || !ts.isStringLiteral(ub) || ub.text !== "object") return undefined;
      let inner: ts.Expression = ua.expression;
      while (ts.isParenthesizedExpression(inner)) inner = inner.expression;
      if (!ts.isIdentifier(inner) || mutVars.has(inner.text)) return undefined;
      const t = env.get(inner.text);
      if (!t || !isOptionType(t)) return undefined;
      const elem = t.elem;
      if (isTypeofUnionType(elem) && elem.branches.some((br) => br.tag === "object")) {
        return { varName: inner.text, innerType: elem };
      }
      if (typeofTagOf(elem) === "object") {
        return { varName: inner.text, innerType: elem };
      }
      return undefined;
    };
    const hit = matchSide(c.left, c.right) ?? matchSide(c.right, c.left);
    if (!hit) return undefined;
    return { varName: hit.varName, innerType: hit.innerType, negated: negated ? isEq : isNeq };
  };

  /** Parse `'prop' in obj` or `!('prop' in obj)` where `obj` is an immutable structural record
   *  with optional field `prop` (not in Object.prototype). */
  const parseOptionalFieldInCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
  ): { varName: string; propName: string; recType: RecordLeanType; negated: boolean } | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    let negated = false;
    if (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken) {
      negated = true;
      c = c.operand;
      while (ts.isParenthesizedExpression(c)) c = c.expression;
    }
    if (!ts.isBinaryExpression(c) || c.operatorToken.kind !== ts.SyntaxKind.InKeyword) return undefined;
    let l = c.left;
    let r = c.right;
    while (ts.isParenthesizedExpression(l)) l = l.expression;
    while (ts.isParenthesizedExpression(r)) r = r.expression;
    if (!ts.isStringLiteral(l) && !ts.isNoSubstitutionTemplateLiteral(l)) return undefined;
    if (!ts.isIdentifier(r) || mutVars.has(r.text)) return undefined;
    const propName = l.text;
    if (OBJECT_PROTO_KEYS.has(propName)) return undefined;
    const rt = env.get(r.text);
    if (!rt || !isRecordType(rt)) return undefined;
    const field = rt.fields.find((f) => f.name === propName);
    if (!field || !isOptionType(field.type)) return undefined;
    return { varName: r.text, propName, recType: rt, negated };
  };

  /** True when `e` is `objName.propName` (without optional chaining). */
  const isSimpleFieldRead = (e: ts.Expression, objName: string, propName: string): boolean => {
    let cur = e;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    return (
      ts.isPropertyAccessExpression(cur) &&
      !cur.questionDotToken &&
      ts.isIdentifier(cur.expression) &&
      cur.expression.text === objName &&
      cur.name.text === propName
    );
  };

  /** True when `e` is a pure JS expression that provably evaluates to `false` whenever
   *  `objName.propName` is `undefined` or `null` (so guarding with `'prop' in obj` is
   *  100% invariant to absent property vs `{ prop: undefined }` / `{ prop: null }`). */
  const isProvablyFalseWhenFieldNullish = (
    e: ts.Expression,
    objName: string,
    propName: string,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
  ): boolean => {
    let cur = e;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    if (ts.isBinaryExpression(cur) && cur.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
      return isProvablyFalseWhenFieldNullish(cur.left, objName, propName, env, sctx);
    }
    if (
      ts.isCallExpression(cur) &&
      ts.isIdentifier(cur.expression) &&
      cur.expression.text === "Boolean" &&
      !env.has("Boolean") &&
      cur.arguments.length === 1 &&
      isSimpleFieldRead(cur.arguments[0]!, objName, propName)
    ) {
      return true;
    }
    if (ts.isBinaryExpression(cur)) {
      const op = cur.operatorToken.kind;
      if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken) {
        const other = isSimpleFieldRead(cur.left, objName, propName)
          ? cur.right
          : isSimpleFieldRead(cur.right, objName, propName)
            ? cur.left
            : undefined;
        if (other) {
          let uo = other;
          while (ts.isParenthesizedExpression(uo)) uo = uo.expression;
          if (
            ts.isStringLiteral(uo) ||
            ts.isNoSubstitutionTemplateLiteral(uo) ||
            ts.isNumericLiteral(uo) ||
            uo.kind === ts.SyntaxKind.TrueKeyword ||
            uo.kind === ts.SyntaxKind.FalseKeyword
          ) {
            return true;
          }
          try {
            const ot = transExpr(uo, env, undefined, sctx);
            if (ot.type === "String" || ot.type === "Int" || ot.type === "Bool") return true;
          } catch {
            return false;
          }
        }
      }
    }
    return false;
  };

  /** Detect `err instanceof Error` / `err instanceof SubError` (or negated) on an immutable `TsErr` variable. */
  const parseInstanceOfErrorCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
  ): { varName: string; negated: boolean; isBaseError: boolean; targetTag: string } | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    let negated = false;
    if (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken) {
      negated = true;
      c = c.operand;
      while (ts.isParenthesizedExpression(c)) c = c.expression;
    }
    if (
      ts.isBinaryExpression(c) &&
      c.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword &&
      ts.isIdentifier(c.left) &&
      !mutVars.has(c.left.text) &&
      env.get(c.left.text) === "TsErr"
    ) {
      const target = resolveInstanceOfErrorTarget(c.right, env);
      if (target) {
        return { varName: c.left.text, negated, isBaseError: target.isBaseError, targetTag: target.targetTag };
      }
    }
    return undefined;
  };

  const materializeNarrowedUnionRecord = (info: NarrowedUnionInfo): { code: string; type: RecordLeanType } => {
    const branch = info.unionType.branches[info.branchIdx]!;
    const fullRecord = recordType([
      { name: info.unionType.tagField, type: info.unionType.tagType },
      ...branch.payload.fields,
    ]);
    const payloadFields = branch.payload.fields;
    const parts = fullRecord.fields.map((f) => {
      if (f.name === info.unionType.tagField) return branch.tagCode;
      const pi = payloadFields.findIndex((pf) => pf.name === f.name);
      return tupleProj(info.payloadVar, pi, payloadFields.length);
    });
    return { code: tupleExpr(parts), type: fullRecord };
  };

  const extractExpectedTagLiterals = (
    typeNode: ts.TypeNode | undefined,
    tagField: string,
    tagType: "Bool" | "String",
    typeEnv: ModuleTypeEnv,
    seenTargets: Set<string> = new Set(),
  ): Set<string> | undefined => {
    if (!typeNode) return undefined;
    let targetNode = typeNode;
    let targetEnv = typeEnv;
    while (true) {
      while (ts.isParenthesizedTypeNode(targetNode)) targetNode = targetNode.type;
      if (ts.isTypeReferenceNode(targetNode) && ts.isIdentifier(targetNode.typeName) && !targetNode.typeArguments?.length) {
        const rName = targetNode.typeName.text;
        const key = `${targetEnv.dir}:${rName}`;
        if (seenTargets.has(key)) break;
        const localAlias = targetEnv.typeAliases.get(rName);
        if (localAlias) {
          seenTargets = new Set(seenTargets);
          seenTargets.add(key);
          targetNode = localAlias;
          continue;
        }
        const cross = resolveCrossFileTypeDecl(targetEnv, rName, new Set());
        if (cross?.kind === "alias") {
          seenTargets = new Set(seenTargets);
          seenTargets.add(key);
          targetNode = cross.node;
          targetEnv = cross.env;
          continue;
        }
      }
      break;
    }
    if (ts.isUnionTypeNode(targetNode)) {
      const nonNullish = targetNode.types.filter((m) => !isNullishTypeNode(m));
      if (nonNullish.length === 1) {
        return extractExpectedTagLiterals(nonNullish[0]!, tagField, tagType, targetEnv, seenTargets);
      }
      if (nonNullish.length >= 2) {
        const unionAllowed = new Set<string>();
        for (const m of nonNullish) {
          const sub = extractExpectedTagLiterals(m, tagField, tagType, targetEnv, seenTargets);
          if (!sub) return undefined;
          for (const k of sub) unionAllowed.add(k);
        }
        return unionAllowed.size > 0 ? unionAllowed : undefined;
      }
    }
    const prop = resolveIndexedPropertyTypeNode(targetNode, tagField, targetEnv, new Set());
    if (!prop) return undefined;
    const collect = (n: ts.TypeNode, env: ModuleTypeEnv, seen: Set<string>): Set<string> | undefined => {
      let cur = n;
      while (ts.isParenthesizedTypeNode(cur)) cur = cur.type;
      if (ts.isLiteralTypeNode(cur)) {
        if (tagType === "Bool") {
          if (cur.literal.kind === ts.SyntaxKind.TrueKeyword) return new Set(["true"]);
          if (cur.literal.kind === ts.SyntaxKind.FalseKeyword) return new Set(["false"]);
        } else if (tagType === "String" && ts.isStringLiteral(cur.literal)) {
          return new Set([cur.literal.text]);
        }
        return undefined;
      }
      if (ts.isUnionTypeNode(cur)) {
        const out = new Set<string>();
        for (const m of cur.types) {
          const sub = collect(m, env, seen);
          if (!sub) return undefined;
          for (const k of sub) out.add(k);
        }
        return out.size > 0 ? out : undefined;
      }
      if (ts.isTypeReferenceNode(cur) && ts.isIdentifier(cur.typeName) && !cur.typeArguments?.length) {
        const rName = cur.typeName.text;
        if (seen.has(rName)) return undefined;
        const nextSeen = new Set(seen);
        nextSeen.add(rName);
        const localAlias = env.typeAliases.get(rName);
        if (localAlias) return collect(localAlias, env, nextSeen);
        const cross = resolveCrossFileTypeDecl(env, rName, new Set());
        if (cross?.kind === "alias") return collect(cross.node, cross.env, nextSeen);
      }
      if (tagType === "String" && ts.isTypeReferenceNode(cur) && ts.isQualifiedName(cur.typeName) && ts.isIdentifier(cur.typeName.left)) {
        const enumName = cur.typeName.left.text;
        const memberName = cur.typeName.right.text;
        let eDecl = env.enums.get(enumName);
        if (!eDecl) {
          const cross = resolveCrossFileTypeDecl(env, enumName, new Set());
          if (cross?.kind === "enum") eDecl = cross.node;
        }
        if (eDecl) {
          const mv = resolveEnumMemberValue(eDecl, memberName);
          if (mv?.kind === "string") return new Set([mv.value]);
        }
      }
      return undefined;
    };
    return collect(prop.node, prop.env, new Set());
  };

  const checkNarrowedTagCompat = (
    expr: ts.Expression,
    targetTypeNode: ts.TypeNode | undefined,
    targetEnv: ModuleTypeEnv,
    sctx: StmtCtx,
  ): void => {
    if (!targetTypeNode || !sctx.narrowedUnion || sctx.narrowedUnion.size === 0) return;
    let cur = expr;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    if (!ts.isIdentifier(cur) || sctx.mutVars.has(cur.text)) return;
    const info = sctx.narrowedUnion.get(cur.text);
    if (!info) return;
    const branch = info.unionType.branches[info.branchIdx]!;
    const allowed = extractExpectedTagLiterals(targetTypeNode, info.unionType.tagField, info.unionType.tagType, targetEnv);
    if (allowed && !allowed.has(branch.tagKey)) {
      fail(
        expr,
        `narrowed union variant '${info.unionType.tagField}=${branch.tagKey}' is incompatible with expected '${info.unionType.tagField}' literal type`,
      );
    }
  };

  const extractMapTypeAnnotation = (
    typeNode: ts.TypeNode | undefined,
    typeEnv: ModuleTypeEnv,
  ): { keyNode: ts.TypeNode; valNode: ts.TypeNode } | undefined => {
    if (!typeNode) return undefined;
    let cur = typeNode;
    while (ts.isParenthesizedTypeNode(cur)) cur = cur.type;
    if (ts.isTypeReferenceNode(cur) && ts.isIdentifier(cur.typeName)) {
      const rn = cur.typeName.text;
      if ((rn === "Map" || rn === "ReadonlyMap") && cur.typeArguments?.length === 2) {
        return { keyNode: cur.typeArguments[0]!, valNode: cur.typeArguments[1]! };
      }
      if (rn === "Readonly" && cur.typeArguments?.length === 1) {
        return extractMapTypeAnnotation(cur.typeArguments[0]!, typeEnv);
      }
      const localAlias = typeEnv.typeAliases.get(rn);
      if (localAlias && !cur.typeArguments?.length) {
        return extractMapTypeAnnotation(localAlias, typeEnv);
      }
    }
    return undefined;
  };

  const isUnshadowedBuiltinCtor = (ctorName: string, env: Map<string, LeanType>, sctx?: StmtCtx): boolean =>
    isUnshadowedBuiltinInMod(currentMod, ctorName, env, sctx);

  const parseNewMapExpr = (
    newExpr: ts.NewExpression,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    mapTypeAnn?: { keyNode: ts.TypeNode; valNode: ts.TypeNode },
  ): { code: string; keyType: LeanType; valType: LeanType; valUndefOnly: boolean } => {
    if (!isUnshadowedBuiltinCtor("Map", env, sctx)) {
      return fail(newExpr, "shadowed 'Map' constructor is not supported");
    }
    const args = newExpr.arguments ?? [];
    if (args.length > 1) return fail(newExpr, "new Map() takes at most 1 argument");
    const keyNode = newExpr.typeArguments?.length === 2 ? newExpr.typeArguments[0] : mapTypeAnn?.keyNode;
    const valNode = newExpr.typeArguments?.length === 2 ? newExpr.typeArguments[1] : mapTypeAnn?.valNode;
    const annKeyType = keyNode ? annotationType(keyNode, "Map key type", newExpr) : undefined;
    const annValType = valNode ? annotationType(valNode, "Map value type", newExpr) : undefined;

    const validateKeyValTypes = (kType: LeanType, vType: LeanType, at: ts.Node): boolean => {
      if (kType !== "String" && kType !== "Bool" && kType !== "Int") {
        fail(at, `Map key type must be string, boolean, or static finite number (got ${leanTypeCode(kType)})`);
      }
      if (
        vType === "TsErr" ||
        isFunType(vType) ||
        isAsyncType(vType) ||
        isExceptType(vType) ||
        isTryExceptType(vType) ||
        isOutcomeType(vType) ||
        isNeverType(vType) ||
        isWorldValType(vType) ||
        isWorldExceptType(vType) ||
        typeContainsFun(vType)
      ) {
        fail(at, `Map value type ${leanTypeCode(vType)} is not supported in the Lean subset`);
      }
      const valElemCheck = isOptionType(vType) ? vType.elem : vType;
      const isBadOpaque =
        isOpaqueType(valElemCheck) &&
        (valElemCheck.name === "any" || valElemCheck.name === "unknown" || valElemCheck.name.startsWith("TParam_"));
      if (isBadOpaque || isNullishType(vType) || isNullishLitType(vType)) return false;
      if (isOptionType(vType)) return Boolean(valNode && isUndefOnlyTypeNode(valNode));
      return true;
    };

    if (args.length === 0) {
      if (!annKeyType || !annValType) {
        return fail(newExpr, "empty 'new Map()' requires explicit key and value type arguments (e.g. 'new Map<string, number>()')");
      }
      const valUndefOnly = validateKeyValTypes(annKeyType, annValType, newExpr);
      return {
        code: `([] : List (${leanTypeCode(annKeyType)} × ${leanTypeCode(annValType)}))`,
        keyType: annKeyType,
        valType: annValType,
        valUndefOnly,
      };
    }

    let arg = args[0]!;
    while (
      ts.isParenthesizedExpression(arg) ||
      ts.isSatisfiesExpression(arg) ||
      (ts.isAsExpression(arg) && ts.isTypeReferenceNode(arg.type) && ts.isIdentifier(arg.type.typeName) && arg.type.typeName.text === "const")
    ) {
      arg = arg.expression;
    }

    if (ts.isArrayLiteralExpression(arg)) {
      if (arg.elements.length === 0) {
        if (!annKeyType || !annValType) {
          return fail(newExpr, "empty 'new Map([])' requires explicit key and value type arguments");
        }
        const valUndefOnly = validateKeyValTypes(annKeyType, annValType, newExpr);
        return {
          code: `([] : List (${leanTypeCode(annKeyType)} × ${leanTypeCode(annValType)}))`,
          keyType: annKeyType,
          valType: annValType,
          valUndefOnly,
        };
      }
      const parsedEntries: { k: TypedExpr; v: TypedExpr; kNode: ts.Expression; vNode: ts.Expression }[] = [];
      for (const el of arg.elements) {
        if (ts.isSpreadElement(el) || ts.isOmittedExpression(el)) {
          return fail(el, "spread or omitted elements inside 'new Map([...])' are not supported");
        }
        let pair = el;
        while (
          ts.isParenthesizedExpression(pair) ||
          ts.isSatisfiesExpression(pair) ||
          (ts.isAsExpression(pair) && ts.isTypeReferenceNode(pair.type) && ts.isIdentifier(pair.type.typeName) && pair.type.typeName.text === "const")
        ) {
          pair = pair.expression;
        }
        if (!ts.isArrayLiteralExpression(pair) || pair.elements.length !== 2) {
          return fail(el, "each entry of 'new Map([...])' must be a 2-element '[key, value]' tuple literal");
        }
        const kNode = pair.elements[0]!;
        const vNode = pair.elements[1]!;
        if (ts.isSpreadElement(kNode) || ts.isSpreadElement(vNode) || ts.isOmittedExpression(kNode) || ts.isOmittedExpression(vNode)) {
          return fail(pair, "spread or omitted tuple elements inside 'new Map([...])' are not supported");
        }
        const kT = transExpr(kNode, env, annKeyType, sctx);
        const vT = transExpr(vNode, env, annValType, sctx);
        if (isExceptType(kT.type) || isWorldValType(kT.type) || isExceptType(vT.type) || isWorldValType(vT.type)) {
          return fail(pair, "effectful or throwing expressions inside 'new Map([...])' are not supported");
        }
        parsedEntries.push({ k: kT, v: vT, kNode, vNode });
      }
      const keyType = annKeyType ?? parsedEntries[0]!.k.type;
      let valType = annValType ?? parsedEntries[0]!.v.type;
      if (!annValType) {
        for (let i = 1; i < parsedEntries.length; i++) {
          const [u0] = unifyBranches(
            { code: parsedEntries[0]!.v.code, type: valType },
            parsedEntries[i]!.v,
            parsedEntries[i]!.vNode,
            "Map entry value",
          );
          valType = u0.type;
        }
      }
      const valUndefOnly = validateKeyValTypes(keyType, valType, newExpr);
      const pairCodes: string[] = [];
      for (const ent of parsedEntries) {
        if (!sameLeanType(ent.k.type, keyType)) {
          return fail(ent.kNode, `Map key type mismatch: expected ${leanTypeCode(keyType)}, got ${leanTypeCode(ent.k.type)}`);
        }
        if (keyType === "Int" && !isStaticFiniteIntExpr(ent.kNode, currentMod)) {
          return fail(ent.kNode, "numeric Map keys must be static finite integer literals (dynamic numbers may be NaN under SameValueZero)");
        }
        const vc = coerceExpr(ent.v, valType, ent.vNode, "Map entry value");
        pairCodes.push(`(${ent.k.code}, ${vc.code})`);
      }
      return {
        code: `([${pairCodes.join(", ")}] : List (${leanTypeCode(keyType)} × ${leanTypeCode(valType)}))`,
        keyType,
        valType,
        valUndefOnly,
      };
    }

    const argT = transExpr(arg, env, annKeyType && annValType ? listType(prodType(annKeyType, annValType)) : undefined, sctx);
    if (isExceptType(argT.type) || isWorldValType(argT.type)) {
      return fail(arg, "effectful or throwing expressions inside 'new Map(...)' are not supported");
    }
    if (!isListType(argT.type) || !isProdType(argT.type.elem)) {
      return fail(arg, `new Map() argument must be an array of '[key, value]' pairs (got ${leanTypeCode(argT.type)})`);
    }
    const keyType = argT.type.elem.fst;
    const valType = argT.type.elem.snd;
    if (keyType !== "String" && keyType !== "Bool") {
      return fail(arg, `new Map(entries) with non-literal iterable requires string or boolean keys (got ${leanTypeCode(keyType)})`);
    }
    const valUndefOnly = validateKeyValTypes(keyType, valType, newExpr);
    return { code: argT.code, keyType, valType, valUndefOnly };
  };

  const resolveJsMapRecv = (objNode: ts.Expression, env: Map<string, LeanType>, sctx: StmtCtx): JsMapInfo | undefined => {
    let cur = objNode;
    while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
    if (ts.isIdentifier(cur)) {
      if (env.has(cur.text)) return undefined;
      if (!sctx.mutVars.has(cur.text) && sctx.localJsMaps?.has(cur.text)) {
        return sctx.localJsMaps.get(cur.text)!;
      }
      const res = resolveIdentInMod(currentMod, cur.text, cur);
      if (res?.kind === "global" && globalJsMaps.has(res.canon)) {
        return globalJsMaps.get(res.canon)!;
      }
      return undefined;
    }
    const nm = unwrapNewCtorExpr(cur, "Map");
    if (nm) {
      const parsed = parseNewMapExpr(nm, env, sctx);
      return {
        keyType: parsed.keyType,
        valType: parsed.valType,
        valUndefOnly: parsed.valUndefOnly,
        leanCode: parsed.code,
      };
    }
    return undefined;
  };

  const transExpr = (
    expr: ts.Expression,
    env: Map<string, LeanType>,
    expected?: LeanType,
    sctx: StmtCtx = emptyCtx,
  ): TypedExpr => {
    if (ts.isAwaitExpression(expr)) {
      return fail(expr, "inline 'await' inside subexpressions is not supported; extract to 'const x = await ...;' or 'return await ...;'");
    }
    if (expr.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(expr) && expr.text === "undefined" && !env.has("undefined"))) {
      const isNull = expr.kind === ts.SyntaxKind.NullKeyword;
      const expW = expected && isWorldValType(expected) ? expected.snd : expected;
      const expInner = expW && isExceptType(expW) ? expW.elem : expW;
      if (expInner === "TsErr") {
        return { code: isNull ? "TsErr.nullVal" : "TsErr.undef", type: "TsErr" };
      }
      if (expInner && isNullishType(expInner)) {
        return { code: isNull ? "TsNullish.nullVal" : "TsNullish.undefVal", type: expInner };
      }
      if (expInner && isOptionType(expInner)) {
        return { code: "none", type: expInner, ...(isNull ? { nullOnly: true } : { undefOnly: true }) };
      }
      if (!expInner && sctx.inferringReturn) {
        return { code: isNull ? "TsNullish.nullVal" : "TsNullish.undefVal", type: isNull ? NULL_LIT_TYPE : UNDEF_LIT_TYPE };
      }
      return fail(expr, "'null'/'undefined' requires an expected nullable type (e.g. ': number | null')");
    }
    if (ts.isRegularExpressionLiteral(expr)) {
      const info = parseRegexLiteral(expr);
      if (inConstTableInit) {
        if (info.hasGlobal || info.hasSticky) {
          return fail(
            info.node,
            `stateful RegExp flag '${info.hasSticky ? "y" : "g"}' cannot be used in a top-level const table because JS mutates lastIndex across calls`,
          );
        }
        return { code: requireRegexTestParam(info), type: "TsStatelessRegex", staticRegex: info };
      }
      return { code: requireRegexValParam(info), type: opaqueType("RegExp"), staticRegex: info };
    }
    if (ts.isBigIntLiteral(expr)) {
      const cleaned = expr.text.replace(/_/g, "").replace(/n$/, "");
      return { code: cleaned, type: "Int" };
    }
    if (ts.isNumericLiteral(expr)) {
      const value = Number(expr.text);
      if (!Number.isInteger(value)) fail(expr, `non-integer literal '${expr.text}': TS float semantics are outside the Int model (use reproof fuzz for float checks)`);
      if (!Number.isSafeInteger(value)) fail(expr, `integer literal '${expr.text}' is too large to model exactly`);
      return { code: `${value}`, type: "Int" };
    }
    if (expr.kind === ts.SyntaxKind.TrueKeyword) return { code: "true", type: "Bool" };
    if (expr.kind === ts.SyntaxKind.FalseKeyword) return { code: "false", type: "Bool" };
    if (ts.isIdentifier(expr)) {
      const t = env.get(expr.text);
      if (t) {
        const isMut = sctx.mutVars.has(expr.text);
        if (
          isTaggedUnionType(t) &&
          !isMut &&
          sctx.narrowedUnion?.has(expr.text) &&
          sctx.allowNarrowedUnionMat !== false &&
          expected !== undefined
        ) {
          const expW = isWorldValType(expected) ? expected.snd : expected;
          const expNoEx = isExceptType(expW) ? expW.elem : expW;
          const expCore = isOptionType(expNoEx) ? expNoEx.elem : expNoEx;
          if (!sameLeanType(t, expCore)) {
            const info = sctx.narrowedUnion.get(expr.text)!;
            const branch = info.unionType.branches[info.branchIdx]!;
            if (isRecordType(expCore)) {
              const mat = materializeNarrowedUnionRecord(info);
              const matchesExact = sameLeanType(mat.type, expCore);
              const matchesWidth =
                !matchesExact &&
                Boolean(sctx.allowWidthProj) &&
                !isOpenRecordType(expCore) &&
                mat.type.fields.length > expCore.fields.length &&
                expCore.fields.every((ef) =>
                  mat.type.fields.some((mf) => mf.name === ef.name && sameLeanType(mf.type, ef.type)),
                );
              if (matchesExact || matchesWidth) {
                recordPureNonPrimRead(expr, info.unionType);
                return mat;
              }
            }
            if (
              isTaggedUnionType(expCore) &&
              expCore.tagField === info.unionType.tagField &&
              expCore.tagType === info.unionType.tagType
            ) {
              const subBi = expCore.branches.findIndex(
                (b) => b.tagKey === branch.tagKey && sameLeanType(b.payload, branch.payload),
              );
              if (subBi >= 0) {
                recordPureNonPrimRead(expr, info.unionType);
                return {
                  code: taggedUnionInj(subBi, expCore.branches.length, info.payloadVar),
                  type: expCore,
                };
              }
            }
          }
        }
        return {
          code: leanIdent(expr.text),
          type: t,
          staticMap: isMut ? undefined : sctx.localStaticMaps?.get(expr.text),
          staticRecord: isMut ? undefined : sctx.localStaticRecords?.get(expr.text),
          staticRegex: isMut ? undefined : sctx.localRegexes?.get(expr.text),
          undefOnly: !isMut && Boolean(sctx.undefOnlyVars?.has(expr.text)),
          nullOnly: !isMut && Boolean(sctx.nullOnlyVars?.has(expr.text)),
          fromUncheckedCast: !isMut && Boolean(sctx.uncheckedCastVars?.has(expr.text)),
        };
      }
      if (!sctx.mutVars.has(expr.text) && sctx.localJsMaps?.has(expr.text)) {
        return fail(
          expr,
          `static Map '${expr.text}' is read-only and cannot be mutated or passed as a value (supported: .get(), .has(), .size)`,
        );
      }
      if (!sctx.mutVars.has(expr.text) && sctx.localRegexes?.has(expr.text)) {
        const info = sctx.localRegexes.get(expr.text)!;
        return { code: requireRegexValParam(info), type: opaqueType("RegExp"), staticRegex: info };
      }
      const resolved = resolveIdentInMod(currentMod, expr.text, expr);
      if (resolved?.kind === "global") {
        if (globalJsMaps.has(resolved.canon)) {
          return fail(
            expr,
            `static Map '${expr.text}' is read-only and cannot be mutated or passed as a value (supported: .get(), .has(), .size)`,
          );
        }
        const rg = regexGlobals.get(resolved.canon);
        if (rg) {
          if (inConstTableInit) {
            if (rg.hasGlobal || rg.hasSticky) {
              return fail(
                expr,
                `stateful RegExp '${expr.text}' with '${rg.hasSticky ? "y" : "g"}' flag cannot be used in a top-level const table because JS mutates lastIndex across calls`,
              );
            }
            return { code: requireRegexTestParam(rg), type: "TsStatelessRegex", staticRegex: rg };
          }
          return { code: requireRegexValParam(rg), type: opaqueType("RegExp"), staticRegex: rg };
        }
        const pf = pointFreeFns.get(resolved.canon);
        if (pf) {
          if (isCharCodePredType(expected) && isFunType(pf.type) && pf.type.dom === "Int" && pf.type.cod === "Bool") {
            const spec = specializePointFreeCharCode(resolved.canon, expr);
            return { code: spec.leanName, type: spec.type };
          }
          return { code: pf.leanName, type: pf.type };
        }
        const g = globals.get(resolved.canon);
        if (g) {
          mergeAbstracts(g.abstractParams);
          const absArgs = (g.abstractParams ?? []).map((p) => p.leanName);
          const gLean = `${prefix}${leanIdent(resolved.canon)}`;
          return {
            code: absArgs.length ? `(${gLean} ${absArgs.join(" ")})` : gLean,
            type: g.type,
            staticMap: g.staticMap,
            staticRecord: g.staticRecord,
          };
        }
      }
      if (resolved?.kind === "fn") {
        const sig = sigs.get(resolved.canon);
        if (sig && fnLikes.has(resolved.canon)) {
          if (
            isCharCodePredType(expected) &&
            isLocalPureHelper(resolved.canon, env) &&
            sig.params.length === 1 &&
            isCharCodeParamCandidate(sig, 0, charCodeType)
          ) {
            const spec = specializeCharCodeHelper(resolved.canon, [true], expr);
            return { code: spec.leanName, type: funType(charCodeType, spec.returnType) };
          }
          if (sig.usesWorldState) {
            return fail(expr, `world-threaded function '${expr.text}' cannot be used as a first-class pure function value`);
          }
          if (sig.returnType === undefined) return fail(expr, `function '${expr.text}' used as a value before it is translated`);
          mergeAbstracts(sig.abstractParams);
          const baseName = `${prefix}${leanIdent(resolved.canon)}`;
          const absArgs = (sig.abstractParams ?? []).map((p) => p.leanName);
          const fnCode = absArgs.length ? `(${baseName} ${absArgs.join(" ")})` : baseName;
          return {
            code: fnCode,
            type: funTypeOfSig(sig.params.map((p) => p.type), sig.returnType),
          };
        }
      }
      if (resolved?.kind === "skipped") {
        return fail(expr, `cannot use unsupported declaration '${expr.text}': ${resolved.reason}`);
      }
      return fail(expr, `unknown identifier '${expr.text}'`);
    }
    if (ts.isParenthesizedExpression(expr)) return transExpr(expr.expression, env, expected, sctx);
    if (ts.isSatisfiesExpression(expr)) {
      const target = annotationType(expr.type, "satisfies expression", expr);
      const effTarget = target && inConstTableInit ? mapOpaqueRegExpToStateless(target) : target;
      return transExpr(expr.expression, env, expected ?? effTarget, sctx);
    }
    if (ts.isAsExpression(expr) || ts.isTypeAssertionExpression(expr)) {
      if (ts.isTypeReferenceNode(expr.type) && ts.isIdentifier(expr.type.typeName) && expr.type.typeName.text === "const") {
        return transExpr(expr.expression, env, expected, sctx);
      }
      const rawTarget = annotationType(expr.type, "type assertion", expr);
      const target = rawTarget && inConstTableInit ? mapOpaqueRegExpToStateless(rawTarget) : rawTarget;
      if (target && isOpaqueType(target) && genericTypeParamOpaques.has(target.name)) {
        const inner = transExpr(expr.expression, env, undefined, sctx);
        return bindExcept(inner, env, (c, t) => {
          if (sameLeanType(t, target)) return { code: c, type: t };
          const castFn = requireCastParam(t, target);
          return { code: `(${castFn} ${c})`, type: target };
        });
      }
      const innerRaw = transExpr(expr.expression, env, target ?? expected, sctx);
      const innerUnwrapped = isWorldValType(innerRaw.type)
        ? innerRaw.type.snd
        : isExceptType(innerRaw.type)
        ? innerRaw.type.elem
        : innerRaw.type;
      const isUnknownish =
        (isOpaqueType(innerUnwrapped) && (innerUnwrapped.name === "unknown" || innerUnwrapped.name === "any")) ||
        (isOptionType(innerUnwrapped) && isOpaqueType(innerUnwrapped.elem) && (innerUnwrapped.elem.name === "unknown" || innerUnwrapped.elem.name === "any"));
      if (target && isUnknownish && !sameLeanType(innerUnwrapped, target)) {
        return bindExcept(innerRaw, env, (c, t) => {
          if (target === "Int") {
            // Soundness: TS `unknown as number` is erased at runtime (value may be NaN/float/non-number);
            // lower to opaque JsNumber so only abstract comparisons are allowed, never Int arithmetic.
            const pname = leanIdent(`tsCast_${typeKey(t)}_to_JsNumber`);
            currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType(t, JS_NUM_TYPE) });
            return { code: `(${pname} ${c})`, type: JS_NUM_TYPE, fromUncheckedCast: true };
          }
          return fail(expr, `unchecked cast from ${leanTypeCode(t)} to ${leanTypeCode(target)} is not supported (JS erases 'as' casts at runtime)`);
        });
      }
      return innerRaw;
    }
    if (ts.isNonNullExpression(expr)) {
      return transExpr(expr.expression, env, expected, sctx);
    }
    if (ts.isTypeOfExpression(expr)) {
      const inner = transExpr(expr.expression, env, undefined, sctx);
      return bindExcept(inner, env, (c, t) => {
        if (inner.fromUncheckedCast) {
          const pname = leanIdent(`tsTypeOf_cast_${typeKey(t)}`);
          currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType(t, "String") });
          return { code: `(${pname} ${c})`, type: "String" };
        }
        const typeOfCode = (code: string, ty: LeanType, node?: ts.Expression, undefOnly = false): string => {
          if (ty === "Int") return `"number"`;
          if (ty === "String") return `"string"`;
          if (ty === "Bool") return `"boolean"`;
          if (isRecordType(ty) || isListType(ty) || isJsSetType(ty) || isProdType(ty) || isTaggedUnionType(ty) || ty === "TsError" || ty === "TsRegExpMatch" || ty === "TsStatelessRegex") {
            return `"object"`;
          }
          if (isTypeofUnionType(ty)) {
            const len = ty.branches.length;
            const arms = ty.branches
              .map((b, i) => `| ${taggedUnionPat(i, len, "_")} => ${JSON.stringify(b.tag)}`)
              .join(" ");
            return `(match ${code} with ${arms})`;
          }
          if (isOpaqueType(ty)) {
            const fnName = requireTypeOfParam(ty.name);
            return `(${fnName} ${code})`;
          }
          if (isFunType(ty) && ty.dom === "String" && isOptionType(ty.cod)) {
            const pname = leanIdent(`tsTypeOf_map_${typeKey(ty)}`);
            currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType(ty, "String") });
            return `(${pname} ${code})`;
          }
          if (isOptionType(ty)) {
            if (!undefOnly && !isUndefOnlyExpr(node, env, sctx)) {
              return fail(expr, "'typeof' is unsound on nullable 'T | null' values because Option does not distinguish null ('object') from undefined ('undefined')");
            }
            const v = freshVar("toVal", env);
            const someCode = typeOfCode(v, ty.elem);
            return `(Option.elim ${code} "undefined" (fun (${v} : ${leanTypeCode(ty.elem)}) => ${someCode}))`;
          }
          return fail(expr, `'typeof' is not supported on type ${leanTypeCode(ty)}`);
        };
        return { code: typeOfCode(c, t, expr.expression, Boolean(inner.undefOnly)), type: "String" };
      });
    }
    if (ts.isPrefixUnaryExpression(expr)) {
      const operand = transExpr(expr.operand, env, undefined, sctx);
      return bindExcept(operand, env, (opCode, opType) => {
        switch (expr.operator) {
          case ts.SyntaxKind.MinusToken:
            if (opType !== "Int") fail(expr, "unary '-' needs an Int operand");
            return { code: `(- ${opCode})`, type: "Int" };
          case ts.SyntaxKind.PlusToken:
            if (opType === "Int") return { code: opCode, type: "Int" };
            if (opType === "String") {
              const fn = requireToJsNumParam("String", "String");
              return { code: `(${fn} ${opCode})`, type: JS_NUM_TYPE };
            }
            if (isOptionType(opType) && opType.elem === "String") {
              if (!operand.undefOnly && !isUndefOnlyExpr(expr.operand, env, sctx)) {
                return fail(expr, "unary '+' on nullable 'string | null' is not supported because JS evaluates +null to 0 and +undefined to NaN");
              }
              const fn = requireToJsNumParam(optionType("String"), "OptString");
              return { code: `(${fn} ${opCode})`, type: JS_NUM_TYPE };
            }
            return fail(expr, `unary '+' needs an Int, String, or Option String operand (got ${leanTypeCode(opType)})`);
          case ts.SyntaxKind.ExclamationToken:
            return { code: toJsBool(opCode, opType, env, expr, "'!'", true), type: "Bool" };
          case ts.SyntaxKind.TildeToken: {
            if (opType !== "Int") fail(expr, `bitwise '~' needs an Int operand (got ${leanTypeCode(opType)})`);
            if (inConstTableInit) {
              const v = evalConstIntExpr(expr, currentMod);
              if (v !== undefined) return { code: v < 0 ? `(${v})` : `${v}`, type: "Int" };
            }
            return fail(expr, "bitwise '~' is only supported on compile-time safe integer constants in const tables");
          }
          default:
            return fail(expr, `unsupported prefix operator '${ts.SyntaxKind[expr.operator]}'`);
        }
      });
    }
    if (ts.isBinaryExpression(expr)) return transBinary(expr, env, expected, sctx);
    if (ts.isConditionalExpression(expr)) {
      // Narrow discriminated union: `res.ok ? res.value : fallback`
      const tuCheck = parseTaggedUnionCheck(expr.condition, env, sctx.mutVars);
      if (tuCheck) {
        const { varName, unionType, matchIdx, negated } = tuCheck;
        const alreadyNarrowed = sctx.narrowedUnion?.get(varName);
        if (alreadyNarrowed && sameLeanType(alreadyNarrowed.unionType, unionType)) {
          const takeThen = negated ? alreadyNarrowed.branchIdx !== matchIdx : alreadyNarrowed.branchIdx === matchIdx;
          return transExpr(takeThen ? expr.whenTrue : expr.whenFalse, env, expected, sctx);
        }
        const vLean = leanIdent(varName);
        const len = unionType.branches.length;
        const armResults: { pat: string; expr: TypedExpr }[] = [];
        for (let bi = 0; bi < len; bi++) {
          const pVar = freshVar(`${varName}_p`, env);
          const nextNarrow = new Map(sctx.narrowedUnion ?? []);
          nextNarrow.set(varName, { unionType, branchIdx: bi, payloadVar: pVar });
          const brCtx: StmtCtx = { ...sctx, narrowedUnion: nextNarrow };
          const takeThen = negated ? bi !== matchIdx : bi === matchIdx;
          const armExpr = transExpr(takeThen ? expr.whenTrue : expr.whenFalse, env, expected, brCtx);
          armResults.push({ pat: taggedUnionPat(bi, len, pVar), expr: armExpr });
        }
        let unifiedType = armResults[0]!.expr.type;
        const unifiedArms = armResults.map((a) => a.expr);
        for (let i = 1; i < unifiedArms.length; i++) {
          const [u0, ui] = unifyBranches(unifiedArms[0]!, unifiedArms[i]!, expr, "ternary");
          unifiedArms[0] = u0;
          unifiedArms[i] = ui;
          unifiedType = u0.type;
        }
        for (let i = 0; i < unifiedArms.length; i++) {
          if (!sameLeanType(unifiedArms[i]!.type, unifiedType)) {
            unifiedArms[i] = coerceExpr(unifiedArms[i]!, unifiedType, expr, "ternary");
          }
        }
        const armsCode = armResults.map((a, i) => `| ${a.pat} => ${unifiedArms[i]!.code}`).join(" ");
        return { code: `(match ${vLean} with ${armsCode})`, type: unifiedType };
      }
      // Soundly lower `'prop' in obj ? obj.prop : undefined` (and negated) on optional record fields.
      const inOptTernary = parseOptionalFieldInCheck(expr.condition, env, sctx.mutVars);
      if (inOptTernary) {
        const valArm = inOptTernary.negated ? expr.whenFalse : expr.whenTrue;
        const undefArm = inOptTernary.negated ? expr.whenTrue : expr.whenFalse;
        if (
          isSimpleFieldRead(valArm, inOptTernary.varName, inOptTernary.propName) &&
          isUndefinedExpr(undefArm) &&
          !env.has("undefined")
        ) {
          return transExpr(valArm, env, expected, sctx);
        }
      }
      // Narrow `typeof x === "string" ? a : b` on typeof-discriminated union
      const tyuCheck = parseTypeofUnionCheck(expr.condition, env, sctx.mutVars, sctx.uncheckedCastVars);
      if (tyuCheck) {
        const { varName, unionType, matchIdx, negated } = tyuCheck;
        return emitTypeofUnionMatch(varName, unionType, env, expr, "ternary", (bi, armEnv) => {
          const takeThen = negated ? bi !== matchIdx : bi === matchIdx;
          return transExpr(takeThen ? expr.whenTrue : expr.whenFalse, armEnv, expected, sctx);
        });
      }
      // Narrow `mode === true || mode === false || mode === 'same-origin' ? mode : fallback` on Option
      const optEqTernary = parseStrictPrimEqOptionCheck(expr.condition, env, sctx.mutVars);
      if (optEqTernary) {
        const narrowEnv = new Map(env);
        narrowEnv.set(optEqTernary.varName, optEqTernary.innerType);
        const thenRaw = transExpr(expr.whenTrue, optEqTernary.negated ? env : narrowEnv, expected, sctx);
        const elseRaw = transExpr(expr.whenFalse, optEqTernary.negated ? narrowEnv : env, expected ?? thenRaw.type, sctx);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, expr, "ternary");
        return emitStrictPrimEqOptionBranch(
          optEqTernary,
          optEqTernary.negated ? elseT.code : thenT.code,
          optEqTernary.negated ? thenT.code : elseT.code,
          thenT.type,
          env,
        );
      }
      // Narrow `err instanceof Error ? err.message : "unknown"` (and Error subclasses)
      const iofCheck = parseInstanceOfErrorCheck(expr.condition, env, sctx.mutVars);
      if (iofCheck) {
        const { varName, negated, isBaseError, targetTag } = iofCheck;
        const vLean = leanIdent(varName);
        const cVar = freshVar(`${varName}_ctor`, env);
        const nVar = freshVar(`${varName}_name`, env);
        const mVar = freshVar(`${varName}_msg`, env);
        const errEnv = new Map(env);
        errEnv.set(varName, "TsError");
        const thenRaw = transExpr(expr.whenTrue, negated ? env : errEnv, expected, sctx);
        const elseRaw = transExpr(expr.whenFalse, negated ? errEnv : env, expected ?? thenRaw.type, sctx);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, expr, "ternary");
        const errCode = negated ? elseT.code : thenT.code;
        const otherCode = negated ? thenT.code : elseT.code;
        const errBind = `(let ${vLean} : (String × String × String) := (${cVar}, ${nVar}, ${mVar}); ${errCode})`;
        if (isBaseError) {
          return {
            code: `(match ${vLean} with | .errObj ${cVar} ${nVar} ${mVar} => ${errBind} | _ => ${otherCode})`,
            type: thenT.type,
          };
        }
        const tags = collectMatchingErrorTags(targetTag);
        const tagCond = tags.map((t) => `(decide (${cVar} = ${JSON.stringify(t)}))`).join(" || ");
        return {
          code: `(match ${vLean} with | .errObj ${cVar} ${nVar} ${mVar} => (if (${tagCond}) then ${errBind} else ${otherCode}) | _ => ${otherCode})`,
          type: thenT.type,
        };
      }
      const inferTernaryElseExpected = (thenType: LeanType, elseNode: ts.Expression): LeanType | undefined => {
        if (expected) return expected;
        const innerW = isWorldValType(thenType) ? thenType.snd : thenType;
        const inner = isExceptType(innerW) ? innerW.elem : innerW;
        if (isOptionType(inner) || isNullishType(inner) || isAsyncType(inner)) return inner;
        if (isListType(inner) && !isNullOrUndefinedExpr(elseNode)) return inner;
        return undefined;
      };
      // Narrow `isPromise(x) ? promiseBranch : syncBranch` when x : TsAsync T
      const isProm = parseIsPromiseCheck(expr.condition, env);
      if (isProm) {
        const { varName, negated, innerType } = isProm;
        const vLean = leanIdent(varName);
        const syncEnv = new Map(env);
        syncEnv.set(varName, innerType);
        const thenRaw = transExpr(expr.whenTrue, negated ? syncEnv : env, expected, sctx);
        const elseRaw = transExpr(expr.whenFalse, negated ? env : syncEnv, expected ?? thenRaw.type, sctx);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, expr, "ternary");
        const syncCode = negated ? thenT.code : elseT.code;
        const promCode = negated ? elseT.code : thenT.code;
        return {
          code: `(match ${vLean} with | .sync ${vLean} => ${syncCode} | _ => ${promCode})`,
          type: thenT.type,
        };
      }
      // Narrow `x === null ? noneBranch : someBranch` / `x !== null ? someBranch : noneBranch`
      const nullCheck = parseNullCheck(expr.condition, env);
      if (nullCheck) {
        const { varName, isNullCheck, innerType } = nullCheck;
        const vLean = leanIdent(varName);
        const narrowEnv = new Map(env);
        narrowEnv.set(varName, innerType);
        const thenRaw = transExpr(expr.whenTrue, isNullCheck ? env : narrowEnv, expected, sctx);
        const elseRaw = transExpr(
          expr.whenFalse,
          isNullCheck ? narrowEnv : env,
          inferTernaryElseExpected(thenRaw.type, expr.whenFalse),
          sctx,
        );
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, expr, "ternary");
        const noneCode = isNullCheck ? thenT.code : elseT.code;
        const someCode = isNullCheck ? elseT.code : thenT.code;
        return {
          code: `(Option.elim ${vLean} ${noneCode} (fun (${vLean} : ${leanTypeCode(innerType)}) => ${someCode}))`,
          type: thenT.type,
        };
      }
      // Narrow `(x !== null && rhs) ? thenBranch : elseBranch` (and `(hit && rhs) ? ...` for always-truthy Option)
      if (
        ts.isBinaryExpression(expr.condition) &&
        expr.condition.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken
      ) {
        const leftCheck = parseNullOrAlwaysTruthyCheck(expr.condition.left, env, sctx.mutVars);
        if (leftCheck && !leftCheck.isNullCheck) {
          const { varName, innerType } = leftCheck;
          const vLean = leanIdent(varName);
          const narrowEnv = new Map(env);
          narrowEnv.set(varName, innerType);
          const rhsCond = transExpr(expr.condition.right, narrowEnv, "Bool", sctx);
          if (rhsCond.type !== "Bool") fail(expr.condition.right, "&& right operand must be Bool");
          const thenRaw = transExpr(expr.whenTrue, narrowEnv, expected, sctx);
          const elseRaw = transExpr(
            expr.whenFalse,
            env,
            inferTernaryElseExpected(thenRaw.type, expr.whenFalse),
            sctx,
          );
          const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, expr, "ternary");
          return {
            code: `(Option.elim ${vLean} ${elseT.code} (fun (${vLean} : ${leanTypeCode(innerType)}) => (if ${rhsCond.code} then ${thenT.code} else ${elseT.code})))`,
            type: thenT.type,
          };
        }
      }
      // Sound truthy-only narrowing across `&&` / `||` chains (e.g. `Number.isSafeInteger(x) && x >= 0 ? ... : ...`)
      const chainTernary = tryEmitOptionGuardChainBranch(
        expr.condition,
        env,
        sctx,
        expr,
        "ternary condition",
        (thenEnv) => transExpr(expr.whenTrue, thenEnv, expected, sctx),
        (elseEnv, thenType) => transExpr(expr.whenFalse, elseEnv, inferTernaryElseExpected(thenType, expr.whenFalse), sctx),
      );
      if (chainTernary) return chainTernary;
      // Sound truthiness narrowing: `x ? then : else` / `!x ? then : else` for Option x
      const truthyCheck = parseTruthyOptionCheck(expr.condition, env, sctx.mutVars);
      if (truthyCheck) {
        const narrowEnv = new Map(env);
        narrowEnv.set(truthyCheck.varName, truthyCheck.innerType);
        const thenRaw = transExpr(expr.whenTrue, truthyCheck.negated ? env : narrowEnv, expected, sctx);
        const elseRaw = transExpr(
          expr.whenFalse,
          truthyCheck.negated ? narrowEnv : env,
          inferTernaryElseExpected(thenRaw.type, expr.whenFalse),
          sctx,
        );
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, expr, "ternary");
        return emitTruthyOptionBranch(
          truthyCheck,
          truthyCheck.negated ? elseT.code : thenT.code,
          truthyCheck.negated ? thenT.code : elseT.code,
          thenT.type,
          env,
          expr.condition,
          "ternary condition",
        );
      }
      // Sound optional-chain property narrowing in ternary conditions:
      // `a?.b ? ...`, `!a?.b ? ...`, `a.b?.c ? ...`, `a?.b?.trim() ? ...`, `a?.b?.length ? ...`, `cond && a?.b ? ...`
      const optPropCond = parseOptPropChainCond(expr.condition, env, sctx.mutVars);
      if (optPropCond) {
        const truthyArm = optPropCond.negated ? expr.whenFalse : expr.whenTrue;
        const falsyArm = optPropCond.negated ? expr.whenTrue : expr.whenFalse;
        let inferredTruthyType: LeanType | undefined;
        return emitOptPropChainBranch(
          optPropCond,
          env,
          sctx,
          expr.condition,
          "ternary condition",
          (narrowEnv, truthyCtx) => {
            const tr = transExpr(truthyArm, narrowEnv, expected, truthyCtx);
            inferredTruthyType = tr.type;
            return tr;
          },
          () =>
            transExpr(
              falsyArm,
              env,
              inferredTruthyType ? inferTernaryElseExpected(inferredTruthyType, falsyArm) : expected,
              sctx,
            ),
          expr,
          "ternary",
          (prefRaw, build) => bindExcept(prefRaw, env, build),
        );
      }
      // Property/tuple-index null/truthiness narrowing in ternary: `r.alt !== null ? r.alt.test(s) : false` / `rule[2] ? rule[2].test(s) : false`
      const propNullCond = parsePropNullOrTruthyCheck(expr.condition, env, sctx, true);
      if (propNullCond) {
        const bVar = freshVar("optProp", env);
        const nextNarrow = new Map(sctx.narrowedProps ?? []);
        nextNarrow.set(propNullCond.pathKey, { code: bVar, type: propNullCond.innerType });
        const narrowCtx: StmtCtx = { ...sctx, narrowedProps: nextNarrow };
        const thenRaw = transExpr(expr.whenTrue, env, expected, propNullCond.isNullCheck ? sctx : narrowCtx);
        const elseRaw = transExpr(
          expr.whenFalse,
          env,
          inferTernaryElseExpected(thenRaw.type, expr.whenFalse),
          propNullCond.isNullCheck ? narrowCtx : sctx,
        );
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, expr, "ternary");
        const noneCode = propNullCond.isNullCheck ? thenT.code : elseT.code;
        const someCode = propNullCond.isNullCheck ? elseT.code : thenT.code;
        return {
          code: `(Option.elim ${propNullCond.targetCode} ${noneCode} (fun (${bVar} : ${leanTypeCode(propNullCond.innerType)}) => ${someCode}))`,
          type: thenT.type,
        };
      }
      // TsNullish narrowing in ternary: `x === undefined ? def : x` / `opts.x === undefined ? def : opts.x`
      const nullishTernary = parseNullishUndefCheck(expr.condition, env, sctx);
      if (nullishTernary) {
        return emitNullishUndefBranch(
          nullishTernary,
          env,
          sctx,
          expr,
          "ternary",
          (armEnv, armCtx) => transExpr(expr.whenTrue, armEnv, expected, armCtx),
          (armEnv, armCtx, thenType) =>
            transExpr(expr.whenFalse, armEnv, inferTernaryElseExpected(thenType, expr.whenFalse), armCtx),
        );
      }
      const condRaw = transExpr(expr.condition, env, "Bool", sctx);
      return bindExcept(condRaw, env, (cCode, cType) => {
        const condCode = toJsBool(cCode, cType, env, expr.condition, "ternary condition", false);
        const thenRaw = transExpr(expr.whenTrue, env, expected, sctx);
        const elseRaw = transExpr(expr.whenFalse, env, inferTernaryElseExpected(thenRaw.type, expr.whenFalse), sctx);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, expr, "ternary");
        return { code: `(if ${condCode} then ${thenT.code} else ${elseT.code})`, type: thenT.type };
      });
    }
    if (ts.isCallExpression(expr)) {
      // Optional call `fn?.(args)` on Option (A -> ... -> TsWorld -> TsWorld) inside void-effect functions
      if (expr.questionDotToken) {
        const calleeT = transExpr(expr.expression, env, undefined, sctx);
        if (isOptionType(calleeT.type) && isFunType(calleeT.type.elem)) {
          const fnVar = freshVar("optFn", env);
          let curType: LeanType = calleeT.type.elem;
          const argCodes: string[] = [];
          for (const [i, a] of expr.arguments.entries()) {
            if (!isFunType(curType)) return fail(expr, `too many arguments in optional call (argument ${i + 1})`);
            const at = coerceExpr(transExpr(a, env, curType.dom, sctx), curType.dom, a, `optional call argument ${i + 1}`);
            argCodes.push(at.code);
            curType = curType.cod;
          }
          if (isWorldTransformer(curType)) {
            const callCode = argCodes.length ? `(${fnVar} ${argCodes.join(" ")})` : fnVar;
            return {
              code: `(fun (${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)}) => match ${calleeT.code} with | none => ${WORLD_VAR} | some ${fnVar} => (${callCode} ${WORLD_VAR}))`,
              type: funType(WORLD_TYPE, WORLD_TYPE),
            };
          }
          const callCode = argCodes.length ? `(${fnVar} ${argCodes.join(" ")})` : (curType === calleeT.type.elem && isFunType(curType) && curType.dom === "Unit" ? `(${fnVar} ())` : fnVar);
          const resType = curType === calleeT.type.elem && isFunType(curType) && curType.dom === "Unit" ? curType.cod : curType;
          const optRes = isOptionType(resType) ? resType : optionType(resType);
          const someCode = isOptionType(resType) ? callCode : `(some ${callCode})`;
          return {
            code: `(match ${calleeT.code} with | none => none | some ${fnVar} => ${someCode})`,
            type: optRes,
          };
        }
      }
      // Static calls: Math.min/max, Promise.resolve/reject/all
      if (ts.isPropertyAccessExpression(expr.expression)) {
        const prop = expr.expression.name.text;
        const objNode = expr.expression.expression;

        if (ts.isIdentifier(objNode) && objNode.text === "Math" && !env.has("Math")) {
          if (prop === "min" || prop === "max") {
            if (expr.arguments.length < 2) fail(expr, `Math.${prop} requires at least 2 arguments`);
            const rawArgs = expr.arguments.map((a) => transExpr(a, env, "Int", sctx));
            return bindExceptList(rawArgs, env, (codes, types) => {
              for (const t of types) if (t !== "Int") fail(expr, `Math.${prop} arguments must be Int (got ${leanTypeCode(t)})`);
              const code = codes.reduce((acc, x) => `(${prop} ${acc} ${x})`);
              return { code, type: "Int" };
            });
          }
          if (prop === "abs") {
            if (expr.arguments.length !== 1) fail(expr, "Math.abs requires exactly 1 argument");
            const arg = transExpr(expr.arguments[0]!, env, "Int", sctx);
            return bindExcept(arg, env, (c, t) => {
              if (t !== "Int") fail(expr, `Math.abs argument must be Int (got ${leanTypeCode(t)})`);
              return { code: `(Int.ofNat (Int.natAbs ${c}))`, type: "Int" };
            });
          }
          if (prop === "floor" || prop === "ceil" || prop === "trunc" || prop === "round") {
            if (expr.arguments.length !== 1) fail(expr, `Math.${prop} requires exactly 1 argument`);
            let inner = expr.arguments[0]!;
            while (ts.isParenthesizedExpression(inner)) inner = inner.expression;
            if (ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.SlashToken) {
              if (prop === "round") fail(expr, "Math.round(a / b) is not supported in the Int subset");
              const l = transExpr(inner.left, env, "Int", sctx);
              const r = transExpr(inner.right, env, "Int", sctx);
              return bindExceptList([l, r], env, ([lc, rc], [lt, rt]) => {
                if (lt !== "Int" || rt !== "Int") {
                  fail(inner, `Math.${prop}(a / b) requires Int operands (got ${leanTypeCode(lt!)}, ${leanTypeCode(rt!)})`);
                }
                const fn = prop === "floor" ? "tsFloorDiv" : prop === "ceil" ? "tsCeilDiv" : "tsDiv";
                return { code: `(${fn} ${lc} ${rc})`, type: "Int" };
              });
            }
            const arg = transExpr(inner, env, "Int", sctx);
            return bindExcept(arg, env, (c, t) => {
              if (t !== "Int") fail(expr, `Math.${prop} argument must be Int (got ${leanTypeCode(t)})`);
              return { code: c, type: "Int" };
            });
          }
          return fail(expr, `Math.${prop}() is not supported in the Int subset`);
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Number" && isUnshadowedBuiltinInMod(currentMod, "Number", env, sctx) && prop === "isNaN") {
          if (expr.arguments.length !== 1) fail(expr, "Number.isNaN requires exactly 1 argument");
          const arg = transExpr(expr.arguments[0]!, env, undefined, sctx);
          return bindExcept(arg, env, (c, t) => {
            if (isCharCodeType(t)) return { code: `(${c}.isNone)`, type: "Bool" };
            if (t === "Int") return { code: "false", type: "Bool" };
            return fail(expr.arguments[0]!, `Number.isNaN argument must be a number (got ${leanTypeCode(t)})`);
          });
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Number" && isUnshadowedBuiltinInMod(currentMod, "Number", env, sctx) && prop === "isInteger") {
          if (expr.arguments.length !== 1) fail(expr, "Number.isInteger requires exactly 1 argument");
          const arg = transExpr(expr.arguments[0]!, env, undefined, sctx);
          return bindExcept(arg, env, (c, t) => {
            if (isCharCodeType(t)) return { code: `(${c}.isSome)`, type: "Bool" };
            if (t === "Int") {
              const fn = requireNumberIsIntegerParam();
              return { code: `(${fn} ${c})`, type: "Bool" };
            }
            if (isOptionType(t) && t.elem === "Int") {
              const fn = requireNumberIsIntegerParam();
              const v = freshVar("intVal", env);
              return { code: `(match ${c} with | none => false | some ${v} => ${fn} ${v})`, type: "Bool" };
            }
            return fail(
              expr.arguments[0]!,
              `Number.isInteger argument must be a number or nullable number (got ${leanTypeCode(t)})`,
            );
          });
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Number" && isUnshadowedBuiltinInMod(currentMod, "Number", env, sctx) && prop === "isSafeInteger") {
          if (expr.arguments.length !== 1) fail(expr, "Number.isSafeInteger requires exactly 1 argument");
          const arg = transExpr(expr.arguments[0]!, env, undefined, sctx);
          return bindExcept(arg, env, (c, t) => {
            if (t === "Int") {
              return { code: `(decide (-9007199254740991 ≤ ${c} ∧ ${c} ≤ 9007199254740991))`, type: "Bool" };
            }
            if (isCharCodeType(t) || (isOptionType(t) && t.elem === "Int")) {
              const v = freshVar("siVal", env);
              return {
                code: `(match ${c} with | none => false | some ${v} => decide (-9007199254740991 ≤ ${v} ∧ ${v} ≤ 9007199254740991))`,
                type: "Bool",
              };
            }
            return fail(
              expr.arguments[0]!,
              `Number.isSafeInteger argument must be a number or nullable number (got ${leanTypeCode(t)})`,
            );
          });
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Number" && isUnshadowedBuiltinInMod(currentMod, "Number", env, sctx) && prop === "isFinite") {
          if (expr.arguments.length !== 1) fail(expr, "Number.isFinite requires exactly 1 argument");
          const arg = transExpr(expr.arguments[0]!, env, undefined, sctx);
          return bindExcept(arg, env, (c, t) => {
            if (t === "Int") {
              const fn = requireNumberIsFiniteParam();
              return { code: `(${fn} ${c})`, type: "Bool" };
            }
            if (isCharCodeType(t) || (isOptionType(t) && t.elem === "Int")) {
              const fn = requireNumberIsFiniteParam();
              const v = freshVar("finVal", env);
              return { code: `(match ${c} with | none => false | some ${v} => ${fn} ${v})`, type: "Bool" };
            }
            return fail(
              expr.arguments[0]!,
              `Number.isFinite argument must be a number or nullable number (got ${leanTypeCode(t)})`,
            );
          });
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Object" && isUnshadowedBuiltinInMod(currentMod, "Object", env, sctx) && prop === "freeze") {
          if (expr.arguments.length !== 1) fail(expr, "Object.freeze requires exactly 1 argument");
          return transExpr(expr.arguments[0]!, env, expected, sctx);
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Object" && isUnshadowedBuiltinInMod(currentMod, "Object", env, sctx) && prop === "assign") {
          const np = unwrapNullProtoLiteral(expr, currentMod, env, sctx);
          if (np && np.nullProto) {
            return transObjectLiteral(np.obj, env, expected, sctx, true);
          }
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Object" && isUnshadowedBuiltinInMod(currentMod, "Object", env, sctx) && prop === "create") {
          if (isObjectCreateNull(expr, currentMod, env, sctx) && expected && isFunType(expected) && (expected.dom === "String" || expected.dom === "Int")) {
            const dflt = isOptionType(expected.cod) ? "none" : defaultCode(expected.cod);
            if (dflt === undefined) fail(expr, `Object.create(null) map values of type ${leanTypeCode(expected.cod)} are not supported`);
            return {
              code: `(fun (_ : ${expected.dom}) => ${dflt})`,
              type: expected,
              staticMap: { keyType: expected.dom, keyCodes: [], rawKeys: new Set(), nullProto: true },
            };
          }
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Array" && !env.has("Array") && prop === "isArray") {
          if (expr.arguments.length !== 1) fail(expr, "Array.isArray() takes exactly 1 argument");
          const argRaw = transExpr(expr.arguments[0]!, env, undefined, sctx);
          return bindExcept(argRaw, env, (aCode, aType) => {
            recordPureNonPrimRead(expr, aType);
            if (argRaw.fromUncheckedCast) {
              const pname = leanIdent(`tsIsArray_cast_${typeKey(aType)}`);
              currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType(aType, "Bool") });
              return { code: `(${pname} ${aCode})`, type: "Bool" };
            }
            const emitIsArray = (code: string, ty: LeanType): string => {
              if (isListType(ty) || isProdType(ty) || ty === "TsRegExpMatch") return "true";
              if (
                ty === "String" ||
                ty === "Int" ||
                ty === "Bool" ||
                ty === "Unit" ||
                ty === "TsError" ||
                ty === "TsStatelessRegex" ||
                isJsSetType(ty) ||
                isRecordType(ty) ||
                isTaggedUnionType(ty)
              ) {
                return "false";
              }
              if (isOptionType(ty)) {
                const v = freshVar("arrVal", env);
                const inner = emitIsArray(v, ty.elem);
                if (inner === "false") return "false";
                if (inner === "true") return `(${code}.isSome)`;
                return `(Option.elim ${code} false (fun (${v} : ${leanTypeCode(ty.elem)}) => ${inner}))`;
              }
              if (isTypeofUnionType(ty)) {
                const len = ty.branches.length;
                const arms = ty.branches
                  .map((b, i) => {
                    const bv = freshVar("arrBr", env);
                    return `| ${taggedUnionPat(i, len, bv)} => ${emitIsArray(bv, b.type)}`;
                  })
                  .join(" ");
                return `(match ${code} with ${arms})`;
              }
              if (isOpaqueType(ty)) {
                const pname = leanIdent(`tsIsArray_${ty.name}`);
                currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType(ty, "Bool") });
                return `(${pname} ${code})`;
              }
              if (ty === "TsErr") {
                const pname = leanIdent("tsIsArray_TsErr");
                currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType("TsErr", "Bool") });
                return `(${pname} ${code})`;
              }
              return fail(expr, `Array.isArray() is not supported on type ${leanTypeCode(ty)}`);
            };
            return { code: emitIsArray(aCode, aType), type: "Bool" };
          });
        }

        // Object.hasOwn(obj, key) / Object.prototype.hasOwnProperty.call(obj, key) / {}.hasOwnProperty.call(obj, key)
        const isObjectHasOwnCall =
          (ts.isIdentifier(objNode) && objNode.text === "Object" && !env.has("Object") && prop === "hasOwn") ||
          (prop === "call" &&
            ts.isPropertyAccessExpression(objNode) &&
            objNode.name.text === "hasOwnProperty" &&
            ((ts.isPropertyAccessExpression(objNode.expression) &&
              objNode.expression.name.text === "prototype" &&
              ts.isIdentifier(objNode.expression.expression) &&
              objNode.expression.expression.text === "Object" &&
              !env.has("Object")) ||
              (ts.isObjectLiteralExpression(objNode.expression) && objNode.expression.properties.length === 0)));
        if (isObjectHasOwnCall) {
          if (expr.arguments.length !== 2) fail(expr, "Object.hasOwn / hasOwnProperty.call takes exactly 2 arguments (obj, key)");
          const targetRaw = transExpr(expr.arguments[0]!, env, undefined, sctx);
          const keyRaw = transExpr(expr.arguments[1]!, env, undefined, sctx);
          return bindExceptList([targetRaw, keyRaw], env, ([tCode, kCode], [tType, kType]) => {
            let keyStrCode: string;
            if (kType === "String") {
              keyStrCode = kCode!;
            } else if (kType === "Int") {
              keyStrCode = `(toString ${kCode!})`;
            } else if (isOptionType(kType!) && kType.elem === "String") {
              if (!keyRaw.undefOnly && !isUndefOnlyExpr(expr.arguments[1]!, env, sctx)) {
                return fail(expr.arguments[1]!, "hasOwn key of type 'string | null' is not supported (JS ToPropertyKey maps null to \"null\" and undefined to \"undefined\")");
              }
              keyStrCode = `(Option.getD ${kCode!} "undefined")`;
            } else {
              return fail(expr.arguments[1]!, `Object.hasOwn key must be string, number, or string | undefined (got ${leanTypeCode(kType!)})`);
            }
            recordPureNonPrimRead(expr, tType!);
            if (targetRaw.staticRecord) {
              const ownKeys = [...targetRaw.staticRecord.ownKeys].sort();
              if (ownKeys.length === 0) return { code: "false", type: "Bool" };
              const kv = freshVar("ownKey", env);
              const checks = ownKeys.map((k) => `(decide (${kv} = ${JSON.stringify(k)}))`).join(" || ");
              return { code: `(let ${kv} : String := ${keyStrCode}; (${checks}))`, type: "Bool" };
            }
            if (targetRaw.staticMap?.entries) {
              const entries = targetRaw.staticMap.entries;
              if (entries.length === 0) return { code: "false", type: "Bool" };
              const kv = freshVar("ownKey", env);
              const checks = entries.map((e) => `(decide (${kv} = ${e.keyCode}))`).join(" || ");
              return { code: `(let ${kv} : String := ${keyStrCode}; (${checks}))`, type: "Bool" };
            }
            // Soundness: on non-static non-nullish containers (`Record<string, V>`, closed records, lists),
            // do NOT equate `Object.hasOwn(obj, k)` with `(obj k).isSome` (an own property may hold `undefined`).
            // Model via a universally-quantified abstract predicate `tsHasOwn_<T> : T -> String -> Bool`
            // (still rejects nullish/unknown receivers because `Object.hasOwn(null, k)` throws TypeError).
            if (
              isRecordType(tType!) ||
              isListType(tType!) ||
              (isFunType(tType!) && (tType.dom === "String" || tType.dom === "Int"))
            ) {
              const pname = leanIdent(`tsHasOwn_${typeKey(tType!)}`);
              currentAbstracts?.set(pname, {
                tsName: pname,
                leanName: pname,
                type: funType(tType!, funType("String", "Bool")),
              });
              return { code: `(${pname} ${tCode!} ${keyStrCode})`, type: "Bool" };
            }
            return fail(expr, `Object.hasOwn / hasOwnProperty.call is not supported on receiver type ${leanTypeCode(tType!)}`);
          });
        }

        // Namespace import member call: `import * as ns from "pkg"; ns.fn(...)`
        if (ts.isIdentifier(objNode) && !env.has(objNode.text) && currentMod.namespaceImports.has(objNode.text)) {
          const nsSpec = currentMod.namespaceImports.get(objNode.text)!;
          const dtsRes =
            tryTransDtsWorldCall(prop, nsSpec, expr, env, sctx) ??
            tryTransDtsWorldCall("default", nsSpec, expr, env, sctx, prop);
          if (dtsRes) return dtsRes;
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Object" && isUnshadowedBuiltinInMod(currentMod, "Object", env) && prop === "keys") {
          if (expr.arguments.length !== 1) fail(expr, "Object.keys() takes exactly 1 argument");
          const argRaw = transExpr(expr.arguments[0]!, env, undefined, sctx);
          return bindExcept(argRaw, env, (_aCode, aType) => {
            if (!argRaw.staticMap) {
              return fail(
                expr,
                `Object.keys() is only supported on static finite-map object literals (got ${leanTypeCode(aType)})`,
              );
            }
            recordPureNonPrimRead(expr, aType);
            const sm = argRaw.staticMap;
            const rawKeysList = sm.keyCodes.map((kc) =>
              sm.keyType === "String" ? (JSON.parse(kc) as string) : kc.replace(/^\(|\)$/g, ""),
            );
            const arrayIdxKeys: string[] = [];
            const otherKeys: string[] = [];
            for (const k of rawKeysList) {
              if (/^(?:0|[1-9]\d*)$/.test(k) && Number(k) <= 0xfffffffe) arrayIdxKeys.push(k);
              else otherKeys.push(k);
            }
            arrayIdxKeys.sort((a, b) => Number(a) - Number(b));
            const ordered = [...arrayIdxKeys, ...otherKeys];
            return {
              code: `[${ordered.map((k) => JSON.stringify(k)).join(", ")}]`,
              type: listType("String"),
            };
          });
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Object" && !env.has("Object") && prop === "entries") {
          if (expr.arguments.length !== 1) fail(expr, "Object.entries() takes exactly 1 argument");
          const argRaw = transExpr(expr.arguments[0]!, env, undefined, sctx);
          return bindExcept(argRaw, env, (aCode, aType) => {
            if (!isRecordType(aType) || isOpenRecordType(aType)) {
              return fail(
                expr,
                `Object.entries() is only supported on closed concrete record types (got ${leanTypeCode(aType)})`,
              );
            }
            recordPureNonPrimRead(expr, aType);
            const { fnName, entryValType } = requireObjectEntriesParam(aType);
            return {
              code: `(${fnName} ${aCode})`,
              type: listType(prodType("String", entryValType)),
            };
          });
        }

        if (ts.isIdentifier(objNode) && objNode.text === "Promise" && !env.has("Promise")) {
          if (prop === "resolve") {
            if (expr.arguments.length !== 1) fail(expr, "Promise.resolve takes exactly 1 argument");
            const innerExp = expected && isAsyncType(expected) ? expected.elem : undefined;
            const arg = transExpr(expr.arguments[0]!, env, innerExp, sctx);
            if (isAsyncType(arg.type)) return { code: `(tsWrapPromise ${arg.code})`, type: arg.type };
            return { code: `(TsAsync.ok ${arg.code})`, type: asyncType(arg.type) };
          }
          if (prop === "reject") {
            if (expr.arguments.length !== 1) fail(expr, "Promise.reject takes exactly 1 argument (error code: number)");
            const arg = transExpr(expr.arguments[0]!, env, "Int", sctx);
            if (arg.type !== "Int") fail(expr.arguments[0]!, `Promise.reject error code must be number in the TsAsync model (got ${leanTypeCode(arg.type)})`);
            if (!expected || !isAsyncType(expected)) return fail(expr, "Promise.reject requires an expected Promise<T> type");
            return { code: `(TsAsync.err ${arg.code})`, type: expected };
          }
          if (prop === "all") {
            if (expr.arguments.length !== 1) fail(expr, "Promise.all takes exactly 1 argument");
            const argNode = expr.arguments[0]!;
            // 2-tuple Promise.all([a, b])
            if (ts.isArrayLiteralExpression(argNode) && argNode.elements.length === 2) {
              const pairExp =
                expected && isAsyncType(expected) && isProdType(expected.elem) && (expected.elem.arity ?? 2) === 2
                  ? expected.elem
                  : undefined;
              const e0Exp = pairExp ? asyncType(pairExp.fst) : undefined;
              const e1Exp = pairExp ? asyncType(pairExp.snd) : undefined;
              const a0 = transExpr(argNode.elements[0]!, env, e0Exp, sctx);
              const a1 = transExpr(argNode.elements[1]!, env, e1Exp, sctx);
              if (!(expected && isAsyncType(expected) && isListType(expected.elem))) {
                const p0 = isAsyncType(a0.type) ? a0 : { code: `(TsAsync.sync ${a0.code})`, type: asyncType(a0.type) };
                const p1 = isAsyncType(a1.type) ? a1 : { code: `(TsAsync.sync ${a1.code})`, type: asyncType(a1.type) };
                const t0 = (p0.type as { kind: "async"; elem: LeanType }).elem;
                const t1 = (p1.type as { kind: "async"; elem: LeanType }).elem;
                return { code: `(tsPromiseAll2 ${p0.code} ${p1.code})`, type: asyncType(prodType(t0, t1)) };
              }
            }
            const listExp = expected && isAsyncType(expected) && isListType(expected.elem)
              ? listType(asyncType(expected.elem.elem))
              : undefined;
            const listArg = transExpr(argNode, env, listExp, sctx);
            if (!isListType(listArg.type)) return fail(argNode, `Promise.all expects a list of promises (got ${leanTypeCode(listArg.type)})`);
            if (isAsyncType(listArg.type.elem)) {
              return { code: `(tsPromiseAll ${listArg.code})`, type: asyncType(listType(listArg.type.elem.elem)) };
            }
            // Promise.all on a plain sync list resolves to TsAsync.ok list
            return { code: `(TsAsync.ok ${listArg.code})`, type: asyncType(listArg.type) };
          }
          return fail(expr, `Promise.${prop}() is not supported (supported: resolve, reject, all)`);
        }

        // Method calls on values
        const transMethodRecv = (exp?: LeanType): TypedExpr => {
          const r = transExpr(objNode, env, exp, sctx);
          const innerT = isWorldExceptType(r.type)
            ? (r.type.snd as ExceptLeanType).elem
            : isWorldValType(r.type)
            ? r.type.snd
            : isExceptType(r.type)
            ? r.type.elem
            : r.type;
          recordPureNonPrimRead(expr, innerT);
          return r;
        };
        if (prop === "toString") {
          if (expr.arguments.length !== 0) fail(expr, "toString() takes no arguments");
          const obj = transExpr(objNode, env, undefined, sctx);
          return bindExcept(obj, env, (c, t) => {
            if (t === "String") return { code: c, type: "String" };
            if (t === "Int" || t === "Bool") return { code: `(toString ${c})`, type: "String" };
            return fail(expr, `toString() is supported on number/boolean/string, got ${leanTypeCode(t)}`);
          });
        }
        if (prop === "padStart") {
          if (expr.arguments.length < 1 || expr.arguments.length > 2) fail(expr, `padStart takes 1 or 2 arguments (targetLength[, padString]), got ${expr.arguments.length}`);
          const obj = transExpr(objNode, env, undefined, sctx);
          if (obj.type !== "String") fail(objNode, `padStart needs a string receiver (got ${leanTypeCode(obj.type)})`);
          const len = transExpr(expr.arguments[0]!, env, "Int", sctx);
          if (len.type !== "Int") fail(expr.arguments[0]!, `padStart targetLength must be a number (got ${leanTypeCode(len.type)})`);
          let fillCode = `" "`;
          if (expr.arguments.length === 2) {
            const fill = transExpr(expr.arguments[1]!, env, "String", sctx);
            if (fill.type !== "String") fail(expr.arguments[1]!, `padStart padString must be a string (got ${leanTypeCode(fill.type)})`);
            fillCode = fill.code;
          }
          return { code: `(tsPadStart ${obj.code} ${len.code} ${fillCode})`, type: "String" };
        }
        if (prop === "then") {
          if (expr.arguments.length !== 1) fail(expr, `.then() takes 1 argument (onFulfilled) in the TsAsync model`);
          const recv = transExpr(objNode, env, undefined, sctx);
          if (!isAsyncType(recv.type)) return fail(objNode, `.then() requires a Promise/TsAsync receiver (got ${leanTypeCode(recv.type)})`);
          const cb = transUnaryCb(expr.arguments[0]!, recv.type.elem, env, sctx, "then", expected);
          if (isAsyncType(cb.cod)) return { code: `(tsThen ${recv.code} ${cb.code})`, type: cb.cod };
          return { code: `(tsThenPure ${recv.code} ${cb.code})`, type: asyncType(cb.cod) };
        }
        if (prop === "catch") {
          if (expr.arguments.length !== 1) fail(expr, `.catch() takes 1 argument`);
          const recv = transExpr(objNode, env, undefined, sctx);
          if (!isAsyncType(recv.type)) return fail(objNode, `.catch() requires a Promise/TsAsync receiver (got ${leanTypeCode(recv.type)})`);
          const cb = transUnaryCb(expr.arguments[0]!, "Int", env, sctx, "catch", recv.type);
          if (sameLeanType(cb.cod, recv.type)) return { code: `(tsCatch ${recv.code} ${cb.code})`, type: recv.type };
          if (sameLeanType(cb.cod, recv.type.elem)) {
            const ev = freshVar("errCode", env);
            return { code: `(tsCatch ${recv.code} (fun (${ev} : Int) => TsAsync.ok (${cb.code} ${ev})))`, type: recv.type };
          }
          return fail(expr.arguments[0]!, `.catch() handler must return ${leanTypeCode(recv.type.elem)} or ${leanTypeCode(recv.type)}`);
        }
        const isOptionalShortCircuitChain = (pa: ts.PropertyAccessExpression): boolean => {
          if (pa.questionDotToken !== undefined) return true;
          // In JS, `a?.b.method()` short-circuits the whole chain when `a` is nullish,
          // provided `b` itself is a non-optional field on `a`'s record type (so `none`
          // can ONLY come from `a` being nullish, never from `a.b` being nullish).
          const inner = pa.expression;
          if (ts.isPropertyAccessExpression(inner) && inner.questionDotToken !== undefined) {
            try {
              const baseT = transExpr(inner.expression, env, undefined, sctx).type;
              const recT = isOptionType(baseT) ? baseT.elem : baseT;
              if (isRecordType(recT)) {
                const fld = recT.fields.find((f) => f.name === inner.name.text);
                if (fld && !isOptionType(fld.type)) return true;
              }
            } catch {
              return false;
            }
          }
          return false;
        };
        const buildZipIdxCallback = (
          cbNode: ts.ArrowFunction | ts.FunctionExpression,
          elemType: LeanType,
          cbExp: LeanType | undefined,
          methodName: string,
          allowWorld = false,
        ): { fnCode: string; pairType: LeanType; cod: LeanType; usesWorld: boolean } => {
          if (cbNode.parameters.length > 2) {
            return fail(cbNode, `.${methodName}() callbacks with more than 2 parameters (e.g. (el, i, arr)) are not supported`);
          }
          const p0 = cbNode.parameters[0]!;
          const p1 = cbNode.parameters[1]!;
          if (p0.dotDotDotToken || p1.dotDotDotToken || p0.initializer || p1.initializer || p0.questionToken || p1.questionToken) {
            return fail(cbNode, `.${methodName}() 2-arg callback rest/default/optional parameters are not supported`);
          }
          if (!ts.isIdentifier(p1.name)) {
            return fail(p1, `.${methodName}() index parameter must be a plain identifier`);
          }
          if (p0.type) {
            const elAnn = annotationType(p0.type, `element parameter of .${methodName}()`, p0);
            if (elAnn && !sameLeanType(elAnn, elemType) && !sameLeanType(mapOpaqueRegExpToStateless(elAnn), elemType)) {
              return fail(p0, `.${methodName}() element parameter is annotated ${leanTypeCode(elAnn)} but the array has elements of type ${leanTypeCode(elemType)}`);
            }
          }
          if (p1.type) {
            const idxAnn = annotationType(p1.type, `index parameter '${p1.name.text}'`, p1);
            if (idxAnn && idxAnn !== "Int") {
              return fail(p1, `.${methodName}() index parameter must have type number (got ${leanTypeCode(idxAnn)})`);
            }
          }
          const boundNames = new Set<string>();
          collectBindingNames(p0.name, boundNames);
          boundNames.add(p1.name.text);
          const plainCbParams = new Set<string>([p1.name.text]);
          if (ts.isIdentifier(p0.name)) plainCbParams.add(p0.name.text);
          const stripped = stripShadowedFromCtx(sctx, boundNames);
          const cbCanWorld = allowWorld && !hasAsyncModifier(cbNode);
          const cbSctx: StmtCtx = {
            ...stripped,
            mutVars: collectReassignedParams(cbNode.body, plainCbParams),
            mutArrays: new Set(),
            unaliasedArrays: new Set(),
            mutMaps: undefined,
            inAsync: hasAsyncModifier(cbNode),
            inExcept: false,
            expectedReturn: cbExp,
            canUseWorldState: cbCanWorld,
            loopBreak: undefined,
            loopContinueStep: undefined,
            earlyReturn: undefined,
            switchBreakRest: undefined,
            tryTarget: undefined,
          };
          const pairVar = freshVar("zipPair", env);
          const cbEnv = new Map(env);
          if (cbCanWorld && !cbEnv.has(WORLD_VAR)) cbEnv.set(WORLD_VAR, WORLD_TYPE);
          const wrappers: ((inner: string) => string)[] = [];
          if (ts.isIdentifier(p0.name)) {
            const p0Name = p0.name.text;
            cbEnv.set(p0Name, elemType);
            wrappers.push((inner) => `(let ${leanIdent(p0Name)} : ${leanTypeCode(elemType)} := ${pairVar}.1; ${inner})`);
          } else {
            const elVar = freshVar("cbEl", env);
            wrappers.push((inner) => `(let ${elVar} : ${leanTypeCode(elemType)} := ${pairVar}.1; ${inner})`);
            wrappers.push(preparePattern(p0.name, elVar, elemType, cbEnv, p0, cbSctx));
          }
          const p1Name = p1.name.text;
          cbEnv.set(p1Name, "Int");
          wrappers.push((inner) => `(let ${leanIdent(p1Name)} : Int := (${pairVar}.2 : Int); ${inner})`);
          const body = ts.isBlock(cbNode.body)
            ? transStmts(cbNode.body.statements, cbEnv, cbSctx)
            : transExpr(cbNode.body, cbEnv, cbExp, cbSctx);
          if (isExceptType(body.type)) {
            return fail(cbNode, `throwing callbacks inside .${methodName}() are not yet modelled in the Lean subset`);
          }
          let bodyCode = body.code;
          for (let wi = wrappers.length - 1; wi >= 0; wi--) bodyCode = wrappers[wi]!(bodyCode);
          if (isWorldValType(body.type)) {
            if (!cbCanWorld) {
              return fail(cbNode, `world-effecting callbacks inside .${methodName}() are not supported in the Lean subset`);
            }
            return {
              fnCode: `(fun (${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)}) (${pairVar} : (${leanTypeCode(elemType)} × Nat)) => ${bodyCode})`,
              pairType: prodType(elemType, "Int"),
              cod: body.type.snd,
              usesWorld: true,
            };
          }
          return {
            fnCode: `(fun (${pairVar} : (${leanTypeCode(elemType)} × Nat)) => ${bodyCode})`,
            pairType: prodType(elemType, "Int"),
            cod: body.type,
            usesWorld: false,
          };
        };
        if (prop === "map") {
          if (expr.arguments.length !== 1) fail(expr, `map takes exactly 1 argument (the callback), got ${expr.arguments.length}`);
          const recvRaw = transMethodRecv(undefined);
          const optChain = isOptionalShortCircuitChain(expr.expression);
          return bindExcept(recvRaw, env, (recvCode, recvType) => {
            const buildMapCall = (listCode: string, elemType: LeanType, cbExp: LeanType | undefined): TypedExpr => {
              const cbNode = expr.arguments[0]!;
              const cbCanWorld = Boolean(sctx.canUseWorldState);
              if (
                (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) &&
                cbNode.parameters.length >= 2
              ) {
                const { fnCode, cod, usesWorld } = buildZipIdxCallback(cbNode, elemType, cbExp, "map", cbCanWorld);
                if (usesWorld) {
                  markWorldUsed();
                  const resListT = listType(cod);
                  const accV = freshVar("mapAcc", env);
                  const pairV = freshVar("zipPair", env);
                  const stepV = freshVar("mapStep", env);
                  return {
                    code: `(List.foldl (fun (${accV} : ${leanTypeCode(worldValType(resListT))}) (${pairV} : (${leanTypeCode(elemType)} × Nat)) => let ${stepV} : ${leanTypeCode(worldValType(cod))} := (${fnCode} ${accV}.1 ${pairV}); (${stepV}.1, ${accV}.2 ++ [${stepV}.2])) (${WORLD_VAR}, ([] : ${leanTypeCode(resListT)})) (List.zipIdx ${listCode}))`,
                    type: worldValType(resListT),
                  };
                }
                return {
                  code: `(List.map ${fnCode} (List.zipIdx ${listCode}))`,
                  type: listType(cod),
                };
              }
              const cb = transUnaryCb(cbNode, elemType, env, sctx, "map", cbExp, cbCanWorld);
              if (cb.usesWorld) {
                markWorldUsed();
                const resListT = listType(cb.cod);
                const accV = freshVar("mapAcc", env);
                const elV = freshVar("mapEl", env);
                const stepV = freshVar("mapStep", env);
                return {
                  code: `(List.foldl (fun (${accV} : ${leanTypeCode(worldValType(resListT))}) (${elV} : ${leanTypeCode(elemType)}) => let ${stepV} : ${leanTypeCode(worldValType(cb.cod))} := (${cb.code} ${accV}.1 ${elV}); (${stepV}.1, ${accV}.2 ++ [${stepV}.2])) (${WORLD_VAR}, ([] : ${leanTypeCode(resListT)})) ${listCode})`,
                  type: worldValType(resListT),
                };
              }
              return { code: `(List.map ${cb.code} ${listCode})`, type: listType(cb.cod) };
            };
            if (optChain && isOptionType(recvType) && isListType(recvType.elem)) {
              const innerListType = recvType.elem;
              const v = freshVar("optList", env);
              const expUnwrapped = expected && isOptionType(expected) ? expected.elem : expected;
              const cbExp = expUnwrapped && isListType(expUnwrapped) ? expUnwrapped.elem : undefined;
              const mapped = buildMapCall(v, innerListType.elem, cbExp);
              if (isWorldValType(mapped.type)) {
                const p = freshVar("optMapW", env);
                return {
                  code: `(Option.elim ${recvCode} (${WORLD_VAR}, (none : ${leanTypeCode(optionType(mapped.type.snd))})) (fun (${v} : ${leanTypeCode(innerListType)}) => let ${p} : ${leanTypeCode(mapped.type)} := ${mapped.code}; (${p}.1, some ${p}.2)))`,
                  type: worldValType(optionType(mapped.type.snd)),
                };
              }
              return {
                code: `(Option.map (fun (${v} : ${leanTypeCode(innerListType)}) => ${mapped.code}) ${recvCode})`,
                type: optionType(mapped.type),
              };
            }
            if (!isListType(recvType)) return fail(objNode, `.map needs a list receiver (got ${leanTypeCode(recvType)})`);
            const cbExp = expected && isListType(expected) ? expected.elem : undefined;
            return buildMapCall(recvCode, recvType.elem, cbExp);
          });
        }
        if (prop === "flatMap") {
          if (expr.arguments.length !== 1) fail(expr, `flatMap takes exactly 1 argument`);
          const recvRaw = transMethodRecv(undefined);
          return bindExcept(recvRaw, env, (recvCode, recvType) => {
            if (!isListType(recvType)) return fail(objNode, `.flatMap needs a list receiver (got ${leanTypeCode(recvType)})`);
            const cbNode = expr.arguments[0]!;
            if ((ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) && cbNode.parameters.length >= 2) {
              const { fnCode, cod } = buildZipIdxCallback(cbNode, recvType.elem, expected, "flatMap", false);
              if (!isListType(cod)) return fail(cbNode, `.flatMap callback must return a list (got ${leanTypeCode(cod)})`);
              return { code: `(List.flatMap ${fnCode} (List.zipIdx ${recvCode}))`, type: cod };
            }
            const cb = transUnaryCb(cbNode, recvType.elem, env, sctx, "flatMap", expected);
            if (!isListType(cb.cod)) return fail(cbNode, `.flatMap callback must return a list (got ${leanTypeCode(cb.cod)})`);
            return { code: `(List.flatMap ${cb.code} ${recvCode})`, type: cb.cod };
          });
        }
        if (prop === "filter" || prop === "find" || prop === "some" || prop === "every") {
          if (expr.arguments.length !== 1) fail(expr, `${prop}() takes exactly 1 argument (the predicate)`);
          const recvRaw = transMethodRecv(undefined);
          return bindExcept(recvRaw, env, (recvCode, recvType) => {
            if (!isListType(recvType)) return fail(objNode, `.${prop} needs a list receiver (got ${leanTypeCode(recvType)})`);
            const elem = recvType.elem;
            if (prop === "filter" && ts.isIdentifier(expr.arguments[0]!) && expr.arguments[0]!.text === "Boolean" && !env.has("Boolean")) {
              const ev = freshVar("boolEl", env);
              const evEnv = new Map(env);
              evEnv.set(ev, elem);
              const pred = toJsBool(ev, elem, evEnv, expr, ".filter(Boolean)", false);
              return { code: `(List.filter (fun (${ev} : ${leanTypeCode(elem)}) => ${pred}) ${recvCode})`, type: recvType };
            }
            const cbNode = expr.arguments[0]!;
            const isTwoArgCb =
              (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) &&
              cbNode.parameters.length >= 2;
            const cb = isTwoArgCb
              ? (() => {
                  const z = buildZipIdxCallback(cbNode, elem, "Bool", prop, Boolean(sctx.canUseWorldState));
                  return { code: z.fnCode, cod: z.cod, usesWorld: z.usesWorld };
                })()
              : transUnaryCb(cbNode, elem, env, sctx, prop, "Bool", Boolean(sctx.canUseWorldState));
            if (cb.cod !== "Bool") return fail(cbNode, `.${prop}() predicate must return boolean (got ${leanTypeCode(cb.cod)}); JS truthiness is not modelled`);
            // Sound nominal opaque-to-opaque narrowing on `.filter((s): s is OpaqueSub => ...)`
            // via uninterpreted `tsCast` (NEVER for Option, primitives, any, or unknown).
            let opaqueNarrowTarget: OpaqueLeanType | undefined;
            if (
              prop === "filter" &&
              !isTwoArgCb &&
              isOpaqueType(elem) &&
              elem.name !== "any" &&
              elem.name !== "unknown" &&
              (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) &&
              cbNode.parameters.length === 1 &&
              ts.isIdentifier(cbNode.parameters[0]!.name) &&
              cbNode.type &&
              ts.isTypePredicateNode(cbNode.type) &&
              !cbNode.type.assertsModifier &&
              cbNode.type.type &&
              ts.isIdentifier(cbNode.type.parameterName) &&
              cbNode.type.parameterName.text === cbNode.parameters[0]!.name.text
            ) {
              const predT = annotationType(cbNode.type.type, "filter type predicate target", cbNode.type);
              if (
                predT &&
                isOpaqueType(predT) &&
                predT.name !== "any" &&
                predT.name !== "unknown" &&
                !sameLeanType(elem, predT)
              ) {
                opaqueNarrowTarget = predT;
              }
            }
            const iterListCode = isTwoArgCb ? `(List.zipIdx ${recvCode})` : recvCode;
            const iterElemTypeCode = isTwoArgCb ? `(${leanTypeCode(elem)} × Nat)` : leanTypeCode(elem);
            if (prop === "filter") {
              if (cb.usesWorld) {
                markWorldUsed();
                const outElem = opaqueNarrowTarget ?? elem;
                const outListT = listType(outElem);
                const accV = freshVar("fltAcc", env);
                const elV = freshVar("fltEl", env);
                const stepV = freshVar("fltStep", env);
                const rawEl = isTwoArgCb ? `${elV}.1` : elV;
                const keptEl = opaqueNarrowTarget ? `(${requireCastParam(elem, opaqueNarrowTarget)} ${rawEl})` : rawEl;
                return {
                  code: `(List.foldl (fun (${accV} : ${leanTypeCode(worldValType(outListT))}) (${elV} : ${iterElemTypeCode}) => let ${stepV} : ${leanTypeCode(worldValType("Bool"))} := (${cb.code} ${accV}.1 ${elV}); (${stepV}.1, if ${stepV}.2 then ${accV}.2 ++ [${keptEl}] else ${accV}.2)) (${WORLD_VAR}, ([] : ${leanTypeCode(outListT)})) ${iterListCode})`,
                  type: worldValType(outListT),
                };
              }
              if (isTwoArgCb) {
                return { code: `(List.map Prod.fst (List.filter ${cb.code} ${iterListCode}))`, type: recvType };
              }
              if (opaqueNarrowTarget) {
                const castFn = requireCastParam(elem, opaqueNarrowTarget);
                return { code: `(List.map ${castFn} (List.filter ${cb.code} ${recvCode}))`, type: listType(opaqueNarrowTarget) };
              }
              return { code: `(List.filter ${cb.code} ${recvCode})`, type: recvType };
            }
            if (prop === "some") {
              if (cb.usesWorld) {
                markWorldUsed();
                const accV = freshVar("someAcc", env);
                const elV = freshVar("someEl", env);
                return {
                  code: `(List.foldl (fun (${accV} : ${leanTypeCode(worldValType("Bool"))}) (${elV} : ${iterElemTypeCode}) => if ${accV}.2 then ${accV} else (${cb.code} ${accV}.1 ${elV})) (${WORLD_VAR}, false) ${iterListCode})`,
                  type: worldValType("Bool"),
                };
              }
              return { code: `(List.any ${iterListCode} ${cb.code})`, type: "Bool" };
            }
            if (prop === "every") {
              if (cb.usesWorld) {
                markWorldUsed();
                const accV = freshVar("allAcc", env);
                const elV = freshVar("allEl", env);
                return {
                  code: `(List.foldl (fun (${accV} : ${leanTypeCode(worldValType("Bool"))}) (${elV} : ${iterElemTypeCode}) => if ${accV}.2 then (${cb.code} ${accV}.1 ${elV}) else ${accV}) (${WORLD_VAR}, true) ${iterListCode})`,
                  type: worldValType("Bool"),
                };
              }
              return { code: `(List.all ${iterListCode} ${cb.code})`, type: "Bool" };
            }
            const dflt = defaultCode(elem);
            const isNodeOptionConsumer = (p: ts.Node | undefined, child: ts.Node): boolean => {
              if (!p) return false;
              if (ts.isParenthesizedExpression(p)) return isNodeOptionConsumer(p.parent, p);
              if ((ts.isPropertyAccessExpression(p) || ts.isElementAccessExpression(p) || ts.isCallExpression(p)) && p.expression === child && p.questionDotToken !== undefined) {
                return true;
              }
              if (ts.isBinaryExpression(p)) {
                const k = p.operatorToken.kind;
                if (k === ts.SyntaxKind.QuestionQuestionToken || k === ts.SyntaxKind.BarBarToken) return p.left === child;
                if (
                  k === ts.SyntaxKind.EqualsEqualsToken ||
                  k === ts.SyntaxKind.EqualsEqualsEqualsToken ||
                  k === ts.SyntaxKind.ExclamationEqualsToken ||
                  k === ts.SyntaxKind.ExclamationEqualsEqualsToken
                ) {
                  return (p.left === child && isNullOrUndefinedExpr(p.right)) || (p.right === child && isNullOrUndefinedExpr(p.left));
                }
                if (k === ts.SyntaxKind.AmpersandAmpersandToken && p.left === child) return true;
              }
              if (ts.isPrefixUnaryExpression(p) && p.operator === ts.SyntaxKind.ExclamationToken) return true;
              if (ts.isConditionalExpression(p) && p.condition === child) return true;
              if (ts.isIfStatement(p) && p.expression === child) return true;
              if (ts.isReturnStatement(p) && sctx.expectedReturn !== undefined && isOptionType(sctx.expectedReturn)) return true;
              return false;
            };
            const varUsedAsOption = (decl: ts.VariableDeclaration): boolean => {
              if (!ts.isIdentifier(decl.name)) return false;
              const vName = decl.name.text;
              const varStmt = decl.parent?.parent;
              const container = varStmt?.parent;
              if (!varStmt || !container || !("statements" in container)) return false;
              const stmts = (container as ts.Block | ts.CaseClause | ts.DefaultClause | ts.SourceFile).statements;
              const idx = stmts.indexOf(varStmt as ts.Statement);
              if (idx < 0) return false;
              let usedAsOption = false;
              const visit = (n: ts.Node): void => {
                if (usedAsOption) return;
                if (ts.isIdentifier(n) && n.text === vName) {
                  if (isNodeOptionConsumer(n.parent, n)) {
                    usedAsOption = true;
                    return;
                  }
                }
                ts.forEachChild(n, visit);
              };
              for (let i = idx + 1; i < stmts.length; i++) visit(stmts[i]!);
              return usedAsOption;
            };
            const parentWantsOption =
              (expected !== undefined && isOptionType(expected)) ||
              isNodeOptionConsumer(expr.parent, expr) ||
              (expr.parent !== undefined && ts.isVariableDeclaration(expr.parent) && varUsedAsOption(expr.parent));
            if (cb.usesWorld) {
              markWorldUsed();
              const optElem = optionType(elem);
              const accV = freshVar("findAcc", env);
              const elV = freshVar("findEl", env);
              const stepV = freshVar("findStep", env);
              const rawEl = isTwoArgCb ? `${elV}.1` : elV;
              const foldCode = `(List.foldl (fun (${accV} : ${leanTypeCode(worldValType(optElem))}) (${elV} : ${iterElemTypeCode}) => match ${accV}.2 with | some _ => ${accV} | none => let ${stepV} : ${leanTypeCode(worldValType("Bool"))} := (${cb.code} ${accV}.1 ${elV}); if ${stepV}.2 then (${stepV}.1, some ${rawEl}) else (${stepV}.1, none)) (${WORLD_VAR}, (none : ${leanTypeCode(optElem)})) ${iterListCode})`;
              if (parentWantsOption || dflt === undefined) {
                return { code: foldCode, type: worldValType(optElem) };
              }
              const resV = freshVar("findW", env);
              return {
                code: `(let ${resV} : ${leanTypeCode(worldValType(optElem))} := ${foldCode}; (${resV}.1, Option.getD ${resV}.2 ${dflt}))`,
                type: worldValType(elem),
              };
            }
            if (isTwoArgCb) {
              const optFound = `(Option.map Prod.fst (List.find? ${cb.code} ${iterListCode}))`;
              if (parentWantsOption || dflt === undefined) {
                return { code: optFound, type: optionType(elem), undefOnly: !isOptionType(elem) };
              }
              return { code: `(Option.getD ${optFound} ${dflt})`, type: elem };
            }
            if (parentWantsOption || dflt === undefined) {
              return { code: `(List.find? ${cb.code} ${recvCode})`, type: optionType(elem), undefOnly: !isOptionType(elem) };
            }
            return { code: `(tsListFindD ${cb.code} ${recvCode} ${dflt})`, type: elem };
          });
        }
        if (prop === "findIndex") {
          if (expr.arguments.length !== 1) fail(expr, `.findIndex() takes exactly 1 argument (the predicate)`);
          const recv = transMethodRecv(undefined);
          return bindExcept(recv, env, (recvCode, recvType) => {
            if (!isListType(recvType)) return fail(objNode, `.findIndex needs a list receiver (got ${leanTypeCode(recvType)})`);
            const cbNode = expr.arguments[0]!;
            if ((ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) && cbNode.parameters.length >= 2) {
              const { fnCode, cod } = buildZipIdxCallback(cbNode, recvType.elem, "Bool", "findIndex");
              if (cod !== "Bool") return fail(cbNode, `.findIndex() predicate must return boolean (got ${leanTypeCode(cod)})`);
              return { code: `(tsListFindIndex ${fnCode} (List.zipIdx ${recvCode}))`, type: "Int" };
            }
            const cb = transUnaryCb(cbNode, recvType.elem, env, sctx, "findIndex", "Bool");
            if (cb.cod !== "Bool") return fail(cbNode, `.findIndex() predicate must return boolean (got ${leanTypeCode(cb.cod)})`);
            return { code: `(tsListFindIndex ${cb.code} ${recvCode})`, type: "Int" };
          });
        }
        if (prop === "indexOf") {
          if (expr.arguments.length < 1 || expr.arguments.length > 2) fail(expr, `.indexOf() takes 1 or 2 arguments`);
          const recv = transMethodRecv(undefined);
          if (recv.type === "String") {
            const needle = transExpr(expr.arguments[0]!, env, "String", sctx);
            if (needle.type !== "String") return fail(expr.arguments[0]!, `.indexOf() argument must be String (got ${leanTypeCode(needle.type)})`);
            let fromCode = "0";
            if (expr.arguments.length === 2) {
              const fromArg = transExpr(expr.arguments[1]!, env, "Int", sctx);
              if (fromArg.type !== "Int") return fail(expr.arguments[1]!, `.indexOf() start index must be Int (got ${leanTypeCode(fromArg.type)})`);
              fromCode = fromArg.code;
            }
            return { code: `(tsStringIndexOf ${recv.code} ${needle.code} ${fromCode})`, type: "Int" };
          }
          if (expr.arguments.length !== 1) fail(expr, `array .indexOf() takes exactly 1 argument`);
          if (!isListType(recv.type)) return fail(objNode, `.indexOf needs a list or string receiver (got ${leanTypeCode(recv.type)})`);
          const needle = transExpr(expr.arguments[0]!, env, recv.type.elem, sctx);
          if (!sameLeanType(needle.type, recv.type.elem)) return fail(expr.arguments[0]!, `.indexOf() argument must be ${leanTypeCode(recv.type.elem)}`);
          if (isFunType(recv.type.elem)) return fail(expr, `.indexOf() on function lists is not supported`);
          const ev = freshVar("idxEl", env);
          return { code: `(tsListFindIndex (fun (${ev} : ${leanTypeCode(recv.type.elem)}) => decide (${ev} = ${needle.code})) ${recv.code})`, type: "Int" };
        }
        if (prop === "reduce") {
          if (expr.arguments.length !== 2) fail(expr, `.reduce() requires 2 arguments (reducer, initialValue)`);
          const recvRaw = transMethodRecv(undefined);
          const cbNode = expr.arguments[0]!;
          let initExpected = expected;
          if (!initExpected && (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) && cbNode.parameters.length >= 1 && cbNode.parameters[0]!.type) {
            try {
              initExpected = annotationType(cbNode.parameters[0]!.type, "reduce accumulator type", cbNode.parameters[0]!);
            } catch {
              initExpected = undefined;
            }
          }
          const initRaw = transExpr(expr.arguments[1]!, env, initExpected, sctx);
          if (isWorldValType(recvRaw.type) || isWorldValType(initRaw.type)) {
            return fail(expr, "effectful receiver or initial value inside .reduce() is not supported in the Lean subset");
          }
          return bindExcept(recvRaw, env, (recvCode, recvType) =>
            bindExcept(initRaw, env, (initCode, accType) => {
              if (!isListType(recvType)) return fail(objNode, `.reduce() needs a list receiver (got ${leanTypeCode(recvType)})`);
              const elemType = recvType.elem;
              if (ts.isArrowFunction(cbNode) || ts.isFunctionExpression(cbNode)) {
                if (hasAsyncModifier(cbNode)) {
                  return fail(cbNode, "async callbacks inside .reduce() are not supported");
                }
                if (cbNode.parameters.length < 1 || cbNode.parameters.length > 3) {
                  fail(cbNode, `.reduce() callback must take 1 to 3 parameters (acc[, elem[, idx]])`);
                }
                if (cbNode.parameters.length === 3) {
                  const p0 = cbNode.parameters[0]!;
                  const p1 = cbNode.parameters[1]!;
                  const p2 = cbNode.parameters[2]!;
                  if (p0.dotDotDotToken || p1.dotDotDotToken || p2.dotDotDotToken || p0.initializer || p1.initializer || p2.initializer || p0.questionToken || p1.questionToken || p2.questionToken) {
                    return fail(cbNode, ".reduce() 3-arg callback rest/default/optional parameters are not supported");
                  }
                  if (!ts.isIdentifier(p2.name)) return fail(p2, ".reduce() index parameter must be a plain identifier");
                  const p2NameText = p2.name.text;
                  if (p0.type) {
                    const accAnn = annotationType(p0.type, "accumulator parameter of .reduce()", p0);
                    if (accAnn && !sameLeanType(accAnn, accType)) {
                      return fail(p0, `.reduce() accumulator parameter is annotated ${leanTypeCode(accAnn)} but initial value has type ${leanTypeCode(accType)}`);
                    }
                  }
                  if (p1.type) {
                    const elAnn = annotationType(p1.type, "element parameter of .reduce()", p1);
                    if (elAnn && !sameLeanType(elAnn, elemType)) {
                      return fail(p1, `.reduce() element parameter is annotated ${leanTypeCode(elAnn)} but the array has elements of type ${leanTypeCode(elemType)}`);
                    }
                  }
                  if (p2.type) {
                    const idxAnn = annotationType(p2.type, `index parameter '${p2.name.text}'`, p2);
                    if (idxAnn && idxAnn !== "Int") {
                      return fail(p2, `.reduce() index parameter must have type number (got ${leanTypeCode(idxAnn)})`);
                    }
                  }
                  const boundNames = new Set<string>();
                  collectBindingNames(p0.name, boundNames);
                  collectBindingNames(p1.name, boundNames);
                  boundNames.add(p2.name.text);
                  const plainCbParams = new Set<string>([p2.name.text]);
                  if (ts.isIdentifier(p0.name)) plainCbParams.add(p0.name.text);
                  if (ts.isIdentifier(p1.name)) plainCbParams.add(p1.name.text);
                  const stripped = stripShadowedFromCtx(sctx, boundNames);
                  const cbSctx: StmtCtx = {
                    ...stripped,
                    mutVars: collectReassignedParams(cbNode.body, plainCbParams),
                    mutArrays: new Set(),
                    unaliasedArrays: new Set(),
                    mutMaps: undefined,
                    inAsync: hasAsyncModifier(cbNode),
                    inExcept: false,
                    expectedReturn: accType,
                    canUseWorldState: false,
                    loopBreak: undefined,
                    loopContinueStep: undefined,
                    earlyReturn: undefined,
                    switchBreakRest: undefined,
                    tryTarget: undefined,
                  };
                  const accVar = ts.isIdentifier(p0.name) ? leanIdent(p0.name.text) : freshVar("redAcc", env);
                  const pairVar = freshVar("zipPair", env);
                  const cbEnv = new Map(env);
                  const wrappers: ((inner: string) => string)[] = [];
                  if (ts.isIdentifier(p0.name)) {
                    cbEnv.set(p0.name.text, accType);
                  } else {
                    wrappers.push(preparePattern(p0.name, accVar, accType, cbEnv, p0, cbSctx));
                  }
                  if (ts.isIdentifier(p1.name)) {
                    const p1NameText = p1.name.text;
                    cbEnv.set(p1NameText, elemType);
                    wrappers.push((inner) => `(let ${leanIdent(p1NameText)} : ${leanTypeCode(elemType)} := ${pairVar}.1; ${inner})`);
                  } else {
                    const elVar = freshVar("redEl", env);
                    wrappers.push((inner) => `(let ${elVar} : ${leanTypeCode(elemType)} := ${pairVar}.1; ${inner})`);
                    wrappers.push(preparePattern(p1.name, elVar, elemType, cbEnv, p1, cbSctx));
                  }
                  cbEnv.set(p2NameText, "Int");
                  wrappers.push((inner) => `(let ${leanIdent(p2NameText)} : Int := (${pairVar}.2 : Int); ${inner})`);
                  const body = ts.isBlock(cbNode.body)
                    ? transStmts(cbNode.body.statements, cbEnv, cbSctx)
                    : transExpr(cbNode.body, cbEnv, accType, cbSctx);
                  if (isExceptType(body.type) || isWorldValType(body.type)) {
                    return fail(cbNode, "throwing or effectful callbacks inside .reduce() are not yet modelled in the Lean subset");
                  }
                  const coerced = coerceExpr(body, accType, cbNode, ".reduce() callback return");
                  let bodyCode = coerced.code;
                  for (let wi = wrappers.length - 1; wi >= 0; wi--) bodyCode = wrappers[wi]!(bodyCode);
                  return {
                    code: `(List.foldl (fun (${accVar} : ${leanTypeCode(accType)}) (${pairVar} : (${leanTypeCode(elemType)} × Nat)) => ${bodyCode}) ${initCode} (List.zipIdx ${recvCode}))`,
                    type: accType,
                  };
                }
                const overrides = new Map<string, LeanType>();
                const p0 = cbNode.parameters[0]!;
                if (ts.isIdentifier(p0.name)) overrides.set(p0.name.text, accType);
                else overrides.set("__param0__", accType);
                if (cbNode.parameters.length === 2) {
                  const p1 = cbNode.parameters[1]!;
                  if (ts.isIdentifier(p1.name)) overrides.set(p1.name.text, elemType);
                  else overrides.set("__param1__", elemType);
                }
                const cb = transLambda(cbNode, env, overrides, accType, { ...sctx, canUseWorldState: false });
                if (cbNode.parameters.length === 1) {
                  const t1 = cb.type as FunLeanType;
                  if (isExceptType(t1.cod) || isWorldValType(t1.cod)) {
                    return fail(cbNode, "throwing or effectful callbacks inside .reduce() are not yet modelled in the Lean subset");
                  }
                  if (!sameLeanType(t1.cod, accType)) {
                    fail(cbNode, `.reduce() callback must return accumulator type ${leanTypeCode(accType)} (got ${leanTypeCode(t1.cod)})`);
                  }
                  const accV = freshVar("redAcc", env);
                  const elV = freshVar("redEl", env);
                  return {
                    code: `(List.foldl (fun (${accV} : ${leanTypeCode(accType)}) (${elV} : ${leanTypeCode(elemType)}) => (${cb.code} ${accV})) ${initCode} ${recvCode})`,
                    type: accType,
                  };
                }
                const t1 = cb.type as FunLeanType;
                const t2 = t1.cod as FunLeanType;
                if (isExceptType(t2.cod) || isWorldValType(t2.cod)) {
                  return fail(cbNode, "throwing or effectful callbacks inside .reduce() are not yet modelled in the Lean subset");
                }
                if (!sameLeanType(t2.cod, accType)) {
                  fail(cbNode, `.reduce() callback must return accumulator type ${leanTypeCode(accType)} (got ${leanTypeCode(t2.cod)})`);
                }
                return { code: `(List.foldl ${cb.code} ${initCode} ${recvCode})`, type: accType };
              }
              const cb = transExpr(cbNode, env, undefined, sctx);
              if (!isFunType(cb.type) || !isFunType(cb.type.cod)) return fail(cbNode, `.reduce() callback must be a 2-argument function`);
              if (!sameLeanType(cb.type.dom, accType) || !sameLeanType(cb.type.cod.dom, elemType) || !sameLeanType(cb.type.cod.cod, accType)) {
                return fail(cbNode, `.reduce() callback type mismatch`);
              }
              return { code: `(List.foldl ${cb.code} ${initCode} ${recvCode})`, type: accType };
            }),
          );
        }
        if (prop === "concat") {
          if (expr.arguments.length !== 1) fail(expr, `.concat() takes exactly 1 argument`);
          const recv = transMethodRecv(expected);
          if (!isListType(recv.type)) return fail(objNode, `.concat() needs a list receiver (got ${leanTypeCode(recv.type)})`);
          const rhs = transExpr(expr.arguments[0]!, env, recv.type, sctx);
          recordPureNonPrimRead(expr, rhs.type);
          if (sameLeanType(rhs.type, recv.type)) return { code: `(${recv.code} ++ ${rhs.code})`, type: recv.type };
          if (sameLeanType(rhs.type, recv.type.elem)) return { code: `(${recv.code} ++ [${rhs.code}])`, type: recv.type };
          return fail(expr.arguments[0]!, `.concat() argument must be ${leanTypeCode(recv.type)} or ${leanTypeCode(recv.type.elem)} (got ${leanTypeCode(rhs.type)})`);
        }
        if (prop === "get" && !expr.expression.questionDotToken) {
          const mapRecv = resolveJsMapRecv(objNode, env, sctx);
          if (mapRecv) {
            if (expr.arguments.length !== 1) return fail(expr, `.get() takes exactly 1 argument`);
            if (!mapRecv.valUndefOnly) {
              return fail(expr, `Map.get() with nullable/ambiguous value type ${leanTypeCode(mapRecv.valType)} is not supported (null vs undefined cannot collapse)`);
            }
            const keyRaw = transExpr(expr.arguments[0]!, env, mapRecv.keyType, sctx);
            return bindExcept(keyRaw, env, (kCode, kType) => {
              if (!sameLeanType(kType, mapRecv.keyType) || keyRaw.fromUncheckedCast) {
                return fail(expr.arguments[0]!, `Map.get() key must be ${leanTypeCode(mapRecv.keyType)} (got ${leanTypeCode(kType)})`);
              }
              if (isOptionType(mapRecv.valType)) {
                const mv = freshVar("mapVal", env);
                return {
                  code: `(Option.bind (tsMapGet ${mapRecv.leanCode} ${kCode}) (fun (${mv} : ${leanTypeCode(mapRecv.valType)}) => ${mv}))`,
                  type: mapRecv.valType,
                  undefOnly: true,
                };
              }
              return {
                code: `(tsMapGet ${mapRecv.leanCode} ${kCode})`,
                type: optionType(mapRecv.valType),
                undefOnly: true,
              };
            });
          }
        }
        if (prop === "includes" || prop === "has") {
          if (expr.arguments.length !== 1) fail(expr, `.${prop}() takes exactly 1 argument`);
          if (prop === "has" && !expr.expression.questionDotToken) {
            const mapRecv = resolveJsMapRecv(objNode, env, sctx);
            if (mapRecv) {
              const keyRaw = transExpr(expr.arguments[0]!, env, mapRecv.keyType, sctx);
              return bindExcept(keyRaw, env, (kCode, kType) => {
                if (!sameLeanType(kType, mapRecv.keyType) || keyRaw.fromUncheckedCast) {
                  return fail(expr.arguments[0]!, `Map.has() key must be ${leanTypeCode(mapRecv.keyType)} (got ${leanTypeCode(kType)})`);
                }
                return { code: `(tsMapHas ${mapRecv.leanCode} ${kCode})`, type: "Bool" };
              });
            }
          }
          const recv = transMethodRecv(undefined);
          if (prop === "includes" && recv.type === "String") {
            const needle = transExpr(expr.arguments[0]!, env, "String", sctx);
            if (needle.type !== "String") return fail(expr.arguments[0]!, `.includes() argument must be String (got ${leanTypeCode(needle.type)})`);
            return { code: `(tsStringIncludes ${recv.code} ${needle.code})`, type: "Bool" };
          }
          if (prop === "has") {
            if (!isJsSetType(recv.type)) {
              return fail(objNode, `.has() requires a Set or static Map receiver (got ${leanTypeCode(recv.type)})`);
            }
            const elem = recv.type.elem;
            const needle = transExpr(expr.arguments[0]!, env, elem, sctx);
            if (!sameLeanType(needle.type, elem)) return fail(expr.arguments[0]!, `.has() argument must be ${leanTypeCode(elem)}`);
            const ev = freshVar("incEl", env);
            return { code: `(List.any ${recv.code} (fun (${ev} : ${leanTypeCode(elem)}) => decide (${ev} = ${needle.code})))`, type: "Bool" };
          }
          if (isJsSetType(recv.type)) {
            return fail(objNode, `Set does not have an '.includes()' method (use '.has()')`);
          }
          if (!isListType(recv.type)) return fail(objNode, `.includes needs a list or string receiver (got ${leanTypeCode(recv.type)})`);
          const needle = transExpr(expr.arguments[0]!, env, recv.type.elem, sctx);
          if (!sameLeanType(needle.type, recv.type.elem)) return fail(expr.arguments[0]!, `.includes() argument must be ${leanTypeCode(recv.type.elem)}`);
          if (isFunType(recv.type.elem)) return fail(expr, `.includes() on function lists is not supported`);
          const ev = freshVar("incEl", env);
          return { code: `(List.any ${recv.code} (fun (${ev} : ${leanTypeCode(recv.type.elem)}) => decide (${ev} = ${needle.code})))`, type: "Bool" };
        }
        if (prop === "charCodeAt") {
          if (expr.arguments.length !== 1) fail(expr, `.charCodeAt() takes exactly 1 argument`);
          const recv = transExpr(objNode, env, "String", sctx);
          if (recv.type !== "String") return fail(objNode, `.charCodeAt() needs a string receiver (got ${leanTypeCode(recv.type)})`);
          const idx = transExpr(expr.arguments[0]!, env, "Int", sctx);
          if (idx.type !== "Int") return fail(expr.arguments[0]!, `.charCodeAt() index must be Int (got ${leanTypeCode(idx.type)})`);
          return { code: `(tsStringCharCodeAt ${recv.code} ${idx.code})`, type: charCodeType };
        }
        if (prop === "sort" || prop === "toSorted") {
          if (expr.expression.questionDotToken) {
            return fail(expr, `optional chaining '?.${prop}()' is not supported`);
          }
          const recvRaw = transMethodRecv(undefined);
          if (isWorldValType(recvRaw.type)) {
            return fail(expr, `effectful receiver inside .${prop}() is not supported in the Lean subset`);
          }
          return bindExcept(recvRaw, env, (recvCode, recvType) => {
            if (!isListType(recvType)) return fail(objNode, `.${prop}() needs a list receiver (got ${leanTypeCode(recvType)})`);
            if (prop === "sort" && !isFreshArrayExpr(objNode, recvType, env)) {
              return fail(
                expr,
                "cannot call '.sort()' on a non-fresh array expression in value position (in-place mutation may alias); sort a fresh copy like '[...arr].sort(...)' / 'arr.slice().sort(...)' or call 'arr.sort(...)' as a statement on an unaliased local array",
              );
            }
            return transSortCall(expr, recvCode, recvType, env, sctx);
          });
        }
        if (prop === "slice") {
          if (expr.arguments.length > 2) fail(expr, `slice takes 0, 1, or 2 arguments ([start[, stop]]), got ${expr.arguments.length}`);
          const recv = transMethodRecv(undefined);
          if (expr.arguments.length === 0) {
            if (recv.type === "String" || isListType(recv.type)) return recv;
            return fail(objNode, `slice needs a string or list receiver (got ${leanTypeCode(recv.type)})`);
          }
          const start = transExpr(expr.arguments[0]!, env, "Int", sctx);
          if (start.type !== "Int") fail(expr.arguments[0]!, `slice start must be a number (got ${leanTypeCode(start.type)})`);
          let endCode: string;
          if (expr.arguments.length === 2) {
            const stop = transExpr(expr.arguments[1]!, env, "Int", sctx);
            if (stop.type !== "Int") fail(expr.arguments[1]!, `slice stop must be a number (got ${leanTypeCode(stop.type)})`);
            endCode = stop.code;
          } else {
            endCode = `(${recv.code}.length : Int)`;
          }
          if (recv.type === "String") return { code: `(tsSlice ${recv.code} ${start.code} ${endCode})`, type: "String" };
          if (isListType(recv.type)) return { code: `(tsListSlice ${recv.code} ${start.code} ${endCode})`, type: recv.type };
          return fail(objNode, `slice needs a string or list receiver (got ${leanTypeCode(recv.type)})`);
        }
        if (prop === "join") {
          if (expr.arguments.length > 1) fail(expr, `.join() takes 0 or 1 argument (separator)`);
          const recvRaw = transMethodRecv(undefined);
          return bindExcept(recvRaw, env, (recvCode, recvType) => {
            if (!isListType(recvType) || recvType.elem !== "String") {
              return fail(objNode, `.join() needs a string[] receiver (got ${leanTypeCode(recvType)})`);
            }
            if (expr.arguments.length === 1) {
              const sepRaw = transExpr(expr.arguments[0]!, env, "String", sctx);
              return bindExcept(sepRaw, env, (sepCode, sepType) => {
                if (sepType !== "String") fail(expr.arguments[0]!, `.join() separator must be String (got ${leanTypeCode(sepType)})`);
                return { code: `(tsIntercalate ${sepCode} ${recvCode})`, type: "String" };
              });
            }
            return { code: `(tsIntercalate "," ${recvCode})`, type: "String" };
          });
        }
        if (prop === "trim" || prop === "trimStart" || prop === "trimEnd" || prop === "toLowerCase" || prop === "toUpperCase") {
          if (expr.arguments.length !== 0) fail(expr, `.${prop}() takes 0 arguments`);
          const optChain = isOptionalShortCircuitChain(expr.expression);
          const recv = transExpr(objNode, env, optChain ? undefined : "String", sctx);
          return bindExcept(recv, env, (c, t) => {
            const applyOp = (sCode: string): string =>
              prop === "trim"
                ? `((String.trimAscii ${sCode}).toString)`
                : prop === "trimStart"
                  ? `((String.trimAsciiStart ${sCode}).toString)`
                  : prop === "trimEnd"
                    ? `((String.trimAsciiEnd ${sCode}).toString)`
                    : prop === "toLowerCase"
                      ? `(String.toLower ${sCode})`
                      : `(String.toUpper ${sCode})`;
            if (optChain && isOptionType(t) && t.elem === "String") {
              const sv = freshVar("optStr", env);
              return { code: `(Option.map (fun (${sv} : String) => ${applyOp(sv)}) ${c})`, type: optionType("String") };
            }
            if (t !== "String") return fail(objNode, `.${prop}() needs a string receiver (got ${leanTypeCode(t)})`);
            return { code: applyOp(c), type: "String" };
          });
        }
        if (prop === "forEach" && sctx?.inVoidEffect) {
          if (expr.arguments.length !== 1) fail(expr, `.forEach() takes 1 argument`);
          const recv = transMethodRecv(undefined);
          if (!isListType(recv.type)) return fail(objNode, `.forEach() needs a list receiver (got ${leanTypeCode(recv.type)})`);
          const cb = transUnaryCb(expr.arguments[0]!, recv.type.elem, env, sctx, "forEach", funType(WORLD_TYPE, WORLD_TYPE));
          if (isWorldTransformer(cb.cod)) {
            const ev = freshVar("feEl", env);
            return {
              code: `(fun (${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)}) => List.foldl (fun (${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)}) (${ev} : ${leanTypeCode(recv.type.elem)}) => ((${cb.code} ${ev}) ${WORLD_VAR})) ${WORLD_VAR} ${recv.code})`,
              type: funType(WORLD_TYPE, WORLD_TYPE),
            };
          }
        }
        if (prop === "startsWith" || prop === "endsWith") {
          if (expr.arguments.length !== 1) fail(expr, `.${prop}() takes exactly 1 argument`);
          const recv = transExpr(objNode, env, "String", sctx);
          if (recv.type !== "String") return fail(objNode, `.${prop}() needs a string receiver (got ${leanTypeCode(recv.type)})`);
          const arg = transExpr(expr.arguments[0]!, env, "String", sctx);
          if (arg.type !== "String") return fail(expr.arguments[0]!, `.${prop}() argument must be a string (got ${leanTypeCode(arg.type)})`);
          return { code: `(String.${prop} ${recv.code} ${arg.code})`, type: "Bool" };
        }
        if (prop === "split") {
          if (expr.arguments.length !== 1) {
            fail(expr, `.split() takes exactly 1 string separator argument (0-arg and 2-arg limit forms are not supported)`);
          }
          const arg0 = expr.arguments[0]!;
          let regexLitSep: string | undefined;
          if (ts.isRegularExpressionLiteral(arg0)) {
            regexLitSep = parseLiteralSplitRegex(arg0);
            if (regexLitSep === undefined) {
              fail(arg0, `.split() RegExp separator '${arg0.text}' is not a flagless, metacharacter-free, capture-free literal RegExp`);
            }
          }
          const recvRaw = transExpr(objNode, env, "String", sctx);
          return bindExcept(recvRaw, env, (recvCode, recvType) => {
            if (recvType !== "String") return fail(objNode, `.split() needs a string receiver (got ${leanTypeCode(recvType)})`);
            if (regexLitSep !== undefined) {
              return { code: `(tsStringSplit ${recvCode} ${JSON.stringify(regexLitSep)})`, type: listType("String") };
            }
            const sepRaw = transExpr(arg0, env, "String", sctx);
            return bindExcept(sepRaw, env, (sepCode, sepType) => {
              if (sepType !== "String") return fail(arg0, `.split() separator must be a string (got ${leanTypeCode(sepType)})`);
              return { code: `(tsStringSplit ${recvCode} ${sepCode})`, type: listType("String") };
            });
          });
        }
        if (prop === "at") {
          if (expr.arguments.length !== 1) fail(expr, `.at() takes exactly 1 argument`);
          const recv = transMethodRecv(undefined);
          if (!isListType(recv.type)) return fail(objNode, `.at() needs a list receiver (got ${leanTypeCode(recv.type)})`);
          const idx = transExpr(expr.arguments[0]!, env, "Int", sctx);
          if (idx.type !== "Int") return fail(expr.arguments[0]!, `.at() index must be Int (got ${leanTypeCode(idx.type)})`);
          return { code: `(tsListAt ${recv.code} ${idx.code})`, type: optionType(recv.type.elem), undefOnly: !isOptionType(recv.type.elem) };
        }
        if (prop === "test") {
          const reInfo = resolveStaticRegex(objNode, env, sctx);
          if (reInfo) {
            if (expr.arguments.length !== 1) fail(expr, `RegExp .test() takes exactly 1 argument`);
            if (reInfo.hasGlobal || reInfo.hasSticky) {
              return fail(expr, `RegExp .test() on '${reInfo.node.text}' with 'g' or 'y' flag mutates lastIndex and is stateful (not supported in the pure Lean subset)`);
            }
            const arg = transExpr(expr.arguments[0]!, env, "String", sctx);
            return bindExcept(arg, env, (aCode, aType) => {
              if (aType !== "String") return fail(expr.arguments[0]!, `RegExp .test() argument must be a string (got ${leanTypeCode(aType)})`);
              const fn = requireRegexTestParam(reInfo);
              return { code: `(${fn} ${aCode})`, type: "Bool" };
            });
          }
          // Table-bound stateless RegExp `.test(str)` and optional-chained `optRe?.test(str)`.
          // Caller-supplied `RegExp` parameters (`TsOpaque_RegExp`) remain rejected for soundness
          // because callers may pass stateful `/g` or `/y` RegExps whose `lastIndex` mutates.
          const recv = transExpr(objNode, env, undefined, sctx);
          const isOptCall = isOptionalShortCircuitChain(expr.expression);
          const recvInner = isExceptType(recv.type) ? recv.type.elem : recv.type;
          if (
            recvInner === "TsStatelessRegex" ||
            (isOptCall && isOptionType(recvInner) && recvInner.elem === "TsStatelessRegex")
          ) {
            if (expr.arguments.length !== 1) fail(expr, `RegExp .test() takes exactly 1 argument`);
            return bindExcept(recv, env, (rCode, rType) => {
              const arg = transExpr(expr.arguments[0]!, env, "String", sctx);
              if (rType === "TsStatelessRegex") {
                return bindExcept(arg, env, (aCode, aType) => {
                  if (aType !== "String") return fail(expr.arguments[0]!, `RegExp .test() argument must be a string (got ${leanTypeCode(aType)})`);
                  return { code: `(${rCode} ${aCode})`, type: "Bool" };
                });
              }
              const rv = freshVar("reVal", env);
              if (isExceptType(arg.type)) {
                if (arg.type.elem !== "String") return fail(expr.arguments[0]!, `RegExp .test() argument must be a string (got ${leanTypeCode(arg.type.elem)})`);
                const av = freshVar("reArg", env);
                return {
                  code: `(Option.elim ${rCode} (Except.ok none) (fun (${rv} : (String → Bool)) => (Except.bind ${arg.code} (fun (${av} : String) => (Except.ok (some (${rv} ${av})))))))`,
                  type: exceptType(optionType("Bool")),
                  undefOnly: true,
                };
              }
              if (arg.type !== "String") return fail(expr.arguments[0]!, `RegExp .test() argument must be a string (got ${leanTypeCode(arg.type)})`);
              return {
                code: `(Option.elim ${rCode} none (fun (${rv} : (String → Bool)) => (some (${rv} ${arg.code}))))`,
                type: optionType("Bool"),
                undefOnly: true,
              };
            });
          }
          if (
            (isOpaqueType(recvInner) && recvInner.name === "RegExp") ||
            (isOptionType(recvInner) && isOpaqueType(recvInner.elem) && recvInner.elem.name === "RegExp")
          ) {
            return fail(
              expr,
              `RegExp .test() on non-literal RegExp value is not supported because runtime RegExp values may carry stateful 'g'/'y' flags`,
            );
          }
        }
        if (prop === "match" && expr.arguments.length === 1) {
          const reInfo = resolveStaticRegex(expr.arguments[0]!, env, sctx);
          if (reInfo) {
            if (reInfo.hasSticky) {
              return fail(expr, `.match() on sticky ('y') RegExp '${reInfo.node.text}' reads/mutates lastIndex and is not supported`);
            }
            const recv = transExpr(objNode, env, "String", sctx);
            return bindExcept(recv, env, (rCode, rType) => {
              if (rType !== "String") return fail(objNode, `.match() needs a string receiver (got ${leanTypeCode(rType)})`);
              if (reInfo.hasGlobal) {
                const fn = requireRegexMatchGlobalParam(reInfo);
                return { code: `(${fn} ${rCode})`, type: optionType(listType("String")) };
              }
              const fn = requireRegexMatchParam(reInfo);
              return { code: `(${fn} ${rCode})`, type: optionType("TsRegExpMatch") };
            });
          }
        }
        if (prop === "replaceAll" && expr.arguments.length === 2) {
          const reInfo = resolveStaticRegex(expr.arguments[0]!, env, sctx);
          if (reInfo) {
            if (!reInfo.hasGlobal) {
              return fail(expr, `.replaceAll() requires a global ('g') RegExp '${reInfo.node.text}' (non-global RegExp throws TypeError in JS)`);
            }
            if (reInfo.hasSticky) {
              return fail(expr, `.replaceAll() on sticky ('y') RegExp '${reInfo.node.text}' reads/mutates lastIndex and is not supported`);
            }
            const recv = transExpr(objNode, env, "String", sctx);
            const repl = transExpr(expr.arguments[1]!, env, "String", sctx);
            return bindExceptList([recv, repl], env, ([rCode, pCode], [rType, pType]) => {
              if (rType !== "String") return fail(objNode, `.replaceAll() needs a string receiver (got ${leanTypeCode(rType!)})`);
              if (pType !== "String") return fail(expr.arguments[1]!, `.replaceAll() replacement must be a string (got ${leanTypeCode(pType!)})`);
              const fn = requireRegexReplaceParam(reInfo);
              return { code: `(${fn} ${rCode!} ${pCode!})`, type: "String" };
            });
          }
          const extractStaticStrLit = (n: ts.Expression): string | undefined => {
            let cur = n;
            while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
            if (ts.isStringLiteral(cur) || ts.isNoSubstitutionTemplateLiteral(cur)) return cur.text;
            if (
              ts.isTaggedTemplateExpression(cur) &&
              ts.isPropertyAccessExpression(cur.tag) &&
              ts.isIdentifier(cur.tag.expression) &&
              cur.tag.expression.text === "String" &&
              isUnshadowedBuiltinCtor("String", env, sctx) &&
              cur.tag.name.text === "raw" &&
              ts.isNoSubstitutionTemplateLiteral(cur.template)
            ) {
              return cur.template.rawText ?? cur.template.text;
            }
            return undefined;
          };
          const searchLit = extractStaticStrLit(expr.arguments[0]!);
          const replLit = extractStaticStrLit(expr.arguments[1]!);
          if (replLit === undefined) {
            return fail(
              expr.arguments[1]!,
              `.replaceAll() with a dynamic replacement string is not supported (JS interprets '$' replacement patterns like '$&', '$$', '$\`', "$'")`,
            );
          }
          if (replLit.includes("$")) {
            return fail(
              expr.arguments[1]!,
              `.replaceAll() replacement string containing '$' is not supported (JS interprets special '$' patterns like '$&', '$$', '$\`', "$'")`,
            );
          }
          if (searchLit === undefined) {
            return fail(
              expr.arguments[0]!,
              `.replaceAll() with a dynamic search string is not supported (empty search string '' differs on UTF-16 surrogate pairs)`,
            );
          }
          if (searchLit.length === 0) {
            return fail(
              expr.arguments[0]!,
              `.replaceAll() with empty search string '' is not supported (differs on UTF-16 surrogate pairs)`,
            );
          }
          const recv = transExpr(objNode, env, "String", sctx);
          const searchExpr = transExpr(expr.arguments[0]!, env, "String", sctx);
          const replExpr = transExpr(expr.arguments[1]!, env, "String", sctx);
          return bindExceptList([recv, searchExpr, replExpr], env, ([rCode, sCode, pCode], [rType, sType, pType]) => {
            if (rType !== "String") return fail(objNode, `.replaceAll() needs a string receiver (got ${leanTypeCode(rType!)})`);
            if (sType !== "String") return fail(expr.arguments[0]!, `.replaceAll() search argument must be a string (got ${leanTypeCode(sType!)})`);
            if (pType !== "String") return fail(expr.arguments[1]!, `.replaceAll() replacement must be a string (got ${leanTypeCode(pType!)})`);
            return { code: `(tsIntercalate ${pCode!} (tsStringSplit ${rCode!} ${sCode!}))`, type: "String" };
          });
        }
        if (prop === "replace" && expr.arguments.length === 2) {
          const reInfo = resolveStaticRegex(expr.arguments[0]!, env, sctx);
          if (reInfo) {
            if (reInfo.hasSticky) {
              return fail(expr, `.replace() on sticky ('y') RegExp '${reInfo.node.text}' reads/mutates lastIndex and is not supported`);
            }
            const recv = transExpr(objNode, env, "String", sctx);
            const repl = transExpr(expr.arguments[1]!, env, "String", sctx);
            return bindExceptList([recv, repl], env, ([rCode, pCode], [rType, pType]) => {
              if (rType !== "String") return fail(objNode, `.replace() needs a string receiver (got ${leanTypeCode(rType!)})`);
              if (pType !== "String") return fail(expr.arguments[1]!, `.replace() replacement must be a string (got ${leanTypeCode(pType!)})`);
              const fn = requireRegexReplaceParam(reInfo);
              return { code: `(${fn} ${rCode!} ${pCode!})`, type: "String" };
            });
          }
        }
        if (prop === "findLast") {
          if (expr.arguments.length !== 1) fail(expr, `.findLast() takes exactly 1 argument (the predicate)`);
          const recv = transMethodRecv(undefined);
          if (!isListType(recv.type)) return fail(objNode, `.findLast() needs a list receiver (got ${leanTypeCode(recv.type)})`);
          const cb = transUnaryCb(expr.arguments[0]!, recv.type.elem, env, sctx, "findLast", "Bool");
          if (cb.cod !== "Bool") return fail(expr.arguments[0]!, `.findLast() predicate must return boolean (got ${leanTypeCode(cb.cod)})`);
          return { code: `(List.find? ${cb.code} (List.reverse ${recv.code}))`, type: optionType(recv.type.elem), undefOnly: !isOptionType(recv.type.elem) };
        }
        // Check if receiver is a record with a function-typed field/method (e.g. deps.format(n) or surface.isOpen())
        const maybeRecv = (() => {
          try {
            return transExpr(objNode, env, undefined, sctx);
          } catch {
            return undefined;
          }
        })();
        const maybeRecvRecType = maybeRecv
          ? (isExceptType(maybeRecv.type) ? maybeRecv.type.elem : maybeRecv.type)
          : undefined;
        if (maybeRecv && maybeRecvRecType && isRecordType(maybeRecvRecType)) {
          const idx = maybeRecvRecType.fields.findIndex((f) => f.name === prop);
          if (idx >= 0) {
            const fieldType = maybeRecvRecType.fields[idx]!.type;
            if (isFunType(fieldType)) {
              return bindExcept(maybeRecv, env, (recvCode) => {
                const fnCode = tupleProj(recvCode, idx, maybeRecvRecType.fields.length);
                if (expr.arguments.length === 0 && fieldType.dom === "Unit") {
                  return { code: `(${fnCode} ())`, type: fieldType.cod };
                }
                if (expr.arguments.length === 0 && isWorldTransformer(fieldType)) {
                  return { code: fnCode, type: fieldType };
                }
                let curType: LeanType = fieldType;
                const argDoms: LeanType[] = [];
                for (const [i] of expr.arguments.entries()) {
                  if (!isFunType(curType)) return fail(expr, `call to '.${prop}()' has too many arguments (argument ${i + 1})`);
                  argDoms.push(curType.dom);
                  curType = curType.cod;
                }
                const rawArgs = expr.arguments.map((a, i) => transExpr(a, env, argDoms[i], sctx));
                return bindExceptList(rawArgs, env, (codes, types) => {
                  const argCodes = codes.map((c, i) =>
                    coerceExpr({ code: c, type: types[i]! }, argDoms[i]!, expr.arguments[i]!, `argument ${i + 1} to '.${prop}()'`).code,
                  );
                  let remType = curType;
                  while (isFunType(remType) && isOptionType(remType.dom)) {
                    argCodes.push("none");
                    remType = remType.cod;
                  }
                  return { code: argCodes.length ? `(${fnCode} ${argCodes.join(" ")})` : fnCode, type: remType };
                });
              });
            }
          }
        }
        return fail(expr, `method '.${prop}()' is not supported in the subset`);
      }

      const calleeName = ts.isIdentifier(expr.expression) ? expr.expression.text : undefined;
      const isBuiltinUnshadowed = (bName: string): boolean =>
        calleeName === bName && isUnshadowedBuiltinInMod(currentMod, bName, env, sctx);
      // Built-in algebraic Promise guard on TsAsync values when not shadowed.
      if (isBuiltinUnshadowed("isPromise")) {
        if (expr.arguments.length !== 1) fail(expr, "isPromise() takes exactly 1 argument");
        const arg = transExpr(expr.arguments[0]!, env, undefined, sctx);
        if (!isAsyncType(arg.type)) fail(expr.arguments[0]!, `isPromise() expects a Promise / T | Promise<T> argument (got ${leanTypeCode(arg.type)})`);
        return { code: `(tsIsPromise ${arg.code})`, type: "Bool" };
      }
      if (isBuiltinUnshadowed("BigInt")) {
        if (expr.arguments.length !== 1) fail(expr, "BigInt() takes exactly 1 argument");
        const arg = transExpr(expr.arguments[0]!, env, "Int", sctx);
        return bindExcept(arg, env, (c, t) => {
          if (t !== "Int") fail(expr.arguments[0]!, `BigInt() expects a number/bigint argument (got ${leanTypeCode(t)})`);
          return { code: c, type: "Int" };
        });
      }
      if (isBuiltinUnshadowed("Number")) {
        if (expr.arguments.length === 0) return { code: "(0 : Int)", type: "Int" };
        if (expr.arguments.length !== 1) fail(expr, "Number() takes at most 1 argument");
        const arg = transExpr(expr.arguments[0]!, env, undefined, sctx);
        return bindExcept(arg, env, (c, t) => {
          if (t === "Int") return { code: c, type: "Int" };
          if (t === "Bool") return { code: `(if ${c} then (1 : Int) else (0 : Int))`, type: "Int" };
          return fail(
            expr.arguments[0]!,
            `Number() is only supported on number or boolean (got ${leanTypeCode(t)}; un-narrowed Option, string, unknown, and object coercions are rejected for soundness)`,
          );
        });
      }
      if (isBuiltinUnshadowed("String")) {
        if (expr.arguments.length !== 1) fail(expr, "String() takes exactly 1 argument");
        const arg = transExpr(expr.arguments[0]!, env, undefined, sctx);
        return bindExcept(arg, env, (c, t) => {
          if (t === "String") return { code: c, type: "String" };
          if (t === "Int") return { code: `(toString ${c})`, type: "String" };
          if (t === "Bool") return { code: `(if ${c} then "true" else "false")`, type: "String" };
          return fail(expr, `String() is only supported on string, number, or boolean (got ${leanTypeCode(t)})`);
        });
      }
      if (isBuiltinUnshadowed("Boolean")) {
        if (expr.arguments.length !== 1) fail(expr, "Boolean() takes exactly 1 argument");
        const arg = transExpr(expr.arguments[0]!, env, undefined, sctx);
        return bindExcept(arg, env, (c, t) => ({
          code: toJsBool(c, t, env, expr.arguments[0]!, "Boolean()", false),
          type: "Bool",
        }));
      }
      const resolvedCallee = calleeName && !env.has(calleeName) ? resolveIdentInMod(currentMod, calleeName, expr) : undefined;
      if (resolvedCallee?.kind === "skipped") {
        return fail(expr, `cannot call unsupported declaration '${calleeName}': ${resolvedCallee.reason}`);
      }
      // Imported library functions (not shadowed locally)
      if (resolvedCallee?.kind === "library") {
        return transLibraryCall(resolvedCallee.exportedName, resolvedCallee.spec, expr, env, sctx, expected);
      }
      // Top-level point-free pure function binding: specialize for charcode (Option Int) when needed.
      if (resolvedCallee?.kind === "global" && pointFreeFns.has(resolvedCallee.canon)) {
        const pf = pointFreeFns.get(resolvedCallee.canon)!;
        if (expr.arguments.length === 1 && isFunType(pf.type)) {
          const arg0 = transExpr(expr.arguments[0]!, env, pf.type.dom, sctx);
          if (isCharCodeType(arg0.type) && pf.type.dom === "Int" && pf.type.cod === "Bool") {
            const spec = specializePointFreeCharCode(resolvedCallee.canon, expr);
            return { code: `(${spec.leanName} ${arg0.code})`, type: spec.type.cod };
          }
          const coerced = coerceExpr(arg0, pf.type.dom, expr.arguments[0]!, `argument 1 of '${calleeName}'`);
          return { code: `(${pf.leanName} ${coerced.code})`, type: pf.type.cod };
        }
      }
      // Generic helper function call (in-file or cross-file): monomorphize on call-site types.
      // Type constraints `<T extends ...>` are erased at runtime and every operation in the
      // helper body is checked at the concrete monomorphized Lean type.
      if (resolvedCallee?.kind === "fn" && fnLikes.get(resolvedCallee.canon)?.typeParameters?.length) {
        const gFn = fnLikes.get(resolvedCallee.canon)!;
        const tps = gFn.typeParameters!;
        const tpNames = new Set(tps.map((tp) => tp.name.text));
        const tpBindings = new Map<string, LeanType>();
        if (expr.typeArguments?.length) {
          if (expr.typeArguments.length > tps.length) {
            return fail(expr, `too many type arguments in call to '${calleeName}'`);
          }
          for (let i = 0; i < expr.typeArguments.length; i++) {
            const tArg = annotationType(expr.typeArguments[i]!, `type argument ${i + 1} of '${calleeName}'`, expr.typeArguments[i]!);
            if (!tArg) return fail(expr.typeArguments[i]!, `could not resolve type argument ${i + 1} of '${calleeName}'`);
            tpBindings.set(tps[i]!.name.text, tArg);
          }
        }
        const argTs = expr.arguments.map((a) => transExpr(a, env, undefined, sctx));
        const matchTypeParam = (tNode: ts.TypeNode | undefined, actual: LeanType): void => {
          if (!tNode) return;
          if (ts.isParenthesizedTypeNode(tNode)) {
            matchTypeParam(tNode.type, actual);
            return;
          }
          if (ts.isTypeReferenceNode(tNode) && ts.isIdentifier(tNode.typeName) && !tNode.typeArguments?.length) {
            const tName = tNode.typeName.text;
            if (tpNames.has(tName) && !tpBindings.has(tName)) {
              tpBindings.set(tName, actual);
              return;
            }
          }
          if (ts.isUnionTypeNode(tNode)) {
            const nonNullish = tNode.types.filter((m) => !isNullishTypeNode(m));
            if (nonNullish.length < tNode.types.length && nonNullish.length === 1) {
              matchTypeParam(nonNullish[0]!, isOptionType(actual) ? actual.elem : actual);
              return;
            }
          }
          if (ts.isArrayTypeNode(tNode) && isListType(actual)) {
            matchTypeParam(tNode.elementType, actual.elem);
            return;
          }
          if (
            ts.isTypeReferenceNode(tNode) &&
            ts.isIdentifier(tNode.typeName) &&
            (tNode.typeName.text === "Array" || tNode.typeName.text === "ReadonlyArray") &&
            tNode.typeArguments?.length === 1 &&
            isListType(actual)
          ) {
            matchTypeParam(tNode.typeArguments[0]!, actual.elem);
            return;
          }
          if (ts.isTypeLiteralNode(tNode) && isRecordType(actual)) {
            for (const m of tNode.members) {
              if (ts.isPropertySignature(m) && m.type && (ts.isIdentifier(m.name) || ts.isStringLiteral(m.name))) {
                const propName = m.name.text;
                const f = actual.fields.find((af) => af.name === propName);
                if (f) matchTypeParam(m.type, isOptionType(f.type) && m.questionToken ? f.type.elem : f.type);
              }
            }
          }
        };
        for (let i = 0; i < Math.min(gFn.params.length, argTs.length); i++) {
          const argT = argTs[i]!.type;
          const rawArgType = isExceptType(argT) ? argT.elem : argT;
          matchTypeParam(gFn.params[i]!.type, rawArgType);
        }
        if (expected && gFn.returnTypeNode) {
          const expInner = isExceptType(expected) ? expected.elem : expected;
          matchTypeParam(gFn.returnTypeNode, expInner);
        }
        for (const tp of tps) {
          if (!tpBindings.has(tp.name.text) && tp.default) {
            try {
              const defT = withModule(gFn.mod, () =>
                annotationType(tp.default, `default type argument '${tp.name.text}' of '${calleeName}'`, tp, new Set(), gFn.mod.typeEnv),
              );
              if (defT) tpBindings.set(tp.name.text, defT);
            } catch {
              // Fall through to missing type parameter error below.
            }
          }
          if (!tpBindings.has(tp.name.text)) {
            return fail(expr, `could not infer type parameter '${tp.name.text}' for generic call '${calleeName}'`);
          }
          if (tp.constraint) {
            const actual = tpBindings.get(tp.name.text)!;
            let constraintT: LeanType | undefined;
            try {
              constraintT = withModule(gFn.mod, () =>
                withTypeParams(tpBindings, () =>
                  annotationType(tp.constraint, `constraint on '${tp.name.text}' of '${calleeName}'`, tp, new Set(), gFn.mod.typeEnv),
                ),
              );
            } catch {
              constraintT = undefined;
            }
            if (constraintT === "String" || constraintT === "Int" || constraintT === "Bool") {
              if (actual !== constraintT) {
                return fail(
                  expr,
                  `type argument '${leanTypeCode(actual)}' for '${tp.name.text}' in '${calleeName}' violates constraint '${tp.constraint.getText(gFn.mod.sf)}'`,
                );
              }
            } else if (constraintT && isListType(constraintT)) {
              if (!isListType(actual)) {
                return fail(
                  expr,
                  `type argument '${leanTypeCode(actual)}' for '${tp.name.text}' in '${calleeName}' violates constraint '${tp.constraint.getText(gFn.mod.sf)}'`,
                );
              }
            } else if (constraintT && isRecordType(constraintT)) {
              if (actual === "Int" || actual === "String" || actual === "Bool") {
                const reqNonPrim = constraintT.fields.some(
                  (f) => !isOptionType(f.type) && !PRIMITIVE_PROTO_MEMBERS.has(f.name),
                );
                if (reqNonPrim) {
                  return fail(
                    expr,
                    `type argument '${leanTypeCode(actual)}' for '${tp.name.text}' in '${calleeName}' violates constraint '${tp.constraint.getText(gFn.mod.sf)}'`,
                  );
                }
              } else if (isRecordType(actual)) {
                for (const cf of constraintT.fields) {
                  const af = actual.fields.find((f) => f.name === cf.name);
                  if (!isOptionType(cf.type)) {
                    if (!af || !sameLeanType(af.type, cf.type)) {
                      return fail(
                        expr,
                        `type argument '${leanTypeCode(actual)}' for '${tp.name.text}' in '${calleeName}' violates constraint '${tp.constraint.getText(gFn.mod.sf)}' (missing/mismatched field '${cf.name}')`,
                      );
                    }
                  } else if (af && !sameLeanType(af.type, cf.type) && !sameLeanType(af.type, cf.type.elem)) {
                    return fail(
                      expr,
                      `type argument '${leanTypeCode(actual)}' for '${tp.name.text}' in '${calleeName}' violates constraint '${tp.constraint.getText(gFn.mod.sf)}' (mismatched field '${cf.name}')`,
                    );
                  }
                }
              }
            }
          }
        }
        const spec = specializeGenericHelper(resolvedCallee.canon, tpBindings, expr);
        mergeAbstracts(spec.abstractParams);
        if (expr.arguments.length > spec.params.length) {
          return fail(expr, `call to '${calleeName}' has too many arguments`);
        }
        return bindExceptList(argTs, env, (codes, types) => {
          const argCodes = codes.map((c, i) =>
            coerceExpr({ code: c, type: types[i]! }, spec.params[i]!.type, expr.arguments[i]!, `argument ${i + 1} of '${calleeName}'`).code,
          );
          for (let i = argCodes.length; i < spec.params.length; i++) {
            if (!isOptionType(spec.params[i]!.type)) {
              return fail(expr, `call to '${calleeName}' is missing required argument ${i + 1}`);
            }
            argCodes.push("none");
          }
          const allArgs = [...spec.abstractParams.map((p) => p.leanName), ...argCodes];
          return {
            code: allArgs.length ? `(${spec.leanName} ${allArgs.join(" ")})` : spec.leanName,
            type: spec.returnType,
          };
        });
      }
      // Pure runtime type/nullability predicate (local or cross-file linked):
      // specialize soundly at the argument's concrete Lean type.
      if (
        resolvedCallee?.kind === "fn" &&
        reachableRuntimePredFns.has(resolvedCallee.canon) &&
        expr.arguments.length === 1
      ) {
        const pred = reachableRuntimePredFns.get(resolvedCallee.canon)!;
        const argRaw = transExpr(expr.arguments[0]!, env, undefined, sctx);
        return bindExcept(argRaw, env, (aCode, aType) =>
          emitRuntimeTypePred(pred, aCode, aType, expr.arguments[0]!, env, sctx, expr),
        );
      }
      if (resolvedCallee?.kind === "fn" && failedCalleeErrors.has(resolvedCallee.canon)) {
        throw failedCalleeErrors.get(resolvedCallee.canon)!;
      }
      // Local or linked pure / world-threaded helper call: monomorphize Int parameters that receive charcode (Option Int).
      if (resolvedCallee?.kind === "fn" && isLocalPureHelper(resolvedCallee.canon, env)) {
        const canon = resolvedCallee.canon;
        const sig = sigs.get(canon)!;
        const userParams = sig.usesWorldState && !sig.abstractWorldFn ? sig.params.slice(0, -1) : sig.params;
        if (expr.arguments.length <= userParams.length) {
          const missingAllOpt = userParams
            .slice(expr.arguments.length)
            .every((p) => isOptionType(p.type) || isNullishType(p.type));
          if (expr.arguments.length === userParams.length || missingAllOpt) {
            if (sig.usesWorldState && !sctx.canUseWorldState) {
              return fail(expr, `world-threaded helper '${calleeName}' cannot be called inside this pure/async/exception/callback context`);
            }
            // Sound structural width projection on call arguments is only permitted when
            // calling a translated (non-abstracted) helper that does not perform closed-record
            // reflection (`Object.entries`), because its Lean body only reads declared fields.
            const canWidthProjArg =
              !sig.abstractWorldFn &&
              !(sig.abstractParams ?? []).some((p) => p.tsName.startsWith("tsObjectEntries_"));
            const calleeMod = fnLikes.get(canon)?.mod ?? currentMod;
            if (!sig.abstractWorldFn) {
              for (let i = 0; i < expr.arguments.length; i++) {
                checkNarrowedTagCompat(expr.arguments[i]!, sig.paramNodes[i]?.type, calleeMod.typeEnv, sctx);
              }
            }
            const argSctx: StmtCtx = canWidthProjArg
              ? { ...sctx, allowWidthProj: true, allowNarrowedUnionMat: !sig.abstractWorldFn }
              : { ...sctx, allowWidthProj: false, allowNarrowedUnionMat: !sig.abstractWorldFn };
            const argTs = expr.arguments.map((a, i) => transExpr(a, env, userParams[i]!.type, argSctx));
            const ccMask =
              !sig.usesWorldState && expr.arguments.length === userParams.length
                ? argTs.map((at, i) => isCharCodeParamCandidate(sig, i, at.type))
                : [];
            if (ccMask.some(Boolean) && argTs.every((at) => !isExceptType(at.type) && !isWorldValType(at.type))) {
              const spec = specializeCharCodeHelper(canon, ccMask, expr);
              mergeAbstracts(spec.abstractParams);
              const argCodes = argTs.map((at, i) =>
                ccMask[i]
                  ? at.code
                  : coerceExpr(at, spec.params[i]!.type, expr.arguments[i]!, `argument ${i + 1} of '${calleeName}'`, canWidthProjArg).code,
              );
              const allArgs = [...(spec.abstractParams ?? []).map((p) => p.leanName), ...argCodes];
              return { code: `(${spec.leanName} ${allArgs.join(" ")})`, type: spec.returnType };
            }
            if (sig.returnType === undefined) return fail(expr, `function '${calleeName}' used as a value before it is translated`);
            mergeAbstracts(sig.abstractParams);
            const retType = sig.returnType;
            return bindExceptList(argTs, env, (codes, types) => {
              const argCodes = codes.map((c, i) =>
                coerceExpr(
                  { code: c, type: types[i]! },
                  userParams[i]!.type,
                  expr.arguments[i]!,
                  `argument ${i + 1} of '${calleeName}'`,
                  canWidthProjArg,
                ).code,
              );
              for (let i = argCodes.length; i < userParams.length; i++) {
                argCodes.push(isNullishType(userParams[i]!.type) ? "TsNullish.undefVal" : "none");
              }
              if (sig.dtsMutatedTypes) {
                for (const mt of sig.dtsMutatedTypes) {
                  currentDtsNonPrimCalls?.push({ callNode: expr, argType: mt });
                }
              }
              if (sig.dtsReturnedNonPrimTypes) {
                for (const rt of sig.dtsReturnedNonPrimTypes) {
                  currentDtsReturnedNonPrims?.push({ callNode: expr, retType: rt });
                }
              }
              if (sig.hasAnyDtsCall || sig.abstractWorldFn || sig.usesWorldState) {
                currentAllDtsCallNodes?.push(expr);
              }
              if (sig.pureReadTypes) {
                for (const rt of sig.pureReadTypes) {
                  recordPureNonPrimRead(expr, rt);
                }
              }
              const retFlags = {
                ...(sig.returnUndefOnly ? { undefOnly: true } : {}),
                ...(sig.returnNullOnly ? { nullOnly: true } : {}),
              };
              if (sig.abstractWorldFn) {
                markWorldUsed();
                const allArgs = [WORLD_VAR, ...argCodes];
                return { code: `(${sig.abstractWorldFn} ${allArgs.join(" ")})`, type: retType, ...retFlags };
              }
              if (sig.usesWorldState) {
                markWorldUsed();
                const allArgs = [...(sig.abstractParams ?? []).map((p) => p.leanName), ...argCodes, WORLD_VAR];
                return { code: `(${prefix}${leanIdent(canon)} ${allArgs.join(" ")})`, type: retType, ...retFlags };
              }
              const allArgs = [...(sig.abstractParams ?? []).map((p) => p.leanName), ...argCodes];
              return {
                code: allArgs.length ? `(${prefix}${leanIdent(canon)} ${allArgs.join(" ")})` : `${prefix}${leanIdent(canon)}`,
                type: retType,
                ...retFlags,
              };
            });
          }
        }
      }
      // General application (propagate expected return type into curried library calls).
      const innerLibCallee =
        expected &&
        expr.arguments.length === 1 &&
        ts.isCallExpression(expr.expression) &&
        ts.isIdentifier(expr.expression.expression) &&
        !env.has(expr.expression.expression.text)
          ? resolveIdentInMod(currentMod, expr.expression.expression.text, expr.expression)
          : undefined;
      const calleeT =
        innerLibCallee?.kind === "library" && ts.isCallExpression(expr.expression)
          ? transLibraryCall(
            innerLibCallee.exportedName,
            innerLibCallee.spec,
            expr.expression,
            env,
            sctx,
            undefined,
            expected,
          )
          : transExpr(expr.expression, env, undefined, sctx);
      return bindExcept(calleeT, env, (fnCode, fnType) => {
        let curType: LeanType = fnType;
        const argDoms: LeanType[] = [];
        for (const [i] of expr.arguments.entries()) {
          if (!isFunType(curType)) {
            return fail(expr, calleeName
              ? `call to '${calleeName}' has too many arguments (argument ${i + 1} has no parameter to bind to)`
              : `too many arguments in call (argument ${i + 1} has no parameter to bind to)`);
          }
          argDoms.push(curType.dom);
          curType = curType.cod;
        }
        const rawArgs = expr.arguments.map((a, i) => transExpr(a, env, argDoms[i], sctx));
        return bindExceptList(rawArgs, env, (codes, types) => {
          const argCodes = codes.map((c, i) =>
            coerceExpr(
              { code: c, type: types[i]! },
              argDoms[i]!,
              expr.arguments[i]!,
              calleeName ? `argument ${i + 1} of '${calleeName}'` : `call argument ${i + 1}`,
            ).code,
          );
          if (expr.arguments.length === 0 && isFunType(curType) && curType.dom === "Unit") {
            return { code: `(${fnCode} ())`, type: curType.cod };
          }
          return { code: argCodes.length ? `(${fnCode} ${argCodes.join(" ")})` : fnCode, type: curType };
        });
      });
    }
    if (ts.isStringLiteral(expr)) return { code: JSON.stringify(expr.text), type: "String" };
    if (ts.isNoSubstitutionTemplateLiteral(expr)) return { code: JSON.stringify(expr.text), type: "String" };
    if (
      ts.isTaggedTemplateExpression(expr) &&
      ts.isPropertyAccessExpression(expr.tag) &&
      ts.isIdentifier(expr.tag.expression) &&
      expr.tag.expression.text === "String" &&
      isUnshadowedBuiltinCtor("String", env, sctx) &&
      expr.tag.name.text === "raw" &&
      ts.isNoSubstitutionTemplateLiteral(expr.template)
    ) {
      return { code: JSON.stringify(expr.template.rawText ?? expr.template.text), type: "String" };
    }
    if (ts.isTemplateExpression(expr)) {
      const spanExprs = expr.templateSpans.map((sp) => {
        let spExpr = sp.expression;
        if (sctx.errorCtorNeverParams && sctx.errorCtorNeverParams.size > 0) {
          let cur: ts.Expression = spExpr;
          while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
          if (
            (ts.isAsExpression(cur) || ts.isTypeAssertionExpression(cur)) &&
            cur.type.kind === ts.SyntaxKind.StringKeyword
          ) {
            let inner: ts.Expression = cur.expression;
            while (ts.isParenthesizedExpression(inner)) inner = inner.expression;
            if (ts.isIdentifier(inner) && sctx.errorCtorNeverParams.has(inner.text)) {
              spExpr = inner;
            }
          }
        }
        return transExpr(spExpr, env, undefined, sctx);
      });
      return bindExceptList(spanExprs, env, (codes, types) => {
        const terms: string[] = [];
        if (expr.head.text) terms.push(JSON.stringify(expr.head.text));
        for (let i = 0; i < expr.templateSpans.length; i++) {
          const span = expr.templateSpans[i]!;
          const c = codes[i]!;
          const t = types[i]!;
          if (t === "String") terms.push(c);
          else if (t === "Int" || t === "Bool") terms.push(`(toString ${c})`);
          else return fail(span.expression, `template interpolation must be number/boolean/string (got ${leanTypeCode(t)})`);
          if (span.literal.text) terms.push(JSON.stringify(span.literal.text));
        }
        if (terms.length === 0) return { code: `""`, type: "String" };
        return { code: terms.reduce((acc, t) => `(${acc} ++ ${t})`), type: "String" };
      });
    }
    if (ts.isNewExpression(expr)) {
      if (ts.isIdentifier(expr.expression) && expr.expression.text === "Set" && isUnshadowedBuiltinCtor("Set", env, sctx)) {
        const expUnwrapped = expected && isOptionType(expected) ? expected.elem : expected;
        const explicitElem =
          expr.typeArguments?.length === 1
            ? annotationType(expr.typeArguments[0]!, "Set element type", expr)
            : undefined;
        const expectedElem = explicitElem ?? (expUnwrapped && isJsSetType(expUnwrapped) ? expUnwrapped.elem : undefined);
        const targetListType = expectedElem ? listType(expectedElem) : undefined;
        if (!expr.arguments || expr.arguments.length === 0) {
          if (expectedElem) {
            if (expectedElem !== "String" && expectedElem !== "Bool" && expectedElem !== "Int") {
              return fail(expr, `new Set() element type must be string, boolean, or static finite number (got ${leanTypeCode(expectedElem)})`);
            }
            return {
              code: `([] : (List ${leanTypeCode(expectedElem)}))`,
              type: jsSetType(expectedElem),
            };
          }
          return fail(expr, "empty 'new Set()' requires an expected or explicit element type");
        }
        if (expr.arguments.length !== 1) return fail(expr, "new Set() takes at most 1 argument");
        const argNode = expr.arguments[0]!;
        const arg = transExpr(argNode, env, targetListType, sctx);
        if (isJsSetType(arg.type)) {
          return { code: arg.code, type: arg.type };
        }
        if (!isListType(arg.type)) return fail(argNode, `new Set() argument must be an array/list or Set (got ${leanTypeCode(arg.type)})`);
        const elem = arg.type.elem;
        if (elem === "String" || elem === "Bool") {
          return { code: arg.code, type: jsSetType(elem) };
        }
        if (elem === "Int") {
          let unwrappedArg = argNode;
          while (
            ts.isParenthesizedExpression(unwrappedArg) ||
            ts.isSatisfiesExpression(unwrappedArg) ||
            (ts.isAsExpression(unwrappedArg) &&
              ts.isTypeReferenceNode(unwrappedArg.type) &&
              ts.isIdentifier(unwrappedArg.type.typeName) &&
              unwrappedArg.type.typeName.text === "const")
          ) {
            unwrappedArg = unwrappedArg.expression;
          }
          const allStaticInts =
            ts.isArrayLiteralExpression(unwrappedArg) &&
            unwrappedArg.elements.every(
              (el) => !ts.isSpreadElement(el) && !ts.isOmittedExpression(el) && isStaticFiniteIntExpr(el, currentMod),
            );
          if (!allStaticInts) {
            return fail(
              argNode,
              "new Set() with dynamic numeric elements is not supported (JS SameValueZero differs on NaN); use string/boolean sets or static integer literal sets",
            );
          }
          return { code: arg.code, type: jsSetType("Int") };
        }
        return fail(
          argNode,
          `new Set() with non-primitive elements (${leanTypeCode(elem)}) is not supported (JS Set uses reference identity, not structural equality)`,
        );
      }
      if (ts.isIdentifier(expr.expression) && expr.expression.text === "Map" && isUnshadowedBuiltinCtor("Map", env, sctx)) {
        return fail(
          expr,
          "Map values are only supported as read-only static bindings or direct .get()/.has()/.size receivers",
        );
      }
      const ERROR_CTORS = BUILTIN_ERROR_CTORS;
      const evalErrorSubclassCtor = (
        info: ErrorSubclassInfo,
        evaluatedArgs: { code: string; type: LeanType; isUndefLit: boolean; node: ts.Node }[],
        callNode: ts.Node,
      ): { ctorTag: string; nameCode: string; msgCode: string } => {
        if (!info.ctor) {
          // Inherited constructor from base
          if (info.base.kind === "builtin") {
            let msgCode = `""`;
            if (evaluatedArgs.length === 1) {
              const a0 = evaluatedArgs[0]!;
              if (a0.type !== "String") {
                return fail(a0.node, `new ${info.className}(message) requires a string message (got ${leanTypeCode(a0.type)})`);
              }
              msgCode = a0.code;
            } else if (evaluatedArgs.length > 1) {
              return fail(callNode, `new ${info.className}(...) with ${evaluatedArgs.length} arguments (e.g. options/cause) is not supported in the Lean subset`);
            }
            let nameCode = JSON.stringify(info.base.name);
            if (info.nameOverride) {
              if (info.nameOverride.kind === "selfClassName") nameCode = JSON.stringify(info.className);
              else nameCode = withModule(info.mod, () => {
                const nt = transExpr(info.nameOverride!.kind === "expr" ? info.nameOverride!.expr : callNode as ts.Expression, new Map(), "String", emptyCtx);
                if (nt.type !== "String") return fail(callNode, `Error subclass '${info.className}' name must be a string`);
                return nt.code;
              });
            }
            return { ctorTag: info.ctorTag, nameCode, msgCode };
          }
          const baseRes = evalErrorSubclassCtor(info.base.info, evaluatedArgs, callNode);
          let nameCode = baseRes.nameCode;
          if (info.nameOverride) {
            if (info.nameOverride.kind === "selfClassName") nameCode = JSON.stringify(info.className);
            else nameCode = withModule(info.mod, () => {
              const nt = transExpr(info.nameOverride!.kind === "expr" ? info.nameOverride!.expr : callNode as ts.Expression, new Map(), "String", emptyCtx);
              if (nt.type !== "String") return fail(callNode, `Error subclass '${info.className}' name must be a string`);
              return nt.code;
            });
          }
          return { ctorTag: info.ctorTag, nameCode, msgCode: baseRes.msgCode };
        }
        const params = info.ctor.parameters;
        if (evaluatedArgs.length > params.length) {
          return fail(callNode, `new ${info.className}(...) received ${evaluatedArgs.length} arguments, expected at most ${params.length}`);
        }
        const ctorEnv = new Map<string, LeanType>();
        const ctorVals = new Map<string, { code: string; type: LeanType }>();
        const omittedParams = new Set<string>();
        const neverParams = new Set<string>();
        for (let pi = 0; pi < params.length; pi++) {
          const p = params[pi]!;
          const pName = (p.name as ts.Identifier).text;
          if (p.type && p.type.kind === ts.SyntaxKind.NeverKeyword) neverParams.add(pName);
          if (pi < evaluatedArgs.length) {
            const ea = evaluatedArgs[pi]!;
            if (ea.isUndefLit) {
              omittedParams.add(pName);
            } else {
              ctorEnv.set(pName, ea.type);
              ctorVals.set(pName, { code: ea.code, type: ea.type });
            }
          } else if (p.initializer) {
            const defVal = withModule(info.mod, () => transExpr(p.initializer!, new Map(), undefined, emptyCtx));
            if (isExceptType(defVal.type)) {
              return fail(p.initializer, `Error subclass '${info.className}' default parameter cannot throw`);
            }
            ctorEnv.set(pName, defVal.type);
            ctorVals.set(pName, { code: defVal.code, type: defVal.type });
          } else if (p.questionToken) {
            omittedParams.add(pName);
          } else {
            return fail(callNode, `new ${info.className}(...) missing required argument '${pName}'`);
          }
        }
        const wrapCtorLets = (bodyCode: string): string => {
          let code = bodyCode;
          for (const [pName, val] of [...ctorVals.entries()].reverse()) {
            code = `(let ${leanIdent(pName)} : ${leanTypeCode(val.type)} := ${val.code}; ${code})`;
          }
          return code;
        };
        const ctorSctx: StmtCtx = {
          ...emptyCtx,
          errorCtorNeverParams: neverParams.size > 0 ? neverParams : undefined,
        };
        const superCall = info.superCall!;
        let baseNameCode: string;
        let msgCode: string;
        if (info.base.kind === "builtin") {
          if (superCall.arguments.length > 2) {
            return fail(superCall, `Error subclass '${info.className}' super(...) with ${superCall.arguments.length} arguments is not supported`);
          }
          if (superCall.arguments.length === 2) {
            let optArg = superCall.arguments[1]!;
            while (ts.isParenthesizedExpression(optArg)) optArg = optArg.expression;
            const isOmittedOpt =
              (ts.isIdentifier(optArg) && optArg.text === "undefined" && !ctorEnv.has("undefined")) ||
              (ts.isIdentifier(optArg) && omittedParams.has(optArg.text));
            if (!isOmittedOpt) {
              return fail(callNode, `new ${info.className}(...) with ErrorOptions/cause is not supported in the Lean subset`);
            }
          }
          baseNameCode = JSON.stringify(info.base.name);
          if (superCall.arguments.length === 0) {
            msgCode = `""`;
          } else {
            const rawMsg = withModule(info.mod, () => transExpr(superCall.arguments[0]!, ctorEnv, "String", ctorSctx));
            if (isExceptType(rawMsg.type)) {
              return fail(superCall.arguments[0]!, `Error subclass '${info.className}' super(...) message cannot throw`);
            }
            if (rawMsg.type !== "String") {
              return fail(superCall.arguments[0]!, `Error subclass '${info.className}' super(...) message must be a string (got ${leanTypeCode(rawMsg.type)})`);
            }
            msgCode = wrapCtorLets(rawMsg.code);
          }
        } else {
          const superArgs = superCall.arguments.map((sa) => {
            let u = sa;
            while (ts.isParenthesizedExpression(u)) u = u.expression;
            if ((ts.isIdentifier(u) && u.text === "undefined" && !ctorEnv.has("undefined")) || (ts.isIdentifier(u) && omittedParams.has(u.text))) {
              return { code: "()", type: "Unit" as LeanType, isUndefLit: true, node: sa };
            }
            const ev = withModule(info.mod, () => transExpr(sa, ctorEnv, undefined, ctorSctx));
            if (isExceptType(ev.type)) {
              return fail(sa, `Error subclass '${info.className}' super(...) argument cannot throw`);
            }
            return { code: wrapCtorLets(ev.code), type: ev.type, isUndefLit: false, node: sa };
          });
          const baseRes = evalErrorSubclassCtor(info.base.info, superArgs, callNode);
          baseNameCode = baseRes.nameCode;
          msgCode = baseRes.msgCode;
        }
        let nameCode = baseNameCode;
        if (info.nameOverride) {
          if (info.nameOverride.kind === "selfClassName") {
            nameCode = JSON.stringify(info.className);
          } else {
            const nameExpr = info.nameOverride.expr;
            const rawName = withModule(info.mod, () => transExpr(nameExpr, ctorEnv, "String", ctorSctx));
            if (isExceptType(rawName.type)) {
              return fail(nameExpr, `Error subclass '${info.className}' this.name expression cannot throw`);
            }
            if (rawName.type !== "String") {
              return fail(nameExpr, `Error subclass '${info.className}' this.name must be a string (got ${leanTypeCode(rawName.type)})`);
            }
            nameCode = wrapCtorLets(rawName.code);
          }
        }
        return { ctorTag: info.ctorTag, nameCode, msgCode };
      };

      if (ts.isIdentifier(expr.expression) && !env.has(expr.expression.text)) {
        const resolvedNew = resolveIdentInMod(currentMod, expr.expression.text, expr.expression);
        if (resolvedNew?.kind === "skipped") {
          return fail(expr, `cannot instantiate unsupported class '${expr.expression.text}': ${resolvedNew.reason}`);
        }
        if (resolvedNew?.kind === "errorClass") {
          const info = resolvedNew.info;
          const rawArgs = expr.arguments ?? [];
          const transArgs: TypedExpr[] = [];
          const undefMask: boolean[] = [];
          for (const a of rawArgs) {
            let u = a;
            while (ts.isParenthesizedExpression(u)) u = u.expression;
            if (ts.isIdentifier(u) && u.text === "undefined" && !env.has("undefined")) {
              transArgs.push({ code: "()", type: "Unit" });
              undefMask.push(true);
            } else {
              transArgs.push(transExpr(a, env, undefined, sctx));
              undefMask.push(false);
            }
          }
          return bindExceptList(transArgs, env, (codes, types) => {
            const evArgs = codes.map((c, idx) => ({
              code: c,
              type: types[idx]!,
              isUndefLit: undefMask[idx]!,
              node: rawArgs[idx]!,
            }));
            const { ctorTag, nameCode, msgCode } = evalErrorSubclassCtor(info, evArgs, expr);
            const expInner = expected && isExceptType(expected) ? expected.elem : expected;
            if (expInner === "TsErr") {
              return { code: `(TsErr.errObj ${JSON.stringify(ctorTag)} ${nameCode} ${msgCode})`, type: "TsErr" };
            }
            return { code: `(${JSON.stringify(ctorTag)}, ${nameCode}, ${msgCode})`, type: "TsError" };
          });
        }
      }
      if (ts.isIdentifier(expr.expression) && ERROR_CTORS.has(expr.expression.text) && !env.has(expr.expression.text)) {
        const ctorName = expr.expression.text;
        const args = expr.arguments ?? [];
        if (args.length === 0) {
          const expInner = expected && isExceptType(expected) ? expected.elem : expected;
          if (expInner === "TsErr") return { code: `(TsErr.errObj ${JSON.stringify(ctorName)} ${JSON.stringify(ctorName)} "")`, type: "TsErr" };
          return { code: `(${JSON.stringify(ctorName)}, ${JSON.stringify(ctorName)}, "")`, type: "TsError" };
        }
        if (args.length === 1) {
          const msgRaw = transExpr(args[0]!, env, "String", sctx);
          return bindExcept(msgRaw, env, (mCode, mType) => {
            if (mType !== "String") return fail(args[0]!, `new ${ctorName}(message) requires a string message (got ${leanTypeCode(mType)})`);
            const expInner = expected && isExceptType(expected) ? expected.elem : expected;
            if (expInner === "TsErr") return { code: `(TsErr.errObj ${JSON.stringify(ctorName)} ${JSON.stringify(ctorName)} ${mCode})`, type: "TsErr" };
            return { code: `(${JSON.stringify(ctorName)}, ${JSON.stringify(ctorName)}, ${mCode})`, type: "TsError" };
          });
        }
        return fail(expr, `new ${ctorName}(...) with ${args.length} arguments (e.g. options/cause) is not supported in the Lean subset`);
      }
      return fail(expr, `unsupported 'new' expression in reproof subset`);
    }
    if (ts.isObjectLiteralExpression(expr)) {
      return transObjectLiteral(expr, env, expected, sctx, false);
    }
    if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) return transLambda(expr, env, undefined, undefined, sctx);
    if (ts.isArrayLiteralExpression(expr)) {
      let expUnwrapped = expected;
      if (expUnwrapped && isWorldValType(expUnwrapped)) expUnwrapped = expUnwrapped.snd;
      if (expUnwrapped && isExceptType(expUnwrapped)) expUnwrapped = expUnwrapped.elem;
      if (expUnwrapped && isAsyncType(expUnwrapped)) expUnwrapped = expUnwrapped.elem;
      if (expUnwrapped && (isOptionType(expUnwrapped) || isNullishType(expUnwrapped))) expUnwrapped = expUnwrapped.elem;
      if (expr.elements.length === 0) {
        if (expUnwrapped && isListType(expUnwrapped)) return { code: "[]", type: expUnwrapped };
        return fail(expr, "empty array literal '[]' needs a contextual or explicit array type annotation (e.g. 'const out: number[] = []')");
      }
      if (expUnwrapped && isProdType(expUnwrapped) && !expr.elements.some(ts.isSpreadElement)) {
        const comps = flattenProd(expUnwrapped)!;
        if (
          expr.elements.length <= comps.length &&
          comps.slice(expr.elements.length).every((c) => isOptionType(c))
        ) {
          const rawEls = expr.elements.map((el, i) => transExpr(el, env, comps[i], sctx));
          return bindExceptList(rawEls, env, (codes, types) => {
            const coerced = codes.map((c, i) => coerceExpr({ code: c, type: types[i]! }, comps[i]!, expr.elements[i]!, `tuple element ${i + 1}`).code);
            for (let i = expr.elements.length; i < comps.length; i++) {
              coerced.push("none");
            }
            return { code: tupleExpr(coerced), type: expUnwrapped };
          });
        }
      }
      let elemExp = expUnwrapped && isListType(expUnwrapped) ? expUnwrapped.elem : undefined;
      if (!elemExp && expr.elements.length >= 2 && !expr.elements.some(ts.isSpreadElement)) {
        const savedAbs = currentAbstracts ? new Map(currentAbstracts) : undefined;
        const savedWorld = currentWorldUsedRef?.used;
        const probeType = (node: ts.Expression): LeanType | undefined => {
          try {
            const r = transExpr(node, env, undefined, sctx);
            if (isExceptType(r.type) || isWorldValType(r.type)) return undefined;
            return r.type;
          } catch {
            return undefined;
          }
        };
        const unwrapExpr = (n: ts.Expression): ts.Expression => {
          let cur = n;
          while (
            ts.isParenthesizedExpression(cur) ||
            (ts.isAsExpression(cur) && ts.isTypeReferenceNode(cur.type) && ts.isIdentifier(cur.type.typeName) && cur.type.typeName.text === "const")
          ) {
            cur = cur.expression;
          }
          return cur;
        };
        try {
          const unwrappedEls = expr.elements.map(unwrapExpr);
          if (unwrappedEls.every((el) => ts.isObjectLiteralExpression(el) && el.properties.every((p) => ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)))) {
            const objs = unwrappedEls as ts.ObjectLiteralExpression[];
            const fieldOrder = new Set<string>();
            const propMaps = objs.map((obj) => {
              const m = new Map<string, ts.Expression>();
              for (const p of obj.properties) {
                if (ts.isShorthandPropertyAssignment(p)) {
                  fieldOrder.add(p.name.text);
                  m.set(p.name.text, p.name);
                } else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) {
                  fieldOrder.add(p.name.text);
                  m.set(p.name.text, p.initializer);
                } else {
                  return undefined;
                }
              }
              return m;
            });
            if (propMaps.every((m) => m !== undefined) && fieldOrder.size > 0) {
              const unifiedFields: RecordField[] = [];
              let needsUnified = false;
              let ok = true;
              for (const fname of fieldOrder) {
                let hasNull = false;
                let hasUndef = false;
                let hasOpt = false;
                let baseType: LeanType | undefined;
                for (const pm of propMaps as Map<string, ts.Expression>[]) {
                  const valExpr = pm.get(fname);
                  if (!valExpr || isUndefinedExpr(valExpr)) {
                    hasUndef = true;
                    continue;
                  }
                  if (isNullExpr(valExpr)) {
                    hasNull = true;
                    continue;
                  }
                  const pt = probeType(valExpr);
                  if (!pt || isNullishType(pt)) { ok = false; break; }
                  const core = isOptionType(pt) ? pt.elem : pt;
                  if (isOptionType(pt)) hasOpt = true;
                  if (!baseType) baseType = core;
                  else if (!sameLeanType(baseType, core)) { ok = false; break; }
                }
                if (!ok || !baseType || (hasNull && hasUndef)) { ok = false; break; }
                if (hasNull || hasUndef) needsUnified = true;
                unifiedFields.push({ name: fname, type: hasNull || hasUndef || hasOpt ? optionType(baseType) : baseType });
              }
              if (ok && needsUnified) {
                elemExp = recordType(unifiedFields);
              }
            }
          } else if (unwrappedEls.every((el) => ts.isArrayLiteralExpression(el) && !el.elements.some(ts.isSpreadElement))) {
            const arrs = unwrappedEls as ts.ArrayLiteralExpression[];
            const maxLen = Math.max(...arrs.map((a) => a.elements.length));
            const minLen = Math.min(...arrs.map((a) => a.elements.length));
            if (maxLen >= 2 && minLen >= 1) {
              const colTypes: LeanType[] = [];
              let hasNullishOrOmitted = false;
              let ok = true;
              for (let c = 0; c < maxLen; c++) {
                let hasNull = false;
                let hasUndef = false;
                let hasOpt = false;
                let baseType: LeanType | undefined;
                for (const a of arrs) {
                  if (c >= a.elements.length) {
                    hasUndef = true;
                    continue;
                  }
                  const cell = a.elements[c]!;
                  if (isUndefinedExpr(cell)) {
                    hasUndef = true;
                    continue;
                  }
                  if (isNullExpr(cell)) {
                    hasNull = true;
                    continue;
                  }
                  const pt = probeType(cell);
                  if (!pt || isNullishType(pt)) { ok = false; break; }
                  const core = isOptionType(pt) ? pt.elem : pt;
                  if (isOptionType(pt)) hasOpt = true;
                  if (!baseType) baseType = core;
                  else if (!sameLeanType(baseType, core)) { ok = false; break; }
                }
                if (!ok || !baseType || (hasNull && hasUndef)) { ok = false; break; }
                if (hasNull || hasUndef) hasNullishOrOmitted = true;
                colTypes.push(hasNull || hasUndef || hasOpt ? optionType(baseType) : baseType);
              }
              if (ok && hasNullishOrOmitted) {
                const allSameCol = colTypes.every((ct) => sameLeanType(ct, colTypes[0]!));
                // Avoid turning jagged homogeneous 2D arrays like [[1, 2], [3, 4, 5]] into tuples.
                if (!allSameCol || (minLen === maxLen && colTypes.some((ct) => isOptionType(ct)))) {
                  elemExp = tupleType(colTypes);
                }
              }
            }
          } else if (unwrappedEls.some(isNullOrUndefinedExpr)) {
            const hasNull = unwrappedEls.some(isNullExpr);
            const hasUndef = unwrappedEls.some(isUndefinedExpr);
            let baseType: LeanType | undefined;
            let ok = !(hasNull && hasUndef);
            for (const el of unwrappedEls) {
              if (!ok) break;
              if (isNullOrUndefinedExpr(el)) continue;
              const pt = probeType(el);
              if (!pt || isNullishType(pt)) { ok = false; break; }
              const core = isOptionType(pt) ? pt.elem : pt;
              if (!baseType) baseType = core;
              else if (!sameLeanType(baseType, core)) { ok = false; break; }
            }
            if (ok && baseType) {
              elemExp = optionType(baseType);
            }
          }
        } finally {
          if (savedAbs && currentAbstracts) {
            currentAbstracts.clear();
            for (const [k, v] of savedAbs) currentAbstracts.set(k, v);
          }
          if (currentWorldUsedRef && savedWorld !== undefined) {
            currentWorldUsedRef.used = savedWorld;
          }
        }
      }
      if (expr.elements.some(ts.isSpreadElement)) {
        const rawSteps = expr.elements.map((el) =>
          ts.isSpreadElement(el)
            ? { spread: true as const, el, expr: transExpr(el.expression, env, elemExp ? listType(elemExp) : undefined, sctx) }
            : { spread: false as const, el, expr: transExpr(el, env, elemExp, sctx) },
        );
        return bindExceptList(rawSteps.map((s) => s.expr), env, (codes, types) => {
          let inferredElem: LeanType | undefined = elemExp;
          const chunks: string[] = [];
          let pending: string[] = [];
          const flush = () => {
            if (pending.length > 0) {
              chunks.push(`[${pending.join(", ")}]`);
              pending = [];
            }
          };
          for (let i = 0; i < rawSteps.length; i++) {
            const st = rawSteps[i]!;
            const c = codes[i]!;
            const t = types[i]!;
            if (st.spread) {
              flush();
              if (!isListType(t)) return fail(st.el, `array spread requires a list (got ${leanTypeCode(t)})`);
              recordPureNonPrimRead(st.el, t);
              if (!inferredElem) inferredElem = t.elem;
              else if (!sameLeanType(inferredElem, t.elem)) {
                return fail(st.el, `array spread element type ${leanTypeCode(t.elem)} does not match ${leanTypeCode(inferredElem)}`);
              }
              chunks.push(c);
            } else {
              const item = inferredElem ? coerceExpr({ code: c, type: t }, inferredElem, st.el, "array element") : { code: c, type: t };
              if (!inferredElem) inferredElem = item.type;
              else if (!sameLeanType(inferredElem, item.type)) {
                return fail(st.el, `array element type ${leanTypeCode(item.type)} does not match ${leanTypeCode(inferredElem)}`);
              }
              pending.push(item.code);
            }
          }
          flush();
          if (!inferredElem) return fail(expr, "cannot infer element type of empty array spread");
          const code = chunks.length === 0 ? "[]" : chunks.reduce((acc, ch) => `(${acc} ++ ${ch})`);
          return { code, type: listType(inferredElem) };
        });
      }
      const rawEls = expr.elements.map((el) => transExpr(el, env, elemExp, sctx));
      return bindExceptList(rawEls, env, (codes, types) => {
        const els = codes.map((c, i) =>
          elemExp ? coerceExpr({ code: c, type: types[i]! }, elemExp, expr.elements[i]!, "array element") : { code: c, type: types[i]! },
        );
        if (els.every((e) => sameLeanType(e.type, els[0]!.type))) {
          return { code: `[${els.map((e) => e.code).join(", ")}]`, type: listType(els[0]!.type) };
        }
        return {
          code: tupleExpr(els.map((e) => e.code)),
          type: tupleType(els.map((e) => e.type)),
        };
      });
    }
    if (ts.isElementAccessExpression(expr)) {
      // Check indexed loop substitution: xs[i] -> elemVar
      if (
        sctx.indexSub &&
        ts.isIdentifier(expr.expression) && expr.expression.text === sctx.indexSub.arrName &&
        ts.isIdentifier(expr.argumentExpression) && expr.argumentExpression.text === sctx.indexSub.idxName
      ) {
        return { code: sctx.indexSub.elemVar, type: sctx.indexSub.elemType };
      }
      const idxPathKey = immutableIndexPathKey(expr, sctx.mutVars, sctx.mutArrays);
      if (idxPathKey && sctx.narrowedProps?.has(idxPathKey)) {
        return sctx.narrowedProps.get(idxPathKey)!;
      }
      const objRaw = transExpr(expr.expression, env, undefined, sctx);
      return bindExcept(objRaw, env, (objCode, objType) => {
        recordPureNonPrimRead(expr, objType);
        if (expr.questionDotToken && isOptionType(objType)) {
          const inner = objType.elem;
          const v = freshVar("optVal", env);
          if (isProdType(inner)) {
            if (!ts.isNumericLiteral(expr.argumentExpression)) return fail(expr, "optional tuple indexing needs a numeric literal index like d?.[0]");
            const idx = Number(expr.argumentExpression.text);
            if (!Number.isInteger(idx) || idx < 0) return fail(expr, `tuple index must be a non-negative integer (got ${expr.argumentExpression.getText(sf)})`);
            const comps = flattenProd(inner)!;
            if (idx >= comps.length) return fail(expr, `index ${idx} is out of range for tuple type ${leanTypeCode(inner)}`);
            const elemType = comps[idx]!;
            const proj = tupleProj(v, idx, comps.length);
            if (isOptionType(elemType)) {
              return { code: `(Option.bind ${objCode} (fun (${v} : ${leanTypeCode(inner)}) => ${proj}))`, type: elemType };
            }
            return { code: `(Option.map (fun (${v} : ${leanTypeCode(inner)}) => ${proj}) ${objCode})`, type: optionType(elemType) };
          }
          if (isListType(inner)) {
            const idxRaw = transExpr(expr.argumentExpression, env, "Int", sctx);
            return bindExcept(idxRaw, env, (idxCode, idxType) => {
              if (idxType !== "Int") return fail(expr.argumentExpression, `list index must be a number (got ${leanTypeCode(idxType)})`);
              if (isOptionType(inner.elem)) {
                return {
                  code: `(Option.bind ${objCode} (fun (${v} : ${leanTypeCode(inner)}) => Option.join (tsListGet ${v} ${idxCode})))`,
                  type: inner.elem,
                };
              }
              return {
                code: `(Option.bind ${objCode} (fun (${v} : ${leanTypeCode(inner)}) => (tsListGet ${v} ${idxCode})))`,
                type: optionType(inner.elem),
              };
            });
          }
          if (inner === "String") {
            const idxRaw = transExpr(expr.argumentExpression, env, "Int", sctx);
            return bindExcept(idxRaw, env, (idxCode, idxType) => {
              if (idxType !== "Int") return fail(expr.argumentExpression, `string index must be a number (got ${leanTypeCode(idxType)})`);
              return {
                code: `(Option.bind ${objCode} (fun (${v} : String) => (tsStringGet ${v} ${idxCode})))`,
                type: optionType("String"),
              };
            });
          }
          if (isFunType(inner)) {
            const idxRaw = transExpr(expr.argumentExpression, env, inner.dom, sctx);
            return bindExcept(idxRaw, env, (idxCode, idxType) => {
              if (!sameLeanType(idxType, inner.dom)) return fail(expr.argumentExpression, `index must be ${leanTypeCode(inner.dom)} for this object type (got ${leanTypeCode(idxType)})`);
              if (isOptionType(inner.cod)) {
                return { code: `(Option.bind ${objCode} (fun (${v} : ${leanTypeCode(inner)}) => (${v} ${idxCode})))`, type: inner.cod };
              }
              return { code: `(Option.map (fun (${v} : ${leanTypeCode(inner)}) => (${v} ${idxCode})) ${objCode})`, type: optionType(inner.cod) };
            });
          }
          return fail(expr, `optional indexing '?.[]' is not supported on type ${leanTypeCode(objType)}`);
        }
        if (isProdType(objType)) {
          if (!ts.isNumericLiteral(expr.argumentExpression)) return fail(expr, "tuple indexing needs a numeric literal index like d[0]");
          const idx = Number(expr.argumentExpression.text);
          if (!Number.isInteger(idx) || idx < 0) return fail(expr, `tuple index must be a non-negative integer (got ${expr.argumentExpression.getText(sf)})`);
          const comps = flattenProd(objType)!;
          if (idx >= comps.length) return fail(expr, `index ${idx} is out of range for tuple type ${leanTypeCode(objType)}`);
          return { code: tupleProj(objCode, idx, comps.length), type: comps[idx]! };
        }
        if (isListType(objType)) {
          const idxRaw = transExpr(expr.argumentExpression, env, "Int", sctx);
          return bindExcept(idxRaw, env, (idxCode, idxType) => {
            if (isCharCodeType(idxType)) {
              const elem = objType.elem;
              const ccVar = freshVar("ccIdx", env);
              if (isOptionType(elem)) {
                return {
                  code: `(Option.bind ${idxCode} (fun (${ccVar} : Int) => (Option.join (tsListGet ${objCode} ${ccVar}))))`,
                  type: elem,
                };
              }
              return {
                code: `(Option.bind ${idxCode} (fun (${ccVar} : Int) => (tsListGet ${objCode} ${ccVar})))`,
                type: optionType(elem),
                undefOnly: true,
              };
            }
            if (idxType !== "Int") return fail(expr.argumentExpression, `list index must be a number (got ${leanTypeCode(idxType)})`);
            const elem = objType.elem;
            const isListOptUse = (p: ts.Node | undefined, child: ts.Node): boolean => {
              if (!p) return false;
              if (ts.isParenthesizedExpression(p)) return isListOptUse(p.parent, p);
              if (
                (ts.isPropertyAccessExpression(p) || ts.isElementAccessExpression(p)) &&
                p.expression === child &&
                p.questionDotToken !== undefined
              ) {
                return true;
              }
              if (ts.isBinaryExpression(p)) {
                const k = p.operatorToken.kind;
                if (k === ts.SyntaxKind.QuestionQuestionToken) return p.left === child;
                if (
                  k === ts.SyntaxKind.EqualsEqualsToken ||
                  k === ts.SyntaxKind.EqualsEqualsEqualsToken ||
                  k === ts.SyntaxKind.ExclamationEqualsToken ||
                  k === ts.SyntaxKind.ExclamationEqualsEqualsToken
                ) {
                  return (p.left === child && isNullOrUndefinedExpr(p.right)) || (p.right === child && isNullOrUndefinedExpr(p.left));
                }
              }
              if (ts.isCallExpression(p) && p.arguments.length === 1 && p.arguments[0] === child && ts.isIdentifier(p.expression)) {
                const res = resolveIdentInMod(currentMod, p.expression.text, p);
                if (res?.kind === "fn" && reachableRuntimePredFns.has(res.canon)) {
                  const pk = reachableRuntimePredFns.get(res.canon);
                  if (pk === "undefined" || pk === "nil") return true;
                }
              }
              return false;
            };
            const declListOptUse = (decl: ts.VariableDeclaration): boolean => {
              if (!ts.isIdentifier(decl.name)) return false;
              const vName = decl.name.text;
              const varStmt = decl.parent?.parent;
              const container = varStmt?.parent;
              if (!varStmt || !container || !("statements" in container)) return false;
              const stmts = (container as ts.Block | ts.CaseClause | ts.DefaultClause | ts.SourceFile).statements;
              const sIdx = stmts.indexOf(varStmt as ts.Statement);
              if (sIdx < 0) return false;
              let used = false;
              const walk = (n: ts.Node): void => {
                if (used) return;
                if (ts.isIdentifier(n) && n.text === vName && isListOptUse(n.parent, n)) {
                  used = true;
                  return;
                }
                ts.forEachChild(n, walk);
              };
              for (let i = sIdx + 1; i < stmts.length; i++) walk(stmts[i]!);
              return used;
            };
            const wantsOpt =
              expr.questionDotToken !== undefined ||
              (expected !== undefined && isOptionType(expected)) ||
              isListOptUse(expr.parent, expr) ||
              (expr.parent !== undefined && ts.isVariableDeclaration(expr.parent) && declListOptUse(expr.parent));
            if (wantsOpt) {
              if (isOptionType(elem)) {
                return { code: `(Option.join (tsListGet ${objCode} ${idxCode}))`, type: elem };
              }
              return { code: `(tsListGet ${objCode} ${idxCode})`, type: optionType(elem), undefOnly: true };
            }
            const dflt = defaultCode(elem);
            if (dflt === undefined) return fail(expr, `indexing a list of ${leanTypeCode(elem)} is not supported (no out-of-bounds default; JS gives undefined)`);
            return { code: `(tsListGetD ${objCode} ${idxCode} ${dflt})`, type: elem };
          });
        }
        if (objType === "String") {
          const idxRaw = transExpr(expr.argumentExpression, env, "Int", sctx);
          return bindExcept(idxRaw, env, (idxCode, idxType) => {
            if (idxType !== "Int") return fail(expr.argumentExpression, `string index must be a number (got ${leanTypeCode(idxType)})`);
            return { code: `(tsStringGet ${objCode} ${idxCode})`, type: optionType("String"), undefOnly: true };
          });
        }
        if (objType === "TsRegExpMatch") {
          const idxRaw = transExpr(expr.argumentExpression, env, "Int", sctx);
          return bindExcept(idxRaw, env, (idxCode, idxType) => {
            if (idxType !== "Int") return fail(expr.argumentExpression, `RegExpMatchArray index must be a number (got ${leanTypeCode(idxType)})`);
            return { code: `(Option.join (tsListGet ${objCode}.1 ${idxCode}))`, type: optionType("String"), undefOnly: true };
          });
        }
        if (isFunType(objType)) {
          const idxRaw = transExpr(expr.argumentExpression, env, objType.dom, sctx);
          return bindExcept(idxRaw, env, (idxCode, idxType) => {
            if (!sameLeanType(idxType, objType.dom)) return fail(expr.argumentExpression, `index must be ${leanTypeCode(objType.dom)} for this object type (got ${leanTypeCode(idxType)})`);
            // Sound Option-returning lookup on a finite static map (e.g. `const key = MAP[k]; if (key === undefined) ...`):
            // only allowed when the map is null-prototype OR the key is statically proto-free!
            if (objRaw.staticMap && objRaw.staticMap.entries && !isOptionType(objType.cod)) {
              const sm = objRaw.staticMap;
              const isOptUse = (p: ts.Node | undefined, child: ts.Node): boolean => {
                if (!p) return false;
                if (ts.isParenthesizedExpression(p)) return isOptUse(p.parent, p);
                if (ts.isBinaryExpression(p)) {
                  const k = p.operatorToken.kind;
                  if (k === ts.SyntaxKind.QuestionQuestionToken) return p.left === child;
                  if (
                    k === ts.SyntaxKind.EqualsEqualsToken ||
                    k === ts.SyntaxKind.EqualsEqualsEqualsToken ||
                    k === ts.SyntaxKind.ExclamationEqualsToken ||
                    k === ts.SyntaxKind.ExclamationEqualsEqualsToken
                  ) {
                    return (p.left === child && isNullOrUndefinedExpr(p.right)) || (p.right === child && isNullOrUndefinedExpr(p.left));
                  }
                }
                return false;
              };
              const declOptUse = (decl: ts.VariableDeclaration): boolean => {
                if (!ts.isIdentifier(decl.name)) return false;
                const vName = decl.name.text;
                const varStmt = decl.parent?.parent;
                const container = varStmt?.parent;
                if (!varStmt || !container || !("statements" in container)) return false;
                const stmts = (container as ts.Block | ts.CaseClause | ts.DefaultClause | ts.SourceFile).statements;
                const idx = stmts.indexOf(varStmt as ts.Statement);
                if (idx < 0) return false;
                let used = false;
                const walk = (n: ts.Node): void => {
                  if (used) return;
                  if (ts.isIdentifier(n) && n.text === vName && isOptUse(n.parent, n)) {
                    used = true;
                    return;
                  }
                  ts.forEachChild(n, walk);
                };
                for (let i = idx + 1; i < stmts.length; i++) walk(stmts[i]!);
                return used;
              };
              const wantsOptLookup =
                (expected !== undefined && isOptionType(expected)) ||
                isOptUse(expr.parent, expr) ||
                (expr.parent !== undefined && ts.isVariableDeclaration(expr.parent) && declOptUse(expr.parent));
              if (wantsOptLookup) {
                if (sm.keyType === "String" && !sm.nullProto && !isProtoFreeStringExpr(expr.argumentExpression, sctx.protoFreeStrings)) {
                  return fail(
                    expr,
                    "indexing a plain object literal with an unrestricted string key checks Object.prototype keys (e.g. \"toString\"); use Object.create(null) or a closed/proto-free key",
                  );
                }
                const smEntries = sm.entries!;
                const kv = freshVar("lkKey", env);
                let bodyCode = "none";
                for (let i = smEntries.length - 1; i >= 0; i--) {
                  const ent = smEntries[i]!;
                  bodyCode = `(if (decide (${kv} = ${ent.keyCode})) then (some ${ent.valCode}) else ${bodyCode})`;
                }
                return {
                  code: `(let ${kv} : ${sm.keyType} := ${idxCode}; ${bodyCode})`,
                  type: optionType(sm.valType ?? objType.cod),
                };
              }
            }
            return { code: `(${objCode} ${idxCode})`, type: objType.cod };
          });
        }
        if (isOpaqueType(objType) && objType.name === "any" && !expr.questionDotToken) {
          if (!sctx.canUseWorldState) {
            return fail(expr, `indexing a value of type TsOpaque_any requires world-state threading and is not supported inside async/exception/void/callback contexts`);
          }
          const idxRaw = transExpr(expr.argumentExpression, env, "String", sctx);
          return bindExcept(idxRaw, env, (idxCode, idxType) => {
            if (idxType !== "String") {
              return fail(expr.argumentExpression, `dynamic indexing on 'any' requires a string key (got ${leanTypeCode(idxType)})`);
            }
            markWorldUsed();
            const idxFn = requireAnyIdxParam();
            return {
              code: `(${idxFn} ${WORLD_VAR} ${objCode} ${idxCode})`,
              type: worldValType(opaqueType("any")),
            };
          });
        }
    if (objType && isRecordType(objType) && objRaw.staticRecord) {
      // Dynamic string key lookup on a uniform closed static object literal (e.g. `const MAP = { a: "1", b: "2" } as const; MAP[key]`).
      if (objType.fields.length > 0 && objType.fields.every((f) => sameLeanType(f.type, objType.fields[0]!.type))) {
        const idxRaw = transExpr(expr.argumentExpression, env, "String", sctx);
        return bindExcept(idxRaw, env, (idxCode, idxType) => {
          if (idxType !== "String") {
            return fail(expr.argumentExpression, `record dynamic index must be String (got ${leanTypeCode(idxType)})`);
          }
          const nullProto = Boolean(objRaw.staticRecord?.nullProto);
          if (!nullProto && !isProtoFreeStringExpr(expr.argumentExpression, sctx.protoFreeStrings)) {
            return fail(
              expr,
              "indexing a plain object record with an unrestricted string key checks Object.prototype keys (e.g. \"toString\"); use Object.create(null) or a closed/proto-free key",
            );
          }
          const valType = objType.fields[0]!.type;
          const kv = freshVar("recKey", env);
          const ownKeys = new Set(objType.fields.map((f) => f.name));
          const getStaticClosedKeySet = (keyNode: ts.Expression): ReadonlySet<string> | undefined => {
            let cur = keyNode;
            while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
            if (ts.isStringLiteral(cur) || ts.isNoSubstitutionTemplateLiteral(cur)) return new Set([cur.text]);
            if (ts.isIdentifier(cur) && !sctx.mutVars.has(cur.text)) return sctx.closedStringSets?.get(cur.text);
            return undefined;
          };
          const keySet = getStaticClosedKeySet(expr.argumentExpression);
          const keyGuaranteedInRecord =
            keySet !== undefined && keySet.size > 0 && [...keySet].every((k) => ownKeys.has(k));
          const wantsOpt =
            !keyGuaranteedInRecord ||
            (expected !== undefined && isOptionType(expected) && sameLeanType(expected.elem, valType));
          if (wantsOpt) {
            let bodyCode = "none";
            for (let i = objType.fields.length - 1; i >= 0; i--) {
              const f = objType.fields[i]!;
              const proj = tupleProj(objCode, i, objType.fields.length);
              bodyCode = `(if (decide (${kv} = ${JSON.stringify(f.name)})) then (some ${proj}) else ${bodyCode})`;
            }
            return { code: `(let ${kv} : String := ${idxCode}; ${bodyCode})`, type: optionType(valType), undefOnly: !isOptionType(valType) };
          }
          // Non-Option lookup ONLY when the key's closed literal union is a provable subset of `ownKeys`.
          const dfltFn = leanIdent(`tsRecIdxMissing_${typeKey(valType)}`);
          currentAbstracts?.set(dfltFn, {
            tsName: dfltFn,
            leanName: dfltFn,
            type: funType("String", valType),
          });
          let bodyCode = `(${dfltFn} ${kv})`;
          for (let i = objType.fields.length - 1; i >= 0; i--) {
            const f = objType.fields[i]!;
            const proj = tupleProj(objCode, i, objType.fields.length);
            bodyCode = `(if (decide (${kv} = ${JSON.stringify(f.name)})) then ${proj} else ${bodyCode})`;
          }
          return { code: `(let ${kv} : String := ${idxCode}; ${bodyCode})`, type: valType };
        });
      }
    }
    return fail(expr, `indexing a value of type ${leanTypeCode(objType)} is not supported`);
      });
    }
    if (ts.isPropertyAccessExpression(expr)) {
      // Active immutable property narrowing (e.g. after `if (!isObject(x.prop))` or `if (a.b?.c)`).
      const propPathKey = immutablePropPathKey(expr, sctx.mutVars);
      if (propPathKey && sctx.narrowedProps?.has(propPathKey)) {
        return sctx.narrowedProps.get(propPathKey)!;
      }
      // Enum member access: local/imported `enum` / `const enum` or `.d.ts` `declare enum`.
      if (ts.isIdentifier(expr.expression) && !expr.questionDotToken && !env.has(expr.expression.text)) {
        const enumName = expr.expression.text;
        const enumRes = resolveIdentInMod(currentMod, enumName, expr.expression);
        if (enumRes?.kind === "enum") {
          const mName = expr.name.text;
          if (enumRes.info.kind === "string") {
            const sv = enumRes.info.members.get(mName);
            if (sv === undefined) return fail(expr, `enum '${enumName}' has no member '${mName}'`);
            return { code: JSON.stringify(sv), type: "String" };
          }
          const nv = enumRes.info.members.get(mName);
          if (nv === undefined) return fail(expr, `enum '${enumName}' has no member '${mName}'`);
          return { code: nv < 0 ? `(- ${-nv})` : `${nv}`, type: "Int" };
        }
        let enumHit: { decl: ts.EnumDeclaration; env: ModuleTypeEnv } | undefined;
        const localE = currentMod.typeEnv.enums.get(enumName);
        if (localE && isDeclareEnumDecl(localE, currentMod.typeEnv)) {
          enumHit = { decl: localE, env: currentMod.typeEnv };
        } else {
          const impE = currentMod.typeEnv.importedFrom.get(enumName);
          if (impE) {
            const ext = typeLoader.loadModule(currentMod.typeEnv.dir, impE.spec);
            if (ext) {
              const hit = resolveCrossFileTypeDecl(ext, impE.exportedName, new Set());
              if (hit?.kind === "enum" && isDeclareEnumDecl(hit.node, hit.env)) {
                enumHit = { decl: hit.node, env: hit.env };
              }
            }
          }
        }
        if (enumHit) {
          const mv = resolveEnumMemberValue(enumHit.decl, expr.name.text);
          if (mv) {
            return mv.kind === "string"
              ? { code: JSON.stringify(mv.value), type: "String" }
              : { code: mv.value < 0 ? `(- ${-mv.value})` : `${mv.value}`, type: "Int" };
          }
        }
      }
      // Read-only static Map `.size` property access.
      if (!expr.questionDotToken && expr.name.text === "size") {
        const mapRecv = resolveJsMapRecv(expr.expression, env, sctx);
        if (mapRecv) {
          return { code: `(tsMapSize ${mapRecv.leanCode})`, type: "Int" };
        }
      }
      // Narrowed discriminated-union member access (e.g. `res.value` or `res.ok` inside `if (res.ok)`).
      if (ts.isIdentifier(expr.expression) && sctx.narrowedUnion?.has(expr.expression.text)) {
        const info = sctx.narrowedUnion.get(expr.expression.text)!;
        recordPureNonPrimRead(expr, info.unionType);
        const branch = info.unionType.branches[info.branchIdx]!;
        if (expr.name.text === info.unionType.tagField) {
          return { code: branch.tagCode, type: info.unionType.tagType };
        }
        const idx = branch.payload.fields.findIndex((f) => f.name === expr.name.text);
        if (idx === -1) {
          return fail(
            expr,
            `discriminated union branch '${info.unionType.tagField}=${branch.tagKey}' has no property '${expr.name.text}'`,
          );
        }
        return { code: tupleProj(info.payloadVar, idx, branch.payload.fields.length), type: branch.payload.fields[idx]!.type };
      }
      const recvRaw = transExpr(expr.expression, env, undefined, sctx);
      return bindExcept(recvRaw, env, (recvCode, recvType) => {
        recordPureNonPrimRead(expr, recvType);
        if (isTaggedUnionType(recvType)) {
          if (expr.name.text === recvType.tagField) {
            const len = recvType.branches.length;
            const arms = recvType.branches
              .map((b, i) => `| ${taggedUnionPat(i, len, "_")} => ${b.tagCode}`)
              .join(" ");
            return { code: `(match ${recvCode} with ${arms})`, type: recvType.tagType };
          }
          return fail(
            expr,
            `cannot access '.${expr.name.text}' on discriminated union without narrowing on '.${recvType.tagField}' first`,
          );
        }
        if (recvType === "TsError") {
          if (expr.name.text === "name") return { code: `(${recvCode}.2.1)`, type: "String" };
          if (expr.name.text === "message") return { code: `(${recvCode}.2.2)`, type: "String" };
          return fail(expr, `Error property '.${expr.name.text}' is not modelled in the Lean subset (supported: .name, .message)`);
        }
        if (recvType === "TsRegExpMatch") {
          if (expr.name.text === "index") return { code: `(${recvCode}.2.1)`, type: optionType("Int") };
          if (expr.name.text === "input") return { code: `(${recvCode}.2.2)`, type: optionType("String") };
          if (expr.name.text === "length") return { code: `(${recvCode}.1.length : Int)`, type: "Int" };
          return fail(expr, `RegExpMatchArray property '.${expr.name.text}' is not modelled in the Lean subset (supported: .index, .input, .length, [i])`);
        }
        if (expr.questionDotToken && (isOptionType(recvType) || isNullishType(recvType))) {
          const inner = recvType.elem;
          const v = freshVar("optVal", env);
          const wrapOpt = (noneCode: string, someExpr: string): string =>
            isNullishType(recvType)
              ? `(match ${recvCode} with | TsNullish.val ${v} => ${someExpr} | TsNullish.nullVal => ${noneCode} | TsNullish.undefVal => ${noneCode})`
              : `(Option.elim ${recvCode} ${noneCode} (fun (${v} : ${leanTypeCode(inner)}) => ${someExpr}))`;
          if (expr.name.text === "length" && (inner === "String" || isListType(inner))) {
            return {
              code: isNullishType(recvType)
                ? wrapOpt("none", `some (${v}.length : Int)`)
                : `(Option.map (fun (${v} : ${leanTypeCode(inner)}) => (${v}.length : Int)) ${recvCode})`,
              type: optionType("Int"),
              undefOnly: true,
            };
          }
          if (isRecordType(inner)) {
            const idx = inner.fields.findIndex((f) => f.name === expr.name.text);
            if (idx === -1) return fail(expr, `record has no property '${expr.name.text}' (available: ${inner.fields.map((f) => f.name).join(", ")})`);
            const f = inner.fields[idx]!;
            const fieldType = f.type;
            const proj = tupleProj(v, idx, inner.fields.length);
            if (isNullishType(fieldType)) {
              return { code: wrapOpt("TsNullish.undefVal", proj), type: fieldType };
            }
            if (isOptionType(fieldType)) {
              return {
                code: isNullishType(recvType)
                  ? wrapOpt("none", proj)
                  : `(Option.bind ${recvCode} (fun (${v} : ${leanTypeCode(inner)}) => ${proj}))`,
                type: fieldType,
                ...(f.nullability === "undef" ? { undefOnly: true } : {}),
              };
            }
            return {
              code: isNullishType(recvType)
                ? wrapOpt("none", `some ${proj}`)
                : `(Option.map (fun (${v} : ${leanTypeCode(inner)}) => ${proj}) ${recvCode})`,
              type: optionType(fieldType),
              undefOnly: true,
            };
          }
          if (isOpaqueType(inner) && inner.name !== "any" && inner.name !== "unknown") {
            const tpConstraint = typeParamConstraints.get(inner.name);
            const astInfo = opaqueTypeAst.get(inner.name);
            const directProp = tpConstraint
              ? resolveIndexedPropertyTypeNode(tpConstraint.node, expr.name.text, tpConstraint.env, new Set())
              : astInfo
                ? resolveIndexedPropertyTypeNode(astInfo.node, expr.name.text, astInfo.env, new Set())
                : resolveIndexedPropertyTypeNode(
                    ts.factory.createTypeReferenceNode(inner.name),
                    expr.name.text,
                    currentMod.typeEnv,
                    new Set(),
                  );
            if (directProp) {
              try {
                const propTypeRaw = annotationType(
                  directProp.node,
                  `property '.${expr.name.text}' on ${inner.name}`,
                  expr,
                  new Set(),
                  directProp.env,
                );
                const propElemCheck = propTypeRaw && isOptionType(propTypeRaw) ? propTypeRaw.elem : propTypeRaw;
                if (
                  propTypeRaw &&
                  propTypeRaw !== "TsErr" &&
                  !(
                    propElemCheck &&
                    isOpaqueType(propElemCheck) &&
                    (propElemCheck.name === "any" ||
                      propElemCheck.name === "unknown" ||
                      propElemCheck.name.startsWith("TParam_"))
                  ) &&
                  !(isOptionType(propTypeRaw) && !isUndefOnlyTypeNode(directProp.node)) &&
                  !isNullishType(propTypeRaw) &&
                  !isNullishLitType(propTypeRaw) &&
                  !isFunType(propTypeRaw) &&
                  !isAsyncType(propTypeRaw) &&
                  !isExceptType(propTypeRaw) &&
                  !isTryExceptType(propTypeRaw) &&
                  !isOutcomeType(propTypeRaw) &&
                  !isNeverType(propTypeRaw) &&
                  !isWorldValType(propTypeRaw) &&
                  !isWorldExceptType(propTypeRaw) &&
                  !typeContainsFun(propTypeRaw)
                ) {
                  const propType =
                    directProp.optional && !isOptionType(propTypeRaw) ? optionType(propTypeRaw) : propTypeRaw;
                  const fnName = requireOpaquePropParam(inner.name, expr.name.text, propType);
                  if (isOptionType(propType)) {
                    return {
                      code: `(Option.bind ${recvCode} (fun (${v} : ${leanTypeCode(inner)}) => (${fnName} ${v})))`,
                      type: propType,
                      undefOnly: true,
                    };
                  }
                  return {
                    code: `(Option.map (fun (${v} : ${leanTypeCode(inner)}) => (${fnName} ${v})) ${recvCode})`,
                    type: optionType(propType),
                    undefOnly: true,
                  };
                }
              } catch {
                // Fall through to unsupported optional chaining error.
              }
            }
          }
          return fail(expr, `optional chaining '.?.${expr.name.text}' is not supported on type ${leanTypeCode(recvType)}`);
        }
        if (expr.name.text === "size" && !expr.questionDotToken && isJsSetType(recvType)) {
          return { code: `(tsSetSize ${recvCode})`, type: "Int" };
        }
        if (expr.name.text === "length" && isJsSetType(recvType)) {
          return fail(expr, `Set does not have a '.length' property (use '.size')`);
        }
        if (expr.name.text === "length" && (recvType === "String" || isListType(recvType))) {
          return { code: `(${recvCode}.length : Int)`, type: "Int" };
        }
        if (isRecordType(recvType)) {
          const idx = recvType.fields.findIndex((f) => f.name === expr.name.text);
          if (idx === -1) return fail(expr, `record has no property '${expr.name.text}' (available: ${recvType.fields.map((f) => f.name).join(", ")})`);
          const f = recvType.fields[idx]!;
          return {
            code: tupleProj(recvCode, idx, recvType.fields.length),
            type: f.type,
            ...(f.nullability === "undef" ? { undefOnly: true } : {}),
            ...(f.nullability === "null" ? { nullOnly: true } : {}),
          };
        }
        if (isFunType(recvType) && recvType.dom === "String" && !expr.questionDotToken) {
          const keyName = expr.name.text;
          if (OBJECT_PROTO_KEYS.has(keyName) && !recvRaw.staticMap?.nullProto) {
            return fail(expr, `accessing Object.prototype property '.${keyName}' on Record<string, ...> is not supported`);
          }
          return { code: `(${recvCode} ${JSON.stringify(keyName)})`, type: recvType.cod };
        }
        if (isOpaqueType(recvType) && !expr.questionDotToken) {
          // Sound abstract property access on a declared interface/class that fell back to opaque
          // (e.g. `MessageHandler.isEventHandler`, `TcpSocket.netSocket`, `RuleContext.options`, or constrained `TParam_T`).
          const tpConstraint = typeParamConstraints.get(recvType.name);
          const astInfo = opaqueTypeAst.get(recvType.name);
          const directProp = tpConstraint
            ? resolveIndexedPropertyTypeNode(tpConstraint.node, expr.name.text, tpConstraint.env, new Set())
            : astInfo
              ? resolveIndexedPropertyTypeNode(astInfo.node, expr.name.text, astInfo.env, new Set())
              : resolveIndexedPropertyTypeNode(
                  ts.factory.createTypeReferenceNode(recvType.name),
                  expr.name.text,
                  currentMod.typeEnv,
                  new Set(),
                );
          if (directProp) {
            try {
              const propTypeRaw = annotationType(directProp.node, `property '.${expr.name.text}' on ${recvType.name}`, expr, new Set(), directProp.env);
              if (propTypeRaw) {
                const propType = directProp.optional && !isOptionType(propTypeRaw) && propTypeRaw !== "TsErr"
                  ? optionType(propTypeRaw)
                  : propTypeRaw;
                const fnName = requireOpaquePropParam(recvType.name, expr.name.text, propType);
                return { code: `(${fnName} ${recvCode})`, type: propType };
              }
            } catch {
              // Fall through to standard unsupported property error.
            }
          }
        }
        return fail(expr, `property '.${expr.name.text}' is not supported on type ${leanTypeCode(recvType)}`);
      });
    }
    return fail(expr, "unsupported expression in reproof subset");
  };

  const transObjectLiteral = (
    expr: ts.ObjectLiteralExpression,
    env: Map<string, LeanType>,
    expected: LeanType | undefined,
    sctx: StmtCtx,
    nullProto: boolean,
  ): TypedExpr => {
    const expUnwrapped = expected && isExceptType(expected) ? expected.elem : expected;
    const taggedExp = expUnwrapped && isOptionType(expUnwrapped) && isTaggedUnionType(expUnwrapped.elem)
      ? expUnwrapped.elem
      : expUnwrapped && isTaggedUnionType(expUnwrapped)
      ? expUnwrapped
      : undefined;
    if (taggedExp) {
      // Discriminated union literal construction, e.g. `{ ok: true, value: load(key) }`
      let tagKey: string | undefined;
      const propEntries: { name: string; node: ts.Node; rawExpr?: ts.Expression; isTag: boolean }[] = [];
      for (const prop of expr.properties) {
        if (ts.isSpreadAssignment(prop)) {
          return fail(prop, "spread properties inside discriminated union literals are not supported");
        } else if (ts.isShorthandPropertyAssignment(prop)) {
          const fname = prop.name.text;
          if (fname === taggedExp.tagField) {
            return fail(prop, `discriminant field '${taggedExp.tagField}' must be a literal value`);
          }
          propEntries.push({ name: fname, node: prop, rawExpr: prop.name, isTag: false });
        } else if (ts.isPropertyAssignment(prop)) {
          const fname = ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name)
            ? prop.name.text
            : fail(prop.name, "record property names must be identifiers or string literals");
          if (fname === taggedExp.tagField) {
            tagKey = resolveTaggedLiteralKey(prop.initializer, taggedExp.tagType, env);
            if (tagKey === undefined) {
              return fail(prop, `discriminant field '${taggedExp.tagField}' must be a literal ${taggedExp.tagType}`);
            }
            propEntries.push({ name: fname, node: prop, isTag: true });
          } else {
            propEntries.push({ name: fname, node: prop, rawExpr: prop.initializer, isTag: false });
          }
        } else {
          return fail(prop, "discriminated union literals support only 'key: value' and shorthand '{ key }'");
        }
      }
      if (tagKey === undefined) {
        return fail(expr, `discriminated union literal is missing tag field '${taggedExp.tagField}'`);
      }
      const branchIdx = taggedExp.branches.findIndex((b) => b.tagKey === tagKey);
      if (branchIdx === -1) {
        return fail(expr, `unknown discriminant tag '${taggedExp.tagField}: ${tagKey}'`);
      }
      const branch = taggedExp.branches[branchIdx]!;
      const branchFieldMap = new Map<string, LeanType>();
      for (const f of branch.payload.fields) branchFieldMap.set(f.name, f.type);
      const nonTagEntries = propEntries.filter((e) => !e.isTag);
      const evaluated = nonTagEntries.map((pe) => {
        const expF = branchFieldMap.get(pe.name);
        if (!expF) return fail(pe.node, `unexpected property '${pe.name}' for branch '${taggedExp.tagField}=${tagKey}'`);
        return transExpr(pe.rawExpr!, env, expF, sctx);
      });
      return bindExceptList(evaluated, env, (codes, types) => {
        const fieldVals = new Map<string, TypedExpr>();
        for (let i = 0; i < nonTagEntries.length; i++) {
          const pe = nonTagEntries[i]!;
          const expF = branchFieldMap.get(pe.name)!;
          fieldVals.set(pe.name, coerceExpr({ code: codes[i]!, type: types[i]! }, expF, pe.node, `record field '${pe.name}'`));
        }
        for (const f of branch.payload.fields) {
          if (!fieldVals.has(f.name)) {
            if (isOptionType(f.type)) fieldVals.set(f.name, { code: "none", type: f.type });
            else if (f.type === "TsErr") fieldVals.set(f.name, { code: "TsErr.undef", type: "TsErr" });
            else return fail(expr, `missing required property '${f.name}' for branch '${taggedExp.tagField}=${tagKey}'`);
          }
        }
        const payloadCode = branch.payload.fields.length === 0
          ? "()"
          : tupleExpr(branch.payload.fields.map((f) => fieldVals.get(f.name)!.code));
        return {
          code: taggedUnionInj(branchIdx, taggedExp.branches.length, payloadCode),
          type: taggedExp,
        };
      });
    }
    if (expr.properties.length === 0) {
      const recExp = expUnwrapped && isOptionType(expUnwrapped) && isRecordType(expUnwrapped.elem) ? expUnwrapped.elem : expUnwrapped;
      if (
        recExp &&
        isRecordType(recExp) &&
        recExp.fields.every((f) => isNullishType(f.type) || f.type === "TsErr" || (isOptionType(f.type) && f.nullability !== "null"))
      ) {
        return {
          code: tupleExpr(
            recExp.fields.map((f) => (f.type === "TsErr" ? "TsErr.undef" : isNullishType(f.type) ? "TsNullish.undefVal" : "none")),
          ),
          type: recExp,
          staticRecord: { ownKeys: new Set(), nullProto },
        };
      }
      const emptyFunExp = expUnwrapped && isOptionType(expUnwrapped) && isFunType(expUnwrapped.elem)
        ? expUnwrapped.elem
        : expUnwrapped && isFunType(expUnwrapped)
          ? expUnwrapped
          : undefined;
      if (emptyFunExp && (emptyFunExp.dom === "String" || emptyFunExp.dom === "Int")) {
        const dflt = isOptionType(emptyFunExp.cod) ? "none" : defaultCode(emptyFunExp.cod);
        if (dflt === undefined) return fail(expr, `object literal values of type ${leanTypeCode(emptyFunExp.cod)} are not supported (no out-of-bounds default)`);
        return {
          code: `(fun (_ : ${emptyFunExp.dom}) => ${dflt})`,
          type: emptyFunExp,
          staticMap: { keyType: emptyFunExp.dom, keyCodes: [], rawKeys: new Set(), nullProto },
        };
      }
      return fail(expr, "empty object literals are not supported");
    }
    const recExpected = expUnwrapped && isOptionType(expUnwrapped) && isRecordType(expUnwrapped.elem) ? expUnwrapped.elem : expUnwrapped;
    const funMapExpected = expUnwrapped && isOptionType(expUnwrapped) && isFunType(expUnwrapped.elem)
      ? expUnwrapped.elem
      : expUnwrapped && isFunType(expUnwrapped)
        ? expUnwrapped
        : undefined;
    // Decide between finite-map object literal ({ 1: "st", 2: "nd" } or Record<K, V>) and structural record ({ a: 1, b: "x" }).
    const expectFunMap = funMapExpected !== undefined && (funMapExpected.dom === "String" || funMapExpected.dom === "Int");
    const allNumericOrStringKeys = expr.properties.every(
      (p) =>
        (ts.isPropertyAssignment(p) &&
          (ts.isNumericLiteral(p.name) || ts.isStringLiteral(p.name) || (expectFunMap && ts.isIdentifier(p.name)))) ||
        (expectFunMap && ts.isShorthandPropertyAssignment(p)) ||
        (expectFunMap && ts.isSpreadAssignment(p)),
    );
    if ((expectFunMap || allNumericOrStringKeys) && !(recExpected && isRecordType(recExpected))) {
      if (!allNumericOrStringKeys) return fail(expr, "Record/lookup object literal only supports literal, identifier, shorthand, or static-map spread assignments");
      let keyType: "Int" | "String" | undefined = expectFunMap ? (funMapExpected!.dom as "Int" | "String") : undefined;
      const valExp = expectFunMap ? (isOptionType(funMapExpected!.cod) ? funMapExpected!.cod.elem : funMapExpected!.cod) : undefined;
      const boxToUnknown = Boolean(valExp && isOpaqueType(valExp) && valExp.name === "unknown");
      type MapStep =
        | { kind: "prop"; keyCode: string; rawKey: string; prop: ts.Node; valExpr: TypedExpr; isProtoFreeStringLit: boolean }
        | { kind: "spread"; prop: ts.SpreadAssignment; spExpr: TypedExpr };
      const mapSteps: MapStep[] = [];
      for (const prop of expr.properties) {
        if (ts.isSpreadAssignment(prop)) {
          const spExpr = transExpr(prop.expression, env, undefined, sctx);
          mapSteps.push({ kind: "spread", prop, spExpr });
          continue;
        }
        let keyCode: string;
        let rawKey: string;
        let kt: "Int" | "String";
        let initNode: ts.Expression;
        let keyNode: ts.Node;
        if (ts.isShorthandPropertyAssignment(prop)) {
          kt = "String";
          rawKey = prop.name.text;
          keyCode = JSON.stringify(rawKey);
          initNode = prop.name;
          keyNode = prop.name;
        } else {
          const pa = prop as ts.PropertyAssignment;
          const nameNode = pa.name;
          keyNode = nameNode;
          initNode = pa.initializer;
          if (ts.isNumericLiteral(nameNode)) {
            const kv = Number(nameNode.text);
            if (!Number.isInteger(kv)) return fail(nameNode, "object numeric keys must be integers");
            kt = "Int";
            keyCode = `${kv}`;
            rawKey = `${kv}`;
          } else if (ts.isStringLiteral(nameNode)) {
            kt = "String";
            keyCode = JSON.stringify(nameNode.text);
            rawKey = nameNode.text;
          } else {
            kt = "String";
            rawKey = (nameNode as ts.Identifier).text;
            keyCode = JSON.stringify(rawKey);
          }
        }
        if (rawKey === "__proto__") {
          return fail(keyNode, "'__proto__' property in an object literal mutates prototype rather than defining an own key and is not supported");
        }
        if (keyType === undefined) keyType = kt;
        else if (keyType !== kt) return fail(prop, "object keys must match the expected key type (all numeric or all strings)");
        const v = transExpr(initNode, env, boxToUnknown ? undefined : valExp, sctx);
        const isProtoFreeStringLit =
          ts.isPropertyAssignment(prop) &&
          ts.isStringLiteral(prop.initializer) &&
          !OBJECT_PROTO_KEYS.has(prop.initializer.text);
        mapSteps.push({ kind: "prop", keyCode, rawKey, prop, valExpr: v, isProtoFreeStringLit });
      }
      const unifyClosedRecordTypes = (recs: readonly RecordLeanType[]): RecordLeanType | undefined => {
        const allFieldNames = new Set<string>();
        for (const r of recs) {
          for (const f of r.fields) allFieldNames.add(f.name);
        }
        const sortedNames = [...allFieldNames].sort();
        const unifiedFields: RecordField[] = [];
        for (const fname of sortedNames) {
          const presentTypes: LeanType[] = [];
          for (const r of recs) {
            const f = r.fields.find((ff) => ff.name === fname);
            if (f) presentTypes.push(f.type);
          }
          const omittedInSome = presentTypes.length < recs.length;
          if (presentTypes.every((t) => isRecordType(t) && !isOpenRecordType(t))) {
            const sub = unifyClosedRecordTypes(presentTypes as RecordLeanType[]);
            if (!sub) return undefined;
            unifiedFields.push({ name: fname, type: omittedInSome ? optionType(sub) : sub });
            continue;
          }
          const anyOpt = omittedInSome || presentTypes.some((t) => isOptionType(t));
          const baseTypes = presentTypes.map((t) => (isOptionType(t) ? t.elem : t));
          if (
            baseTypes.some(
              (b) =>
                isOptionType(b) ||
                isNullishType(b) ||
                b === "TsErr" ||
                (isOpaqueType(b) && (b.name === "any" || b.name === "unknown")),
            )
          ) {
            return undefined;
          }
          const base = baseTypes[0]!;
          if (!baseTypes.every((b) => sameLeanType(b, base))) return undefined;
          unifiedFields.push({ name: fname, type: anyOpt ? optionType(base) : base });
        }
        return recordType(unifiedFields);
      };
      const liftClosedRecordExpr = (
        code: string,
        fromRec: RecordLeanType,
        toRec: RecordLeanType,
      ): string => {
        if (sameLeanType(fromRec, toRec)) return code;
        if (fromRec.fields.length === 0) {
          return tupleExpr(toRec.fields.map(() => "none"));
        }
        const tmp = freshVar("recMapVal", env);
        const parts = toRec.fields.map((tf) => {
          const sfIdx = fromRec.fields.findIndex((f) => f.name === tf.name);
          if (sfIdx === -1) return "none";
          const proj = tupleProj(tmp, sfIdx, fromRec.fields.length);
          const sf = fromRec.fields[sfIdx]!;
          if (sameLeanType(sf.type, tf.type)) return proj;
          if (isOptionType(tf.type) && sameLeanType(sf.type, tf.type.elem)) return `(some ${proj})`;
          if (isRecordType(sf.type) && isRecordType(tf.type)) {
            return liftClosedRecordExpr(proj, sf.type, tf.type);
          }
          if (isOptionType(tf.type) && isRecordType(sf.type) && isRecordType(tf.type.elem)) {
            return `(some ${liftClosedRecordExpr(proj, sf.type, tf.type.elem)})`;
          }
          return fail(expr, `internal error lifting finite-map record field '${tf.name}'`);
        });
        return `(let ${tmp} : ${leanTypeCode(fromRec)} := ${code}; ${tupleExpr(parts)})`;
      };
      return bindExceptList(
        mapSteps.map((s) => (s.kind === "prop" ? s.valExpr : s.spExpr)),
        env,
        (codes, types) => {
          const rawEntries: { keyCode: string; rawKey: string; valCode: string; valType: LeanType; node: ts.Node }[] = [];
          let valType: LeanType | undefined = boxToUnknown ? opaqueType("unknown") : undefined;
          let allValuesProtoFree = true;
          const pushValueEntry = (keyCode: string, rawKey: string, c: string, t: LeanType, node: ts.Node, protoFreeVal: boolean): void => {
            if (!protoFreeVal) allValuesProtoFree = false;
            if (boxToUnknown) {
              if (isOpaqueType(t) && t.name === "unknown") {
                rawEntries.push({ keyCode, rawKey, valCode: c, valType: t, node });
              } else {
                if (!canBoxToUnknown(t)) {
                  fail(
                    node,
                    `cannot box value of type ${leanTypeCode(t)} into Record<string, unknown> (nullable Option, TsErr, Except, TsWorld, TsAsync, and any values are rejected for soundness)`,
                  );
                }
                const boxFn = requireBoxUnknownParam(t);
                rawEntries.push({ keyCode, rawKey, valCode: `(${boxFn} ${c})`, valType: opaqueType("unknown"), node });
              }
            } else {
              rawEntries.push({ keyCode, rawKey, valCode: c, valType: t, node });
            }
          };
          for (let i = 0; i < mapSteps.length; i++) {
            const st = mapSteps[i]!;
            const c = codes[i]!;
            const t = types[i]!;
            if (st.kind === "prop") {
              pushValueEntry(st.keyCode, st.rawKey, c, t, st.prop, st.isProtoFreeStringLit);
            } else {
              const sm = st.spExpr.staticMap;
              if (sm && sm.entries && sm.valType) {
                if (keyType === undefined) keyType = sm.keyType;
                else if (keyType !== sm.keyType) {
                  return fail(st.prop, "spread Record key type must match target Record key type");
                }
                for (const ent of sm.entries) {
                  const rawK = sm.keyType === "String" ? JSON.parse(ent.keyCode) as string : ent.keyCode;
                  pushValueEntry(ent.keyCode, rawK, ent.valCode, sm.valType, st.prop, Boolean(sm.allValuesProtoFree));
                }
              } else if (isRecordType(t) && !isOpenRecordType(t) && (keyType === undefined || keyType === "String")) {
                keyType = "String";
                const len = t.fields.length;
                for (let j = 0; j < len; j++) {
                  const f = t.fields[j]!;
                  pushValueEntry(JSON.stringify(f.name), f.name, tupleProj(c, j, len), f.type, st.prop, false);
                }
              } else {
                return fail(st.prop, `Record/lookup object spread requires a static Record/map or closed record value (got ${leanTypeCode(t)})`);
              }
            }
          }
          if (!boxToUnknown && rawEntries.length > 0) {
            const firstType = rawEntries[0]!.valType;
            const mismatch = rawEntries.find((e) => !sameLeanType(e.valType, firstType));
            if (!mismatch) {
              valType = firstType;
            } else if (rawEntries.every((e) => isRecordType(e.valType) && !isOpenRecordType(e.valType))) {
              const unified = unifyClosedRecordTypes(rawEntries.map((e) => e.valType as RecordLeanType));
              if (!unified) return fail(mismatch.node, "finite-map object literal values must all have the same type");
              valType = unified;
              for (const ent of rawEntries) {
                ent.valCode = liftClosedRecordExpr(ent.valCode, ent.valType as RecordLeanType, unified);
                ent.valType = unified;
              }
            } else {
              fail(mismatch.node, "finite-map object literal values must all have the same type");
            }
          }
          // Deduplicate keys with JS last-write-wins semantics while preserving first-seen key order.
          const dedupOrder: string[] = [];
          const dedupByKey = new Map<string, { keyCode: string; rawKey: string; valCode: string }>();
          for (const ent of rawEntries) {
            if (!dedupByKey.has(ent.rawKey)) dedupOrder.push(ent.rawKey);
            dedupByKey.set(ent.rawKey, ent);
          }
          const entries = dedupOrder.map((k) => dedupByKey.get(k)!);
          const vt = valType ?? (expectFunMap ? (isOptionType(funMapExpected!.cod) ? funMapExpected!.cod.elem : funMapExpected!.cod) : undefined);
          if (!vt || !keyType) return fail(expr, "empty spread Record/lookup object literal has unknown value type");
          const wrapOption = expectFunMap && isOptionType(funMapExpected!.cod);
          const dflt = wrapOption ? "none" : defaultCode(vt);
          if (dflt === undefined) return fail(expr, `object literal values of type ${leanTypeCode(vt)} are not supported (no out-of-bounds default)`);
          const kvName = freshVar("objKey", env);
          let code = dflt;
          for (let i = entries.length - 1; i >= 0; i--) {
            const vCode = wrapOption ? `(some ${entries[i]!.valCode})` : entries[i]!.valCode;
            code = `(if (decide (${kvName} = ${entries[i]!.keyCode})) then ${vCode} else ${code})`;
          }
          const codType = wrapOption ? optionType(vt) : vt;
          const keyCodes = entries.map((e) => e.keyCode);
          const rawKeys = new Set(entries.map((e) => e.rawKey));
          return {
            code: `(fun (${kvName} : ${keyType}) => ${code})`,
            type: funType(keyType, codType),
            staticMap: {
              keyType,
              keyCodes,
              rawKeys,
              nullProto,
              entries: entries.map((e) => ({ keyCode: e.keyCode, valCode: e.valCode })),
              valType: vt,
              allValuesProtoFree: vt === "String" && allValuesProtoFree,
            },
          };
        },
      );
    }

    // Structural record literal (supports shorthand `{ a }`, spread `{ ...base, a: 2 }`,
    // optional field defaulting, and throwing property expressions in source order).
    const expectedFieldMap = new Map<string, LeanType>();
    if (recExpected && isRecordType(recExpected)) {
      for (const f of recExpected.fields) expectedFieldMap.set(f.name, f.type);
    }
    type RecPropStep =
      | { kind: "spread"; prop: ts.SpreadAssignment; expr: TypedExpr }
      | { kind: "field"; prop: ts.Node; name: string; expF?: LeanType; expr: TypedExpr };
    const steps: RecPropStep[] = [];
    for (const prop of expr.properties) {
      if (ts.isSpreadAssignment(prop)) {
        const spExpr = transExpr(prop.expression, env, undefined, sctx);
        const spInner = isWorldExceptType(spExpr.type)
          ? (spExpr.type.snd as ExceptLeanType).elem
          : isWorldValType(spExpr.type)
          ? spExpr.type.snd
          : isExceptType(spExpr.type)
          ? spExpr.type.elem
          : spExpr.type;
        recordPureNonPrimRead(prop, spInner);
        steps.push({ kind: "spread", prop, expr: spExpr });
      } else if (ts.isShorthandPropertyAssignment(prop)) {
        const fname = prop.name.text;
        const expF = expectedFieldMap.get(fname);
        steps.push({ kind: "field", prop, name: fname, expF, expr: transExpr(prop.name, env, expF, sctx) });
      } else if (ts.isPropertyAssignment(prop)) {
        const fname = ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name)
          ? prop.name.text
          : fail(prop.name, "record property names must be identifiers or string literals");
        if (fname === "__proto__") {
          return fail(prop.name, "'__proto__' property in an object literal mutates prototype rather than defining an own key and is not supported");
        }
        const expF = expectedFieldMap.get(fname);
        steps.push({ kind: "field", prop, name: fname, expF, expr: transExpr(prop.initializer, env, expF, sctx) });
      } else {
        return fail(prop, "record literals support only 'key: value', shorthand '{ key }', and '{ ...spread }'");
      }
    }
    return bindExceptList(
      steps.map((s) => s.expr),
      env,
      (codes, types) => {
        const fieldMap = new Map<string, TypedExpr>();
        let closedStaticRecord = true;
        const ownKeys = new Set<string>();
        for (let i = 0; i < steps.length; i++) {
          const st = steps[i]!;
          const c = codes[i]!;
          const t = types[i]!;
          if (st.kind === "spread") {
            if (!isRecordType(t) || isOpenRecordType(t)) return fail(st.prop, `object spread requires a closed record value (got ${leanTypeCode(t)})`);
            if (st.expr.staticRecord) {
              for (const k of st.expr.staticRecord.ownKeys) ownKeys.add(k);
            } else {
              closedStaticRecord = false;
            }
            const len = t.fields.length;
            for (let j = 0; j < len; j++) {
              const f = t.fields[j]!;
              if (
                fieldMap.has(f.name) &&
                (isOptionType(f.type) || isNullishType(f.type)) &&
                !(st.expr.staticRecord?.ownKeys.has(f.name))
              ) {
                return fail(
                  st.prop,
                  `cannot spread optional record field '${f.name}' over an existing property of the same name (omitted keys preserve the earlier property in JS whereas explicit undefined overwrites it)`,
                );
              }
              fieldMap.set(f.name, {
                code: tupleProj(c, j, len),
                type: f.type,
                ...(f.nullability === "undef" ? { undefOnly: true } : {}),
                ...(f.nullability === "null" ? { nullOnly: true } : {}),
              });
            }
          } else {
            const vRaw: TypedExpr = {
              code: c,
              type: t,
              ...(st.expr.undefOnly ? { undefOnly: true } : {}),
              ...(st.expr.nullOnly ? { nullOnly: true } : {}),
            };
            const v = st.expF ? coerceExpr(vRaw, st.expF, st.prop, `record field '${st.name}'`, Boolean(sctx.allowWidthProj)) : vRaw;
            fieldMap.set(st.name, v);
            ownKeys.add(st.name);
          }
        }
        const expectedFieldMeta = new Map<string, RecordField>();
        if (recExpected && isRecordType(recExpected)) {
          for (const f of recExpected.fields) {
            expectedFieldMeta.set(f.name, f);
            if (!fieldMap.has(f.name)) {
              if (isNullishType(f.type)) fieldMap.set(f.name, { code: "TsNullish.undefVal", type: f.type });
              else if (isOptionType(f.type) && f.nullability !== "null") {
                fieldMap.set(f.name, { code: "none", type: f.type, undefOnly: true });
              } else if (f.type === "TsErr") fieldMap.set(f.name, { code: "TsErr.undef", type: "TsErr" });
            }
          }
        }
        const sortedNames = [...fieldMap.keys()].sort();
        const fields: RecordField[] = sortedNames.map((name) => {
          const fv = fieldMap.get(name)!;
          const expMeta = expectedFieldMeta.get(name);
          const nullability =
            expMeta?.nullability ??
            (isOptionType(fv.type) ? (fv.undefOnly && !fv.nullOnly ? "undef" : fv.nullOnly && !fv.undefOnly ? "null" : undefined) : undefined);
          return { name, type: fv.type, ...(nullability ? { nullability } : {}) };
        });
        const fieldCodes = sortedNames.map((name) => fieldMap.get(name)!.code);
        return {
          code: tupleExpr(fieldCodes),
          type: recordType(fields),
          staticRecord: closedStaticRecord ? { ownKeys, nullProto } : undefined,
        };
      },
    );
  };

  const literalIntValue = (node: ts.Expression): number | undefined => {
    if (ts.isNumericLiteral(node)) {
      const v = Number(node.text);
      return Number.isInteger(v) ? v : undefined;
    }
    if (ts.isParenthesizedExpression(node)) return literalIntValue(node.expression);
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken) {
      const v = literalIntValue(node.operand);
      return v === undefined ? undefined : -v;
    }
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.PlusToken) return literalIntValue(node.operand);
    return undefined;
  };

  const transBinary = (
    expr: ts.BinaryExpression,
    env: Map<string, LeanType>,
    expected?: LeanType,
    sctx: StmtCtx = emptyCtx,
  ): TypedExpr => {
    const op = expr.operatorToken.kind;
    if (op === ts.SyntaxKind.SlashToken || op === ts.SyntaxKind.AsteriskAsteriskToken) {
      const text = op === ts.SyntaxKind.SlashToken ? "/" : "**";
      fail(expr, `'${text}' is not in the Int subset: JS ${text === "/" ? "division" : "exponent"} semantics differ from Lean's (use reproof fuzz for float checks)`);
    }
    // Property membership: `key in obj`
    if (op === ts.SyntaxKind.InKeyword) {
      const rhs = transExpr(expr.right, env, undefined, sctx);
      let uLeft = expr.left;
      while (ts.isParenthesizedExpression(uLeft) || ts.isNonNullExpression(uLeft)) uLeft = uLeft.expression;
      const strLitKey =
        ts.isStringLiteral(uLeft) || ts.isNoSubstitutionTemplateLiteral(uLeft) ? uLeft.text : undefined;

      // 1. Static finite-map literal (covers both Record<K, V> and Partial<Record<K, V>>,
      //    and remains sound even when mapped values equal defaults "", 0, or false).
      if (rhs.staticMap) {
        const sm = rhs.staticMap;
        const lhsRaw = transExpr(expr.left, env, sm.keyType, sctx);
        return bindExcept(lhsRaw, env, (lhsCode, lhsType) => {
          if (lhsType !== sm.keyType) {
            return fail(expr.left, `'in' key must have type ${sm.keyType} for this lookup table (got ${leanTypeCode(lhsType)})`);
          }
          if (sm.keyType === "Int") {
            if (sm.keyCodes.length === 0) return { code: "false", type: "Bool" };
            return { code: `(${sm.keyCodes.map((kc) => `(decide (${lhsCode} = ${kc}))`).join(" || ")})`, type: "Bool" };
          }
          if (strLitKey !== undefined) {
            const present = sm.rawKeys.has(strLitKey) || (!sm.nullProto && OBJECT_PROTO_KEYS.has(strLitKey));
            return { code: present ? "true" : "false", type: "Bool" };
          }
          if (!sm.nullProto && !isProtoFreeStringExpr(expr.left, sctx.protoFreeStrings)) {
            return fail(
              expr,
              `'in' on a plain object literal with an unrestricted string key checks Object.prototype keys (e.g. "toString" in obj is true in JS); use a string-literal union key type or Object.assign(Object.create(null), { ... })`,
            );
          }
          if (sm.keyCodes.length === 0) return { code: "false", type: "Bool" };
          return { code: `(${sm.keyCodes.map((kc) => `(decide (${lhsCode} = ${kc}))`).join(" || ")})`, type: "Bool" };
        });
      }

      // 2. Structural record type ({ a: T; b?: U })
      if (isRecordType(rhs.type)) {
        if (strLitKey === undefined) {
          return fail(expr.left, `'in' on a structural record requires a string literal key`);
        }
        if (rhs.staticRecord) {
          const present = rhs.staticRecord.ownKeys.has(strLitKey) || (!rhs.staticRecord.nullProto && OBJECT_PROTO_KEYS.has(strLitKey));
          return { code: present ? "true" : "false", type: "Bool" };
        }
        const field = rhs.type.fields.find((f) => f.name === strLitKey);
        if (field && !isOptionType(field.type)) {
          return { code: "true", type: "Bool" };
        }
        if (field && isOptionType(field.type)) {
          return fail(
            expr,
            `'in' on optional/nullable record field '${strLitKey}' is not supported (in JS, '{ ${strLitKey}: undefined }' and '{ ${strLitKey}: null }' satisfy '"${strLitKey}" in obj' even though the value is nullish)`,
          );
        }
        return fail(
          expr,
          `'in' for undeclared key '${strLitKey}' on a non-literal record is not supported (JS structural subtyping and Object.prototype allow extra keys)`,
        );
      }

      // 2b. Discriminated union of records: `'prop' in u` is sound ONLY when every branch requires `prop`.
      if (isTaggedUnionType(rhs.type)) {
        if (strLitKey === undefined) {
          return fail(expr.left, `'in' on a discriminated union requires a string literal key`);
        }
        if (
          strLitKey === rhs.type.tagField ||
          rhs.type.branches.every((br) => {
            const f = br.payload.fields.find((pf) => pf.name === strLitKey);
            return f !== undefined && !isOptionType(f.type);
          })
        ) {
          return { code: "true", type: "Bool" };
        }
        return fail(
          expr,
          `'in' for key '${strLitKey}' on a discriminated union is only supported when every branch requires '${strLitKey}' (JS structural subtyping allows extra properties on other branches)`,
        );
      }

      // 3. Non-literal Record<K, V> / Partial<Record<K, V>>
      if (isFunType(rhs.type)) {
        if (isOptionType(rhs.type.cod)) {
          return fail(
            expr,
            `'in' on a non-literal Partial<Record<K, V>> is not supported (in JS, '{ k: undefined }' satisfies 'k in obj' while 'obj[k]' is undefined, and plain objects inherit Object.prototype)`,
          );
        }
        return fail(
          expr,
          `'in' on a non-literal Record<K, V> is not supported (only static object literals have a statically known key set)`,
        );
      }
      return fail(expr, `'in' is only supported on static lookup object literals and structural records (got ${leanTypeCode(rhs.type)})`);
    }

    // `x instanceof Error` / `x instanceof TypeError` / `x instanceof SubError`
    if (op === ts.SyntaxKind.InstanceOfKeyword) {
      const target = resolveInstanceOfErrorTarget(expr.right, env);
      if (target) {
        const lRaw = transExpr(expr.left, env, undefined, sctx);
        return bindExcept(lRaw, env, (lCode, lType) => {
          if (lType === "Int" || lType === "Bool" || lType === "String" || lType === "Unit") return { code: "false", type: "Bool" };
          if (target.isBaseError) {
            if (lType === "TsError") return { code: "true", type: "Bool" };
            if (lType === "TsErr") return { code: `(match ${lCode} with | .errObj _ _ _ => true | _ => false)`, type: "Bool" };
            return fail(expr, `'instanceof Error' is not supported on type ${leanTypeCode(lType)}`);
          }
          const tags = collectMatchingErrorTags(target.targetTag);
          if (lType === "TsError") {
            const cond = tags.map((t) => `(decide (${lCode}.1 = ${JSON.stringify(t)}))`).join(" || ");
            return { code: `(${cond})`, type: "Bool" };
          }
          if (lType === "TsErr") {
            const cVar = freshVar("errCtor", env);
            const cond = tags.map((t) => `(decide (${cVar} = ${JSON.stringify(t)}))`).join(" || ");
            return { code: `(match ${lCode} with | .errObj ${cVar} _ _ => (${cond}) | _ => false)`, type: "Bool" };
          }
          return fail(expr, `'instanceof' is not supported on type ${leanTypeCode(lType)}`);
        });
      }
      return fail(expr, `unsupported 'instanceof' check (only 'instanceof Error' and validated Error subclasses are modelled in the Lean subset)`);
    }
    // Nullish coalescing: a ?? b (preserves exact JS short-circuit exception semantics)
    if (op === ts.SyntaxKind.QuestionQuestionToken) {
      const lRaw = transExpr(expr.left, env, undefined, sctx);
      return bindExcept(lRaw, env, (lCode, lType) => {
        if (lType === "TsErr") {
          const r = transExpr(expr.right, env, expected ?? "TsErr", sctx);
          return bindExcept(
            { code: "()", type: "Unit" },
            env,
            () => {
              const rCoerced = isExceptType(r.type)
                ? coerceExpr(r, exceptType("TsErr"), expr.right, "'??' right operand")
                : coerceExpr(r, "TsErr", expr.right, "'??' right operand");
              if (isExceptType(rCoerced.type)) {
                return {
                  code: `(match ${lCode} with | .undef => ${rCoerced.code} | .nullVal => ${rCoerced.code} | _ => (Except.ok ${lCode}))`,
                  type: exceptType("TsErr"),
                };
              }
              return {
                code: `(match ${lCode} with | .undef => ${rCoerced.code} | .nullVal => ${rCoerced.code} | _ => ${lCode})`,
                type: "TsErr",
              };
            },
          );
        }
        if (isNullishType(lType)) {
          const rExp =
            expected && isTypeofUnionType(expected)
              ? undefined
              : (expected ?? lType.elem);
          const r = transExpr(expr.right, env, rExp, sctx);
          const v = freshVar("qqV", env);
          if (isWorldExceptType(r.type)) {
            const exElem = (r.type.snd as ExceptLeanType).elem;
            if (sameLeanType(exElem, lType.elem)) {
              return { code: `(match ${lCode} with | TsNullish.val ${v} => (${WORLD_VAR}, Except.ok ${v}) | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`, type: r.type };
            }
            if (isOptionType(exElem) && sameLeanType(exElem.elem, lType.elem)) {
              return { code: `(match ${lCode} with | TsNullish.val ${v} => (${WORLD_VAR}, Except.ok (some ${v})) | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`, type: r.type };
            }
          }
          if (isWorldValType(r.type)) {
            if (sameLeanType(r.type.snd, lType.elem)) {
              return { code: `(match ${lCode} with | TsNullish.val ${v} => (${WORLD_VAR}, ${v}) | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`, type: r.type };
            }
            if (isOptionType(r.type.snd) && sameLeanType(r.type.snd.elem, lType.elem)) {
              return { code: `(match ${lCode} with | TsNullish.val ${v} => (${WORLD_VAR}, some ${v}) | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`, type: r.type };
            }
          }
          if (isExceptType(r.type)) {
            if (sameLeanType(r.type.elem, lType.elem)) {
              return { code: `(match ${lCode} with | TsNullish.val ${v} => (Except.ok ${v}) | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`, type: r.type };
            }
            if (isOptionType(r.type.elem) && sameLeanType(r.type.elem.elem, lType.elem)) {
              return { code: `(match ${lCode} with | TsNullish.val ${v} => (Except.ok (some ${v})) | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`, type: r.type };
            }
          }
          if (sameLeanType(r.type, lType.elem)) {
            return { code: `(match ${lCode} with | TsNullish.val ${v} => ${v} | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`, type: lType.elem };
          }
          if (isOptionType(r.type) && sameLeanType(r.type.elem, lType.elem)) {
            return {
              code: `(match ${lCode} with | TsNullish.val ${v} => some ${v} | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`,
              type: r.type,
              ...(r.undefOnly ? { undefOnly: true } : {}),
              ...(r.nullOnly ? { nullOnly: true } : {}),
            };
          }
          if (sameLeanType(r.type, lType)) {
            return { code: `(match ${lCode} with | TsNullish.val ${v} => TsNullish.val ${v} | TsNullish.nullVal => ${r.code} | TsNullish.undefVal => ${r.code})`, type: lType };
          }
          return fail(expr.right, `'??' right operand must be ${leanTypeCode(lType.elem)} or ${leanTypeCode(lType)}, got ${leanTypeCode(r.type)}`);
        }
        if (!isOptionType(lType)) return fail(expr.left, `'??' left operand must be nullable (Option T), got ${leanTypeCode(lType)}`);
        const rExp =
          expected && isTypeofUnionType(expected)
            ? undefined
            : (expected ?? lType.elem);
        const r = transExpr(expr.right, env, rExp, sctx);
        const combineNullishFallback = (rCode: string, rType: LeanType): TypedExpr => {
          if (sameLeanType(rType, lType.elem)) {
            return { code: `(Option.getD ${lCode} ${rCode})`, type: lType.elem };
          }
          if (sameLeanType(rType, lType)) {
            return { code: `(Option.orElse ${lCode} (fun _ => ${rCode}))`, type: lType };
          }
          const tagA = typeofTagOf(lType.elem);
          const tagB = typeofTagOf(rType);
          if (tagA && tagB && tagA !== tagB) {
            const unionT = typeofUnionType([
              { tag: tagA, type: lType.elem },
              { tag: tagB, type: rType },
            ]);
            const idxA = unionT.branches.findIndex((b) => b.tag === tagA);
            const idxB = unionT.branches.findIndex((b) => b.tag === tagB);
            const v = freshVar("qqV", env);
            return {
              code: `(Option.elim ${lCode} ${taggedUnionInj(idxB, unionT.branches.length, rCode)} (fun (${v} : ${leanTypeCode(lType.elem)}) => ${taggedUnionInj(idxA, unionT.branches.length, v)}))`,
              type: unionT,
            };
          }
          return fail(expr.right, `'??' right operand must be ${leanTypeCode(lType.elem)} or ${leanTypeCode(lType)}, got ${leanTypeCode(rType)}`);
        };
        if (isWorldExceptType(r.type)) {
          const exElem = (r.type.snd as ExceptLeanType).elem;
          const v = freshVar("qqV", env);
          if (sameLeanType(exElem, lType.elem)) {
            return { code: `(Option.elim ${lCode} ${r.code} (fun (${v} : ${leanTypeCode(lType.elem)}) => (${WORLD_VAR}, Except.ok ${v})))`, type: r.type };
          }
          if (sameLeanType(exElem, lType)) {
            return { code: `(Option.elim ${lCode} ${r.code} (fun (${v} : ${leanTypeCode(lType.elem)}) => (${WORLD_VAR}, Except.ok (some ${v}))))`, type: r.type };
          }
        }
        if (isWorldValType(r.type)) {
          const v = freshVar("qqV", env);
          if (sameLeanType(r.type.snd, lType.elem)) {
            return { code: `(Option.elim ${lCode} ${r.code} (fun (${v} : ${leanTypeCode(lType.elem)}) => (${WORLD_VAR}, ${v})))`, type: r.type };
          }
          if (sameLeanType(r.type.snd, lType)) {
            return { code: `(Option.elim ${lCode} ${r.code} (fun (${v} : ${leanTypeCode(lType.elem)}) => (${WORLD_VAR}, some ${v})))`, type: r.type };
          }
          const tagA = typeofTagOf(lType.elem);
          const tagB = typeofTagOf(r.type.snd);
          if (tagA && tagB && tagA !== tagB) {
            const unionT = typeofUnionType([
              { tag: tagA, type: lType.elem },
              { tag: tagB, type: r.type.snd },
            ]);
            const idxA = unionT.branches.findIndex((b) => b.tag === tagA);
            const idxB = unionT.branches.findIndex((b) => b.tag === tagB);
            const p = freshVar("wRes", env);
            const rv = freshVar("wVal", env);
            const rInj = `(let ${p} : ${leanTypeCode(r.type)} := ${r.code}; let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := ${p}.1; let ${rv} : ${leanTypeCode(r.type.snd)} := ${p}.2; (${WORLD_VAR}, ${taggedUnionInj(idxB, unionT.branches.length, rv)}))`;
            return {
              code: `(Option.elim ${lCode} ${rInj} (fun (${v} : ${leanTypeCode(lType.elem)}) => (${WORLD_VAR}, ${taggedUnionInj(idxA, unionT.branches.length, v)})))`,
              type: worldValType(unionT),
            };
          }
          return fail(expr.right, `'??' right operand must be ${leanTypeCode(lType.elem)} or ${leanTypeCode(lType)}, got ${leanTypeCode(r.type.snd)}`);
        }
        if (isExceptType(r.type)) {
          if (sameLeanType(r.type.elem, lType.elem)) {
            const v = freshVar("qqV", env);
            return { code: `(Option.elim ${lCode} ${r.code} (fun (${v} : ${leanTypeCode(lType.elem)}) => (Except.ok ${v})))`, type: r.type };
          }
          if (sameLeanType(r.type.elem, lType)) {
            const v = freshVar("qqV", env);
            return { code: `(Option.elim ${lCode} ${r.code} (fun (${v} : ${leanTypeCode(lType.elem)}) => (Except.ok (some ${v}))))`, type: r.type };
          }
          return fail(expr.right, `'??' right operand must be ${leanTypeCode(lType.elem)} or ${leanTypeCode(lType)}, got ${leanTypeCode(r.type.elem)}`);
        }
        return combineNullishFallback(r.code, r.type);
      });
    }
    // Equality / inequality with null or undefined on Option T or TsErr
    if (
      op === ts.SyntaxKind.EqualsEqualsToken ||
      op === ts.SyntaxKind.EqualsEqualsEqualsToken ||
      op === ts.SyntaxKind.ExclamationEqualsToken ||
      op === ts.SyntaxKind.ExclamationEqualsEqualsToken
    ) {
      const isEq = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken;
      const isLoose = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken;
      const cmpNullishSide = (valNode: ts.Expression, nullishNode: ts.Expression): TypedExpr => {
        const vRaw = transExpr(valNode, env, undefined, sctx);
        return bindExcept(vRaw, env, (vCode, vType) => {
          if (vType === "TsErr") {
            if (isLoose) {
              const cond = `(${vCode} = TsErr.undef ∨ ${vCode} = TsErr.nullVal)`;
              return { code: isEq ? `(decide ${cond})` : `(!(decide ${cond}))`, type: "Bool" };
            }
            const tag = isUndefinedExpr(nullishNode) ? "TsErr.undef" : "TsErr.nullVal";
            return { code: isEq ? `(decide (${vCode} = ${tag}))` : `(decide (${vCode} ≠ ${tag}))`, type: "Bool" };
          }
          const requireNullPred = (opName: string, kind: "Null" | "Undef"): string => {
            const pname = leanIdent(`tsIs${kind}_${opName}`);
            currentAbstracts?.set(pname, { tsName: pname, leanName: pname, type: funType(opaqueType(opName), "Bool") });
            return pname;
          };
          if (isOpaqueType(vType) && (vType.name === "unknown" || vType.name === "any")) {
            let predCode: string;
            if (isLoose) {
              const fnNull = requireNullPred(vType.name, "Null");
              const fnUndef = requireNullPred(vType.name, "Undef");
              predCode = `((${fnNull} ${vCode}) || (${fnUndef} ${vCode}))`;
            } else {
              const fn = requireNullPred(vType.name, isUndefinedExpr(nullishNode) ? "Undef" : "Null");
              predCode = `(${fn} ${vCode})`;
            }
            return { code: isEq ? predCode : `(!${predCode})`, type: "Bool" };
          }
          if (isOptionType(vType) && isOpaqueType(vType.elem) && (vType.elem.name === "unknown" || vType.elem.name === "any")) {
            // Option (TsOpaque_unknown | any): `none` is missing-property `undefined`, while `some u`
            // may still hold runtime `null` or `undefined`.
            const uv = freshVar("unkVal", env);
            const isUndef = isUndefinedExpr(nullishNode);
            let predCode: string;
            if (isLoose) {
              const fnNull = requireNullPred(vType.elem.name, "Null");
              const fnUndef = requireNullPred(vType.elem.name, "Undef");
              predCode = `(Option.elim ${vCode} true (fun (${uv} : ${leanTypeCode(vType.elem)}) => ((${fnNull} ${uv}) || (${fnUndef} ${uv}))))`;
            } else {
              const fn = requireNullPred(vType.elem.name, isUndef ? "Undef" : "Null");
              predCode = `(Option.elim ${vCode} ${isUndef ? "true" : "false"} (fun (${uv} : ${leanTypeCode(vType.elem)}) => (${fn} ${uv})))`;
            }
            return { code: isEq ? predCode : `(!${predCode})`, type: "Bool" };
          }
          if (isNullishType(vType)) {
            if (isLoose) {
              return {
                code: `(match ${vCode} with | TsNullish.val _ => ${isEq ? "false" : "true"} | TsNullish.nullVal => ${isEq ? "true" : "false"} | TsNullish.undefVal => ${isEq ? "true" : "false"})`,
                type: "Bool",
              };
            }
            const ctor = isUndefinedExpr(nullishNode) ? "TsNullish.undefVal" : "TsNullish.nullVal";
            return {
              code: `(match ${vCode} with | ${ctor} => ${isEq ? "true" : "false"} | _ => ${isEq ? "false" : "true"})`,
              type: "Bool",
            };
          }
          if (!isOptionType(vType)) return fail(expr, `comparing non-nullable ${leanTypeCode(vType)} to null/undefined`);
          if (typeContainsStatelessRegex(vType.elem) || isFunType(vType.elem)) {
            return { code: isEq ? `(${vCode}.isNone)` : `(${vCode}.isSome)`, type: "Bool" };
          }
          return { code: isEq ? `(decide (${vCode} = none))` : `(decide (${vCode} ≠ none))`, type: "Bool" };
        });
      };
      if (isNullOrUndefinedExpr(expr.right) && !isNullOrUndefinedExpr(expr.left)) {
        return cmpNullishSide(expr.left, expr.right);
      }
      if (isNullOrUndefinedExpr(expr.left) && !isNullOrUndefinedExpr(expr.right)) {
        return cmpNullishSide(expr.right, expr.left);
      }
    }

    // Short-circuit null and typeof-union narrowing: `x !== null && rhs` / `typeof x === "string" || rhs`
    // Flatten left-associative `&&` / `||` chains so `(typeof x === "string" || a) || b` narrows `x` in BOTH `a` and `b`.
    const buildLogicalChain = (
      parts: ts.Expression[],
      kind: ts.SyntaxKind.AmpersandAmpersandToken | ts.SyntaxKind.BarBarToken,
      armEnv: Map<string, LeanType>,
    ): TypedExpr => {
      if (parts.length >= 2) {
        const isAnd = kind === ts.SyntaxKind.AmpersandAmpersandToken;
        // Narrow `typeof x === "object" && x !== null && ...` on `Option (TypeofUnion)` / `Option Record`
        // (and `typeof x === "object" && ...` ONLY when `x` is strictly `undefOnly`, never `null`).
        const tyOpt = parseTypeofObjectOnOption(parts[0]!, armEnv, sctx.mutVars);
        if (isAnd && tyOpt && !tyOpt.negated) {
          const ncNext = parseNullCheck(parts[1]!, armEnv);
          const hasExplicitNullGuard =
            ncNext !== undefined && !ncNext.isNullCheck && ncNext.varName === tyOpt.varName;
          const isStrictlyUndefOnly = Boolean(sctx.undefOnlyVars?.has(tyOpt.varName));
          if (hasExplicitNullGuard || isStrictlyUndefOnly) {
            const restParts = hasExplicitNullGuard ? parts.slice(2) : parts.slice(1);
            const vLean = leanIdent(tyOpt.varName);
            const emitInner = (innerEnv: Map<string, LeanType>): TypedExpr => {
              if (restParts.length === 0) return { code: "true", type: "Bool" };
              return buildLogicalChain(restParts, kind, innerEnv);
            };
            let someRes: TypedExpr;
            if (isTypeofUnionType(tyOpt.innerType)) {
              const objIdx = tyOpt.innerType.branches.findIndex((b) => b.tag === "object");
              const uEnv = new Map(armEnv);
              uEnv.set(tyOpt.varName, tyOpt.innerType);
              someRes = emitTypeofUnionMatch(tyOpt.varName, tyOpt.innerType, uEnv, parts[0]!, "'&&'", (bi, bEnv) =>
                bi === objIdx ? emitInner(bEnv) : { code: "false", type: "Bool" },
              );
            } else {
              const narrowEnv = new Map(armEnv);
              narrowEnv.set(tyOpt.varName, tyOpt.innerType);
              someRes = emitInner(narrowEnv);
            }
            const wrapShort = (shortVal: string): string =>
              `(Option.elim ${vLean} ${shortVal} (fun (${vLean} : ${leanTypeCode(tyOpt.innerType)}) => ${someRes.code}))`;
            if (isExceptType(someRes.type) && someRes.type.elem === "Bool") {
              return { code: wrapShort("(Except.ok false)"), type: exceptType("Bool") };
            }
            if (isWorldValType(someRes.type) && someRes.type.snd === "Bool") {
              return { code: wrapShort(`(${WORLD_VAR}, false)`), type: worldValType("Bool") };
            }
            if (someRes.type !== "Bool") {
              return fail(parts[1]!, `'&&' needs Bool operands (got Bool and ${leanTypeCode(someRes.type)})`);
            }
            return { code: wrapShort("false"), type: "Bool" };
          }
        }
        // Narrow `typeof x === "..."` inside multi-part `&&`/`||` chains (e.g. after `x !== null`).
        const tyu = parseTypeofUnionCheck(parts[0]!, armEnv, sctx.mutVars, sctx.uncheckedCastVars);
        if (tyu) {
          const { varName, unionType, matchIdx, negated } = tyu;
          return emitTypeofUnionMatch(varName, unionType, armEnv, parts[0]!, isAnd ? "'&&'" : "'||'", (bi, bEnv) => {
            const isTrue = negated ? bi !== matchIdx : bi === matchIdx;
            if (isAnd && !isTrue) return { code: "false", type: "Bool" };
            if (!isAnd && isTrue) return { code: "true", type: "Bool" };
            return buildLogicalChain(parts.slice(1), kind, bEnv);
          });
        }
        // Provably-invariant optional-field `'prop' in obj && rhs`: drop `'prop' in obj`
        // ONLY when `rhs` is provably `false` whenever `obj.prop` is nullish.
        if (isAnd) {
          const inOpt = parseOptionalFieldInCheck(parts[0]!, armEnv, sctx.mutVars);
          if (inOpt && !inOpt.negated && isProvablyFalseWhenFieldNullish(parts[1]!, inOpt.varName, inOpt.propName, armEnv, sctx)) {
            return buildLogicalChain(parts.slice(1), kind, armEnv);
          }
        }
        const nc = parseNullCheck(parts[0]!, armEnv);
        if (nc && (isAnd ? !nc.isNullCheck : nc.isNullCheck)) {
          const vLean = leanIdent(nc.varName);
          const narrowEnv = new Map(armEnv);
          narrowEnv.set(nc.varName, nc.innerType);
          const rhs = buildLogicalChain(parts.slice(1), kind, narrowEnv);
          const shortBool = isAnd ? "false" : "true";
          const wrapShort = (shortVal: string): string =>
            `(Option.elim ${vLean} ${shortVal} (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`;
          if (isExceptType(rhs.type) && rhs.type.elem === "Bool") {
            return { code: wrapShort(`(Except.ok ${shortBool})`), type: exceptType("Bool") };
          }
          if (isWorldValType(rhs.type)) {
            if (rhs.type.snd === "Bool") {
              return { code: wrapShort(`(${WORLD_VAR}, ${shortBool})`), type: worldValType("Bool") };
            }
            if (isAnd && isOptionType(rhs.type.snd) && rhs.type.snd.elem === "Bool") {
              return { code: wrapShort(`(${WORLD_VAR}, some false)`), type: worldValType(rhs.type.snd) };
            }
          }
          if (isAnd && isOptionType(rhs.type) && rhs.type.elem === "Bool") {
            return { code: wrapShort(`(some false)`), type: rhs.type };
          }
          if (rhs.type !== "Bool") {
            return fail(parts[1]!, `'${isAnd ? "&&" : "||"}' needs Bool operands (got Bool and ${leanTypeCode(rhs.type)})`);
          }
          return { code: wrapShort(shortBool), type: "Bool" };
        }
        const tc = parseTruthyOptionCheck(parts[0]!, armEnv, sctx.mutVars);
        if (tc && (isAnd ? !tc.negated : tc.negated) && tc.guardKind !== "truthy") {
          const vLean = leanIdent(tc.varName);
          const valVar = freshVar("optVal", armEnv);
          const valEnv = new Map(armEnv);
          valEnv.set(valVar, tc.innerType);
          const innerCond = emitOptionGuardInnerCond(tc, valVar, valEnv, parts[0]!, isAnd ? "'&&'" : "'||'");
          const narrowEnv = new Map(armEnv);
          narrowEnv.set(tc.varName, tc.innerType);
          const rhs = buildLogicalChain(parts.slice(1), kind, narrowEnv);
          const shortBool = isAnd ? "false" : "true";
          const wrapShort = (shortVal: string): string =>
            `(match ${vLean} with | none => ${shortVal} | some ${valVar} => (if ${innerCond} then (let ${vLean} : ${leanTypeCode(tc.innerType)} := ${valVar}; ${rhs.code}) else ${shortVal}))`;
          if (isExceptType(rhs.type) && rhs.type.elem === "Bool") {
            return { code: wrapShort(`(Except.ok ${shortBool})`), type: exceptType("Bool") };
          }
          if (isWorldValType(rhs.type)) {
            if (rhs.type.snd === "Bool") {
              return { code: wrapShort(`(${WORLD_VAR}, ${shortBool})`), type: worldValType("Bool") };
            }
            if (isAnd && isOptionType(rhs.type.snd) && rhs.type.snd.elem === "Bool") {
              return { code: wrapShort(`(${WORLD_VAR}, some false)`), type: worldValType(rhs.type.snd) };
            }
          }
          if (isAnd && isOptionType(rhs.type) && rhs.type.elem === "Bool") {
            return { code: wrapShort(`(some false)`), type: rhs.type };
          }
          if (rhs.type !== "Bool") {
            return fail(parts[1]!, `'${isAnd ? "&&" : "||"}' needs Bool operands (got Bool and ${leanTypeCode(rhs.type)})`);
          }
          return { code: wrapShort(shortBool), type: "Bool" };
        }
      }
      let effectiveParts = parts;
      if (kind === ts.SyntaxKind.AmpersandAmpersandToken && parts.length >= 2) {
        const filtered: ts.Expression[] = [];
        for (let pi = 0; pi < parts.length; pi++) {
          const p = parts[pi]!;
          if (pi + 1 < parts.length) {
            const inOpt = parseOptionalFieldInCheck(p, armEnv, sctx.mutVars);
            if (inOpt && !inOpt.negated && isProvablyFalseWhenFieldNullish(parts[pi + 1]!, inOpt.varName, inOpt.propName, armEnv, sctx)) {
              continue;
            }
          }
          filtered.push(p);
        }
        effectiveParts = filtered;
      }
      let cur = transExpr(effectiveParts[0]!, armEnv, "Bool", sctx);
      for (let i = 1; i < effectiveParts.length; i++) {
        const next = transExpr(effectiveParts[i]!, armEnv, "Bool", sctx);
        const curIsExcept = isExceptType(cur.type);
        const curIsWorld = isWorldValType(cur.type);
        cur = bindExcept(cur, armEnv, (lc, lt) => {
          if (lt !== "Bool") return fail(effectiveParts[i - 1]!, `logical operator needs Bool operands (got ${leanTypeCode(lt)})`);
          if (isWorldValType(next.type)) {
            if (curIsExcept) {
              return fail(effectiveParts[i]!, "mixing throwing and stateful world-threaded expressions inside a narrowed logical chain is not supported");
            }
            if (next.type.snd !== "Bool") return fail(effectiveParts[i]!, `logical operator needs Bool operands (got Bool and ${leanTypeCode(next.type.snd)})`);
            return kind === ts.SyntaxKind.BarBarToken
              ? { code: `(if ${lc} then (${WORLD_VAR}, true) else ${next.code})`, type: worldValType("Bool") }
              : { code: `(if ${lc} then ${next.code} else (${WORLD_VAR}, false))`, type: worldValType("Bool") };
          }
          if (isExceptType(next.type)) {
            if (curIsWorld) {
              return fail(effectiveParts[i]!, "mixing stateful world-threaded and throwing expressions inside a narrowed logical chain is not supported");
            }
            if (next.type.elem !== "Bool") return fail(effectiveParts[i]!, `logical operator needs Bool operands (got Bool and ${leanTypeCode(next.type.elem)})`);
            return kind === ts.SyntaxKind.BarBarToken
              ? { code: `(if ${lc} then (Except.ok true) else ${next.code})`, type: exceptType("Bool") }
              : { code: `(if ${lc} then ${next.code} else (Except.ok false))`, type: exceptType("Bool") };
          }
          if (next.type !== "Bool") return fail(effectiveParts[i]!, `logical operator needs Bool operands (got Bool and ${leanTypeCode(next.type)})`);
          const opStr = kind === ts.SyntaxKind.BarBarToken ? "||" : "&&";
          return { code: `(${lc} ${opStr} ${next.code})`, type: "Bool" };
        });
      }
      return cur;
    };
    /** True ONLY when JS language semantics apply `ToBoolean(expr)` to the result
     *  (never in value-returning positions like `return s && b` or `const x = s && b`). */
    const isBooleanConsumedExpr = (node: ts.Node): boolean => {
      let cur: ts.Node = node;
      while (cur.parent) {
        const p = cur.parent;
        if (ts.isParenthesizedExpression(p)) {
          cur = p;
          continue;
        }
        if (ts.isIfStatement(p) && p.expression === cur) return true;
        if (ts.isConditionalExpression(p) && p.condition === cur) return true;
        if (ts.isWhileStatement(p) && p.expression === cur) return true;
        if (ts.isForStatement(p) && p.condition === cur) return true;
        if (ts.isPrefixUnaryExpression(p) && p.operator === ts.SyntaxKind.ExclamationToken) return true;
        if (
          ts.isCallExpression(p) &&
          ts.isIdentifier(p.expression) &&
          p.expression.text === "Boolean" &&
          !env.has("Boolean") &&
          p.arguments.length === 1 &&
          p.arguments[0] === cur
        ) {
          return true;
        }
        if (
          ts.isBinaryExpression(p) &&
          (p.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ||
            p.operatorToken.kind === ts.SyntaxKind.BarBarToken)
        ) {
          cur = p;
          continue;
        }
        return false;
      }
      return false;
    };

    if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
      const parts = flattenLogicalChain(expr, ts.SyntaxKind.AmpersandAmpersandToken);
      const tyu = parseTypeofUnionCheck(parts[0]!, env, sctx.mutVars, sctx.uncheckedCastVars);
      if (tyu && parts.length >= 2) {
        const { varName, unionType, matchIdx, negated } = tyu;
        return emitTypeofUnionMatch(varName, unionType, env, expr, "'&&'", (bi, armEnv) => {
          const isTrue = negated ? bi !== matchIdx : bi === matchIdx;
          if (!isTrue) return { code: "false", type: "Bool" };
          return buildLogicalChain(parts.slice(1), ts.SyntaxKind.AmpersandAmpersandToken, armEnv);
        });
      }
      const nc =
        parseNullCheck(expr.left, env) ??
        (isBooleanConsumedExpr(expr) ? parseNullOrAlwaysTruthyCheck(expr.left, env, sctx.mutVars) : undefined);
      if (nc && !nc.isNullCheck) {
        const vLean = leanIdent(nc.varName);
        const narrowEnv = new Map(env);
        narrowEnv.set(nc.varName, nc.innerType);
        const rhs = transExpr(expr.right, narrowEnv, undefined, sctx);
        if (isExceptType(rhs.type) && rhs.type.elem === "Bool") {
          return { code: `(Option.elim ${vLean} (Except.ok false) (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`, type: exceptType("Bool") };
        }
        if (isWorldValType(rhs.type)) {
          const rInner = rhs.type.snd;
          if (rInner === "Bool") {
            return { code: `(Option.elim ${vLean} (${WORLD_VAR}, false) (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`, type: worldValType("Bool") };
          }
          if (isOptionType(rInner) && rInner.elem === "Bool") {
            return { code: `(Option.elim ${vLean} (${WORLD_VAR}, some false) (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`, type: worldValType(rInner) };
          }
        }
        if (isOptionType(rhs.type) && rhs.type.elem === "Bool") {
          return { code: `(Option.elim ${vLean} (some false) (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`, type: rhs.type };
        }
        if (rhs.type !== "Bool") fail(expr.right, `'&&' needs Bool operands (got Bool and ${leanTypeCode(rhs.type)})`);
        return { code: `(Option.elim ${vLean} false (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`, type: "Bool" };
      }
      const pnc = parsePropNullOrTruthyCheck(expr.left, env, sctx, isBooleanConsumedExpr(expr));
      if (pnc && !pnc.isNullCheck) {
        const bVar = freshVar("optProp", env);
        const nextNarrow = new Map(sctx.narrowedProps ?? []);
        nextNarrow.set(pnc.pathKey, { code: bVar, type: pnc.innerType });
        const rhs = transExpr(expr.right, env, undefined, { ...sctx, narrowedProps: nextNarrow });
        if (isExceptType(rhs.type) && rhs.type.elem === "Bool") {
          return { code: `(Option.elim ${pnc.targetCode} (Except.ok false) (fun (${bVar} : ${leanTypeCode(pnc.innerType)}) => ${rhs.code}))`, type: exceptType("Bool") };
        }
        if (isOptionType(rhs.type) && rhs.type.elem === "Bool") {
          return { code: `(Option.elim ${pnc.targetCode} (some false) (fun (${bVar} : ${leanTypeCode(pnc.innerType)}) => ${rhs.code}))`, type: rhs.type };
        }
        if (rhs.type !== "Bool") fail(expr.right, `'&&' needs Bool operands (got Bool and ${leanTypeCode(rhs.type)})`);
        return { code: `(Option.elim ${pnc.targetCode} false (fun (${bVar} : ${leanTypeCode(pnc.innerType)}) => ${rhs.code}))`, type: "Bool" };
      }
      if (parts.length >= 2) {
        const tyOpt0 = parseTypeofObjectOnOption(parts[0]!, env, sctx.mutVars);
        if (tyOpt0 && !tyOpt0.negated) {
          const nc1 = parseNullCheck(parts[1]!, env);
          if ((nc1 && !nc1.isNullCheck && nc1.varName === tyOpt0.varName) || sctx.undefOnlyVars?.has(tyOpt0.varName)) {
            return buildLogicalChain(parts, ts.SyntaxKind.AmpersandAmpersandToken, env);
          }
        }
        const inOpt0 = parseOptionalFieldInCheck(parts[0]!, env, sctx.mutVars);
        if (inOpt0 && !inOpt0.negated && isProvablyFalseWhenFieldNullish(parts[1]!, inOpt0.varName, inOpt0.propName, env, sctx)) {
          return buildLogicalChain(parts, ts.SyntaxKind.AmpersandAmpersandToken, env);
        }
        const tc = parseTruthyOptionCheck(parts[0]!, env, sctx.mutVars);
        if (tc && !tc.negated && tc.guardKind !== "truthy") {
          return buildLogicalChain(parts, ts.SyntaxKind.AmpersandAmpersandToken, env);
        }
        const nc0 = parts.length >= 3 ? parseNullCheck(parts[0]!, env) : undefined;
        if (nc0 && !nc0.isNullCheck) {
          return buildLogicalChain(parts, ts.SyntaxKind.AmpersandAmpersandToken, env);
        }
      }
    }
    if (op === ts.SyntaxKind.BarBarToken) {
      const parts = flattenLogicalChain(expr, ts.SyntaxKind.BarBarToken);
      const tyu = parseTypeofUnionCheck(parts[0]!, env, sctx.mutVars, sctx.uncheckedCastVars);
      if (tyu && parts.length >= 2) {
        const { varName, unionType, matchIdx, negated } = tyu;
        return emitTypeofUnionMatch(varName, unionType, env, expr, "'||'", (bi, armEnv) => {
          const isTrue = negated ? bi !== matchIdx : bi === matchIdx;
          if (isTrue) return { code: "true", type: "Bool" };
          return buildLogicalChain(parts.slice(1), ts.SyntaxKind.BarBarToken, armEnv);
        });
      }
      const nc = parseNullOrAlwaysTruthyCheck(expr.left, env, sctx.mutVars);
      if (nc && nc.isNullCheck) {
        const vLean = leanIdent(nc.varName);
        const narrowEnv = new Map(env);
        narrowEnv.set(nc.varName, nc.innerType);
        const rhs = transExpr(expr.right, narrowEnv, "Bool", sctx);
        if (isExceptType(rhs.type) && rhs.type.elem === "Bool") {
          return { code: `(Option.elim ${vLean} (Except.ok true) (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`, type: exceptType("Bool") };
        }
        if (isWorldValType(rhs.type) && rhs.type.snd === "Bool") {
          return { code: `(Option.elim ${vLean} (${WORLD_VAR}, true) (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`, type: worldValType("Bool") };
        }
        if (rhs.type !== "Bool") fail(expr.right, `'||' needs Bool operands (got Bool and ${leanTypeCode(rhs.type)})`);
        return { code: `(Option.elim ${vLean} true (fun (${vLean} : ${leanTypeCode(nc.innerType)}) => ${rhs.code}))`, type: "Bool" };
      }
      const pnc = parsePropNullOrTruthyCheck(expr.left, env, sctx, true);
      if (pnc && pnc.isNullCheck) {
        const bVar = freshVar("optProp", env);
        const nextNarrow = new Map(sctx.narrowedProps ?? []);
        nextNarrow.set(pnc.pathKey, { code: bVar, type: pnc.innerType });
        const rhs = transExpr(expr.right, env, "Bool", { ...sctx, narrowedProps: nextNarrow });
        if (isExceptType(rhs.type) && rhs.type.elem === "Bool") {
          return { code: `(Option.elim ${pnc.targetCode} (Except.ok true) (fun (${bVar} : ${leanTypeCode(pnc.innerType)}) => ${rhs.code}))`, type: exceptType("Bool") };
        }
        if (rhs.type !== "Bool") fail(expr.right, `'||' needs Bool operands (got Bool and ${leanTypeCode(rhs.type)})`);
        return { code: `(Option.elim ${pnc.targetCode} true (fun (${bVar} : ${leanTypeCode(pnc.innerType)}) => ${rhs.code}))`, type: "Bool" };
      }
      if (parts.length >= 2) {
        const tyOpt0 = parseTypeofObjectOnOption(parts[0]!, env, sctx.mutVars);
        if (tyOpt0 && !tyOpt0.negated) {
          const nc1 = parseNullCheck(parts[1]!, env);
          if ((nc1 && !nc1.isNullCheck && nc1.varName === tyOpt0.varName) || sctx.undefOnlyVars?.has(tyOpt0.varName)) {
            return buildLogicalChain(parts, ts.SyntaxKind.AmpersandAmpersandToken, env);
          }
        }
        const inOpt0 = parseOptionalFieldInCheck(parts[0]!, env, sctx.mutVars);
        if (inOpt0 && !inOpt0.negated && isProvablyFalseWhenFieldNullish(parts[1]!, inOpt0.varName, inOpt0.propName, env, sctx)) {
          return buildLogicalChain(parts, ts.SyntaxKind.AmpersandAmpersandToken, env);
        }
        const tc = parseTruthyOptionCheck(parts[0]!, env, sctx.mutVars);
        if (tc && tc.negated && tc.guardKind !== "truthy") {
          return buildLogicalChain(parts, ts.SyntaxKind.BarBarToken, env);
        }
      }
    }

    // Short-circuit `&&` and `||` preserve exact JS exception evaluation order (RHS only runs if not short-circuited).
    if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
      const lRaw = transExpr(expr.left, env, undefined, sctx);
      return bindExcept(lRaw, env, (lCode, lType) => {
        const rRaw = transExpr(expr.right, env, undefined, sctx);
        if (lType === "String") {
          const boolConsumed = isBooleanConsumedExpr(expr);
          if (isExceptType(rRaw.type)) {
            if (rRaw.type.elem === "String") {
              return { code: `(if (decide (${lCode} = "")) then (Except.ok ${lCode}) else ${rRaw.code})`, type: exceptType("String") };
            }
            if (rRaw.type.elem === "Bool" && boolConsumed) {
              return { code: `(if (decide (${lCode} ≠ "")) then ${rRaw.code} else (Except.ok false))`, type: exceptType("Bool") };
            }
            fail(expr, `'&&' needs matching String operands (got String and ${leanTypeCode(rRaw.type.elem)})`);
          }
          if (rRaw.type === "String") {
            return { code: `(if (decide (${lCode} = "")) then ${lCode} else ${rRaw.code})`, type: "String" };
          }
          if (rRaw.type === "Bool" && boolConsumed) {
            return { code: `(decide (${lCode} ≠ "") && ${rRaw.code})`, type: "Bool" };
          }
          fail(expr, `'&&' needs matching String operands (got String and ${leanTypeCode(rRaw.type)})`);
        }
        if (isBooleanConsumedExpr(expr) && (lType !== "Bool" || rRaw.type !== "Bool") && !isExceptType(rRaw.type)) {
          const lBool = lType === "Bool" ? lCode : toJsBool(lCode, lType, env, expr.left, "'&&' condition", false);
          const rBoolExpr = bindWorld(rRaw, env, (rc, rt) => ({
            code: rt === "Bool" ? rc : toJsBool(rc, rt, env, expr.right, "'&&' condition", false),
            type: "Bool",
          }));
          if (isWorldValType(rBoolExpr.type)) {
            return { code: `(if ${lBool} then ${rBoolExpr.code} else (${WORLD_VAR}, false))`, type: worldValType("Bool") };
          }
          return { code: `(${lBool} && ${rBoolExpr.code})`, type: "Bool" };
        }
        if (lType !== "Bool") fail(expr, `'&&' needs Bool operands (got ${leanTypeCode(lType)})`);
        if (isWorldValType(rRaw.type)) {
          if (rRaw.type.snd === "Bool") {
            return { code: `(if ${lCode} then ${rRaw.code} else (${WORLD_VAR}, false))`, type: worldValType("Bool") };
          }
          if (isOptionType(rRaw.type.snd) && rRaw.type.snd.elem === "Bool") {
            return { code: `(if ${lCode} then ${rRaw.code} else (${WORLD_VAR}, some false))`, type: worldValType(rRaw.type.snd) };
          }
        }
        if (isOptionType(rRaw.type) && rRaw.type.elem === "Bool") {
          return { code: `(if ${lCode} then ${rRaw.code} else (some false))`, type: rRaw.type };
        }
        if (isExceptType(rRaw.type)) {
          if (rRaw.type.elem !== "Bool") fail(expr, `'&&' needs Bool operands (got Bool and ${leanTypeCode(rRaw.type.elem)})`);
          return { code: `(if ${lCode} then ${rRaw.code} else (Except.ok false))`, type: exceptType("Bool") };
        }
        if (isWorldValType(rRaw.type)) {
          if (rRaw.type.snd !== "Bool") fail(expr, `'&&' needs Bool operands (got Bool and ${leanTypeCode(rRaw.type.snd)})`);
          return { code: `(if ${lCode} then ${rRaw.code} else (${WORLD_VAR}, false))`, type: worldValType("Bool") };
        }
        if (rRaw.type !== "Bool") fail(expr, `'&&' needs Bool operands (got Bool and ${leanTypeCode(rRaw.type)})`);
        return { code: `(${lCode} && ${rRaw.code})`, type: "Bool" };
      });
    }
    if (op === ts.SyntaxKind.BarBarToken) {
      const lRaw = transExpr(expr.left, env, undefined, sctx);
      return bindExcept(lRaw, env, (lCode, lType) => {
        const rExp = isOptionType(lType)
          ? (isNullOrUndefinedExpr(expr.right)
            ? lType
            : (expected && (sameLeanType(expected, lType) || sameLeanType(expected, lType.elem)) ? expected : lType.elem))
          : undefined;
        const rRaw = transExpr(expr.right, env, rExp, sctx);
        if (lType === "String") {
          if (isExceptType(rRaw.type)) {
            if (rRaw.type.elem !== "String") fail(expr, `'||' needs matching String operands (got String and ${leanTypeCode(rRaw.type.elem)})`);
            return { code: `(if (decide (${lCode} = "")) then ${rRaw.code} else (Except.ok ${lCode}))`, type: exceptType("String") };
          }
          if (rRaw.type !== "String") fail(expr, `'||' needs matching String operands (got String and ${leanTypeCode(rRaw.type)})`);
          return { code: `(if (decide (${lCode} = "")) then ${rRaw.code} else ${lCode})`, type: "String" };
        }
        if (isOptionType(lType)) {
          const elem = lType.elem;
          const rIsWorld = isWorldValType(rRaw.type);
          const rAfterWorld = isWorldValType(rRaw.type) ? rRaw.type.snd : rRaw.type;
          const rIsExcept = isExceptType(rAfterWorld);
          const rInnerType = rIsExcept ? rAfterWorld.elem : rAfterWorld;
          const rhsOpt = sameLeanType(rInnerType, lType);
          const rhsElem = sameLeanType(rInnerType, elem);
          if (!rhsOpt && !rhsElem) {
            return fail(expr.right, `'||' right operand must be ${leanTypeCode(elem)} or ${leanTypeCode(lType)}, got ${leanTypeCode(rInnerType)}`);
          }
          const v = freshVar("orVal", env);
          const wrapRet = (exprCode: string): string => {
            const base = rhsOpt ? `(some ${exprCode})` : exprCode;
            const ex = rIsExcept ? `(Except.ok ${base})` : base;
            return rIsWorld ? `(${WORLD_VAR}, ${ex})` : ex;
          };
          if (isAlwaysTruthyType(elem)) {
            return { code: `(match ${lCode} with | some ${v} => ${wrapRet(v)} | none => ${rRaw.code})`, type: rRaw.type };
          }
          if (elem === "String") {
            return { code: `(match ${lCode} with | some ${v} => if (decide (${v} = "")) then ${rRaw.code} else ${wrapRet(v)} | none => ${rRaw.code})`, type: rRaw.type };
          }
          if (elem === "Int") {
            return { code: `(match ${lCode} with | some ${v} => if (decide (${v} = 0)) then ${rRaw.code} else ${wrapRet(v)} | none => ${rRaw.code})`, type: rRaw.type };
          }
          if (elem === "Bool") {
            return { code: `(match ${lCode} with | some ${v} => if ${v} then ${wrapRet("true")} else ${rRaw.code} | none => ${rRaw.code})`, type: rRaw.type };
          }
          return fail(expr.left, `'||' on Option (${leanTypeCode(elem)}) is unsupported because JS truthiness of ${leanTypeCode(elem)} is not fully modeled`);
        }
        if (isBooleanConsumedExpr(expr) && (lType !== "Bool" || rRaw.type !== "Bool") && !isExceptType(rRaw.type)) {
          const lBool = lType === "Bool" ? lCode : toJsBool(lCode, lType, env, expr.left, "'||' condition", false);
          const rBoolExpr = bindWorld(rRaw, env, (rc, rt) => ({
            code: rt === "Bool" ? rc : toJsBool(rc, rt, env, expr.right, "'||' condition", false),
            type: "Bool",
          }));
          if (isWorldValType(rBoolExpr.type)) {
            return { code: `(if ${lBool} then (${WORLD_VAR}, true) else ${rBoolExpr.code})`, type: worldValType("Bool") };
          }
          return { code: `(${lBool} || ${rBoolExpr.code})`, type: "Bool" };
        }
        if (lType !== "Bool") fail(expr, `'||' needs Bool operands (got ${leanTypeCode(lType)})`);
        if (isExceptType(rRaw.type)) {
          if (rRaw.type.elem !== "Bool") fail(expr, `'||' needs Bool operands (got Bool and ${leanTypeCode(rRaw.type.elem)})`);
          return { code: `(if ${lCode} then (Except.ok true) else ${rRaw.code})`, type: exceptType("Bool") };
        }
        if (isWorldValType(rRaw.type)) {
          if (rRaw.type.snd !== "Bool") fail(expr, `'||' needs Bool operands (got Bool and ${leanTypeCode(rRaw.type.snd)})`);
          return { code: `(if ${lCode} then (${WORLD_VAR}, true) else ${rRaw.code})`, type: worldValType("Bool") };
        }
        if (rRaw.type !== "Bool") fail(expr, `'||' needs Bool operands (got Bool and ${leanTypeCode(rRaw.type)})`);
        return { code: `(${lCode} || ${rRaw.code})`, type: "Bool" };
      });
    }

    const lRaw = transExpr(expr.left, env, undefined, sctx);
    const rRaw = transExpr(expr.right, env, undefined, sctx);
    return bindExceptList([lRaw, rRaw], env, ([lCode, rCode], [lType, rType]) => {
      const l: TypedExpr = { code: lCode!, type: lType! };
      const r: TypedExpr = { code: rCode!, type: rType! };
      const needInt = (what: string): void => {
        if (isCharCodeType(l.type) || isCharCodeType(r.type)) {
          fail(expr, `${what} on possibly-NaN charCodeAt() value is not supported in the Int subset`);
        }
        if (l.type !== "Int" || r.type !== "Int") fail(expr, `${what} needs Int operands (got ${leanTypeCode(l.type)} and ${leanTypeCode(r.type)})`);
      };
      const cmpCharCode = (leanOp: string): TypedExpr | undefined => {
        const lCc = isCharCodeType(l.type);
        const rCc = isCharCodeType(r.type);
        if (!lCc && !rCc) return undefined;
        if (lCc && rCc) {
          const a = freshVar("ca", env);
          const b = freshVar("cb", env);
          const fallback = leanOp === "≠" ? "true" : "false";
          return { code: `(match ${l.code}, ${r.code} with | some ${a}, some ${b} => decide (${a} ${leanOp} ${b}) | _, _ => ${fallback})`, type: "Bool" };
        }
        if (lCc && r.type === "Int") {
          const a = freshVar("ca", env);
          const fallback = leanOp === "≠" ? "true" : "false";
          return { code: `(match ${l.code} with | some ${a} => decide (${a} ${leanOp} ${r.code}) | none => ${fallback})`, type: "Bool" };
        }
        if (rCc && l.type === "Int") {
          const b = freshVar("cb", env);
          const fallback = leanOp === "≠" ? "true" : "false";
          return { code: `(match ${r.code} with | some ${b} => decide (${l.code} ${leanOp} ${b}) | none => ${fallback})`, type: "Bool" };
        }
        return undefined;
      };
      const cmpJsNum = (opTag: string): TypedExpr | undefined => {
        const lJ = isJsNumType(l.type);
        const rJ = isJsNumType(r.type);
        if (!lJ && !rJ) return undefined;
        const toJ = (side: TypedExpr): string | undefined => {
          if (isJsNumType(side.type)) return side.code;
          if (side.type === "Int") return `(${requireToJsNumParam("Int", "Int")} ${side.code})`;
          return undefined;
        };
        const lc = toJ(l);
        const rc = toJ(r);
        if (!lc || !rc) return undefined;
        const cmpFn = requireJsNumCmpParam(opTag);
        return { code: `(${cmpFn} ${lc} ${rc})`, type: "Bool" };
      };
      const cmpTsErr = (leanOp: "=" | "≠", isStrict: boolean): TypedExpr | undefined => {
        if (l.type !== "TsErr" && r.type !== "TsErr") return undefined;
        if (l.type === "TsErr" && r.type === "TsErr") {
          return fail(expr, "direct equality between two unknown/error values is not supported because JS Error/object identity is by reference");
        }
        if (!isStrict) {
          return fail(expr, "loose equality ('=='/'!=') between unknown/error and primitive is not supported (use '===' / '!==')");
        }
        const errCode = l.type === "TsErr" ? l.code : r.code;
        const prim = l.type === "TsErr" ? r : l;
        if (prim.type === "String" || prim.type === "Int" || prim.type === "Bool") {
          return { code: `(decide (${errCode} ${leanOp} ${liftToTsErr(prim.code, prim.type, expr)}))`, type: "Bool" };
        }
        return fail(expr, `comparing unknown/error value with ${leanTypeCode(prim.type)} is not supported`);
      };
      switch (op) {
        case ts.SyntaxKind.PlusToken:
          if (l.type === "String" && r.type === "String") return { code: `(${l.code} ++ ${r.code})`, type: "String" };
          if (l.type === "String" && isOptionType(r.type) && r.type.elem === "String") {
            const rUndef = Boolean(rRaw.undefOnly || isUndefOnlyExpr(expr.right, env, sctx));
            if (rRaw.nullOnly && !rUndef) return { code: `(${l.code} ++ (Option.getD ${r.code} "null"))`, type: "String" };
            if (rUndef && !rRaw.nullOnly) return { code: `(${l.code} ++ (Option.getD ${r.code} "undefined"))`, type: "String" };
          }
          if (r.type === "String" && isOptionType(l.type) && l.type.elem === "String") {
            const lUndef = Boolean(lRaw.undefOnly || isUndefOnlyExpr(expr.left, env, sctx));
            if (lRaw.nullOnly && !lUndef) return { code: `((Option.getD ${l.code} "null") ++ ${r.code})`, type: "String" };
            if (lUndef && !lRaw.nullOnly) return { code: `((Option.getD ${l.code} "undefined") ++ ${r.code})`, type: "String" };
          }
          needInt("'+'");
          if (inConstTableInit) {
            const lv = evalConstIntExpr(expr.left, currentMod);
            const rv = evalConstIntExpr(expr.right, currentMod);
            if (lv !== undefined && rv !== undefined) {
              const v = evalConstIntExpr(expr, currentMod);
              if (v === undefined) return fail(expr, "constant integer expression overflows JS safe integer range");
              return { code: v < 0 ? `(${v})` : `${v}`, type: "Int" };
            }
          }
          return { code: `(${l.code} + ${r.code})`, type: "Int" };
        case ts.SyntaxKind.MinusToken:
          needInt("'-'");
          if (inConstTableInit) {
            const lv = evalConstIntExpr(expr.left, currentMod);
            const rv = evalConstIntExpr(expr.right, currentMod);
            if (lv !== undefined && rv !== undefined) {
              const v = evalConstIntExpr(expr, currentMod);
              if (v === undefined) return fail(expr, "constant integer expression overflows JS safe integer range");
              return { code: v < 0 ? `(${v})` : `${v}`, type: "Int" };
            }
          }
          return { code: `(${l.code} - ${r.code})`, type: "Int" };
        case ts.SyntaxKind.AsteriskToken:
          needInt("'*'");
          if (inConstTableInit) {
            const lv = evalConstIntExpr(expr.left, currentMod);
            const rv = evalConstIntExpr(expr.right, currentMod);
            if (lv !== undefined && rv !== undefined) {
              const v = evalConstIntExpr(expr, currentMod);
              if (v === undefined) return fail(expr, "constant integer expression overflows JS safe integer range");
              return { code: v < 0 ? `(${v})` : `${v}`, type: "Int" };
            }
          }
          return { code: `(${l.code} * ${r.code})`, type: "Int" };
        case ts.SyntaxKind.AmpersandToken:
        case ts.SyntaxKind.BarToken:
        case ts.SyntaxKind.CaretToken:
        case ts.SyntaxKind.LessThanLessThanToken:
        case ts.SyntaxKind.GreaterThanGreaterThanToken:
        case ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken: {
          const opText = expr.operatorToken.getText(sf);
          needInt(`'${opText}'`);
          if (inConstTableInit) {
            const v = evalConstIntExpr(expr, currentMod);
            if (v !== undefined) return { code: v < 0 ? `(${v})` : `${v}`, type: "Int" };
          }
          return fail(expr, `bitwise operator '${opText}' is only supported on compile-time safe integer constants in const tables`);
        }
        case ts.SyntaxKind.PercentToken: {
          needInt("'%'");
          const dv = literalIntValue(expr.right);
          if (dv === undefined) return fail(expr.right, "'%' needs a nonzero integer-literal divisor in the subset (modelled by tsRem with JS sign-of-dividend semantics)");
          if (dv === 0) return fail(expr.right, "'% 0' is NaN in JS and outside the Int model");
          return { code: `(tsRem ${l.code} ${r.code})`, type: "Int" };
        }
        case ts.SyntaxKind.LessThanToken: {
          if (l.type === "String" && r.type === "String") return { code: `(decide (${l.code} < ${r.code}))`, type: "Bool" };
          const cc = cmpCharCode("<"); if (cc) return cc;
          const jn = cmpJsNum("lt"); if (jn) return jn;
          needInt("'<'"); return { code: `(decide (${l.code} < ${r.code}))`, type: "Bool" };
        }
        case ts.SyntaxKind.LessThanEqualsToken: {
          if (l.type === "String" && r.type === "String") return { code: `(decide (${l.code} ≤ ${r.code}))`, type: "Bool" };
          const cc = cmpCharCode("≤"); if (cc) return cc;
          const jn = cmpJsNum("le"); if (jn) return jn;
          needInt("'<='"); return { code: `(decide (${l.code} ≤ ${r.code}))`, type: "Bool" };
        }
        case ts.SyntaxKind.GreaterThanToken: {
          if (l.type === "String" && r.type === "String") return { code: `(decide (${l.code} > ${r.code}))`, type: "Bool" };
          const cc = cmpCharCode(">"); if (cc) return cc;
          const jn = cmpJsNum("gt"); if (jn) return jn;
          needInt("'>'"); return { code: `(decide (${l.code} > ${r.code}))`, type: "Bool" };
        }
        case ts.SyntaxKind.GreaterThanEqualsToken: {
          if (l.type === "String" && r.type === "String") return { code: `(decide (${l.code} ≥ ${r.code}))`, type: "Bool" };
          const cc = cmpCharCode("≥"); if (cc) return cc;
          const jn = cmpJsNum("ge"); if (jn) return jn;
          needInt("'>='"); return { code: `(decide (${l.code} ≥ ${r.code}))`, type: "Bool" };
        }
        case ts.SyntaxKind.EqualsEqualsToken:
        case ts.SyntaxKind.EqualsEqualsEqualsToken:
        case ts.SyntaxKind.ExclamationEqualsToken:
        case ts.SyntaxKind.ExclamationEqualsEqualsToken: {
          if (l.type === "TsError" || r.type === "TsError") {
            fail(expr, "direct equality on Error objects is not supported because JS Error identity is by reference (compare .name / .message instead)");
          }
          if (typeContainsStatelessRegex(l.type) || typeContainsStatelessRegex(r.type)) {
            fail(expr, "direct equality on RegExp values (or structures containing RegExp) is not supported because JS RegExp identity is by reference");
          }
          const isEq = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken;
          const isStrict = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
          const eqSym = isEq ? "=" : "≠";
          const isPrimValueType = (t: LeanType): boolean => t === "String" || t === "Int" || t === "Bool";
          const typeContainsTypeofUnion = (t: LeanType): boolean => {
            if (typeof t === "string") return false;
            switch (t.kind) {
              case "typeofUnion": return true;
              case "option":
              case "nullish":
              case "list":
              case "jsSet":
              case "async":
              case "except": return typeContainsTypeofUnion(t.elem);
              case "prod": return typeContainsTypeofUnion(t.fst) || typeContainsTypeofUnion(t.snd);
              case "fun": return typeContainsTypeofUnion(t.dom) || typeContainsTypeofUnion(t.cod);
              case "record": return t.fields.some((f) => typeContainsTypeofUnion(f.type));
              case "taggedUnion": return t.branches.some((b) => typeContainsTypeofUnion(b.payload));
              case "outcome": return typeContainsTypeofUnion(t.state) || typeContainsTypeofUnion(t.ret);
              case "tryExcept": return typeContainsTypeofUnion(t.state) || typeContainsTypeofUnion(t.ok);
              default: return false;
            }
          };
          const typeContainsObjectTypeofUnion = (t: LeanType): boolean => {
            if (typeof t === "string") return false;
            switch (t.kind) {
              case "typeofUnion": return t.branches.some((b) => !isPrimValueType(b.type));
              case "option":
              case "nullish":
              case "list":
              case "jsSet":
              case "async":
              case "except": return typeContainsObjectTypeofUnion(t.elem);
              case "prod": return typeContainsObjectTypeofUnion(t.fst) || typeContainsObjectTypeofUnion(t.snd);
              case "fun": return typeContainsObjectTypeofUnion(t.dom) || typeContainsObjectTypeofUnion(t.cod);
              case "record": return t.fields.some((f) => typeContainsObjectTypeofUnion(f.type));
              case "taggedUnion": return t.branches.some((b) => typeContainsObjectTypeofUnion(b.payload));
              case "outcome": return typeContainsObjectTypeofUnion(t.state) || typeContainsObjectTypeofUnion(t.ret);
              case "tryExcept": return typeContainsObjectTypeofUnion(t.state) || typeContainsObjectTypeofUnion(t.ok);
              default: return false;
            }
          };
          const hasTyu = typeContainsTypeofUnion(l.type) || typeContainsTypeofUnion(r.type);
          if (!isStrict && hasTyu) {
            fail(expr, `loose ${isEq ? "equality ('==')" : "inequality ('!=')"} on types containing typeof-discriminated unions is not supported because JS performs cross-type coercion (use '${isEq ? "===" : "!=="}')`);
          }
          const cc = cmpCharCode(eqSym); if (cc) return cc;
          const jn = cmpJsNum(isEq ? (isStrict ? "seq" : "eq") : (isStrict ? "sneq" : "neq")); if (jn) return jn;
          const te = cmpTsErr(eqSym, isStrict); if (te) return te;
          if (isTypeofUnionType(l.type) && !isTypeofUnionType(r.type) && isStrict) {
            if (!isPrimValueType(r.type)) {
              fail(expr, `strict ${isEq ? "equality" : "inequality"} on typeof-discriminated union against non-primitive ${leanTypeCode(r.type)} is not supported (JS compares objects by reference)`);
            }
            const bi = l.type.branches.findIndex((b) => sameLeanType(b.type, r.type));
            if (bi !== -1) {
              return { code: `(decide (${l.code} ${eqSym} ${taggedUnionInj(bi, l.type.branches.length, r.code)}))`, type: "Bool" };
            }
          }
          if (isTypeofUnionType(r.type) && !isTypeofUnionType(l.type) && isStrict) {
            if (!isPrimValueType(l.type)) {
              fail(expr, `strict ${isEq ? "equality" : "inequality"} on typeof-discriminated union against non-primitive ${leanTypeCode(l.type)} is not supported (JS compares objects by reference)`);
            }
            const bi = r.type.branches.findIndex((b) => sameLeanType(b.type, l.type));
            if (bi !== -1) {
              return { code: `(decide (${taggedUnionInj(bi, r.type.branches.length, l.code)} ${eqSym} ${r.code}))`, type: "Bool" };
            }
          }
          if (isOptionType(l.type) && isTypeofUnionType(l.type.elem) && !isOptionType(r.type) && !isTypeofUnionType(r.type) && isStrict) {
            if (!isPrimValueType(r.type)) {
              fail(expr, `strict ${isEq ? "equality" : "inequality"} on optional typeof-discriminated union against non-primitive ${leanTypeCode(r.type)} is not supported (JS compares objects by reference)`);
            }
            const bi = l.type.elem.branches.findIndex((b) => sameLeanType(b.type, r.type));
            if (bi !== -1) {
              return {
                code: `(decide (${l.code} ${eqSym} some ${taggedUnionInj(bi, l.type.elem.branches.length, r.code)}))`,
                type: "Bool",
              };
            }
          }
          if (isOptionType(r.type) && isTypeofUnionType(r.type.elem) && !isOptionType(l.type) && !isTypeofUnionType(l.type) && isStrict) {
            if (!isPrimValueType(l.type)) {
              fail(expr, `strict ${isEq ? "equality" : "inequality"} on optional typeof-discriminated union against non-primitive ${leanTypeCode(l.type)} is not supported (JS compares objects by reference)`);
            }
            const bi = r.type.elem.branches.findIndex((b) => sameLeanType(b.type, l.type));
            if (bi !== -1) {
              return {
                code: `(decide (some ${taggedUnionInj(bi, r.type.elem.branches.length, l.code)} ${eqSym} ${r.code}))`,
                type: "Bool",
              };
            }
          }
          if (typeContainsObjectTypeofUnion(l.type) || typeContainsObjectTypeofUnion(r.type)) {
            fail(expr, `direct ${isEq ? "equality" : "inequality"} on types containing object-bearing typeof-discriminated unions is not supported (JS compares objects by reference)`);
          }
          if (
            hasTyu &&
            !(
              (isTypeofUnionType(l.type) || (isOptionType(l.type) && isTypeofUnionType(l.type.elem))) &&
              (isTypeofUnionType(r.type) || (isOptionType(r.type) && isTypeofUnionType(r.type.elem)))
            )
          ) {
            fail(expr, `direct ${isEq ? "equality" : "inequality"} on composite types containing typeof-discriminated unions is not supported (JS compares objects/arrays by reference)`);
          }
          if (isOptionType(l.type) && !isOptionType(r.type) && sameLeanType(l.type.elem, r.type) && !isFunType(r.type)) {
            return { code: `(decide (${l.code} ${eqSym} some ${r.code}))`, type: "Bool" };
          }
          if (isOptionType(r.type) && !isOptionType(l.type) && sameLeanType(r.type.elem, l.type) && !isFunType(l.type)) {
            return { code: `(decide (some ${l.code} ${eqSym} ${r.code}))`, type: "Bool" };
          }
          if (!sameLeanType(l.type, r.type)) fail(expr, `equality operands must have the same type (got ${leanTypeCode(l.type)} and ${leanTypeCode(r.type)})`);
          const typeContainsJsSet = (t: LeanType): boolean => {
            if (typeof t === "string") return false;
            switch (t.kind) {
              case "jsSet": return true;
              case "option":
              case "nullish":
              case "list":
              case "async":
              case "except": return typeContainsJsSet(t.elem);
              case "prod": return typeContainsJsSet(t.fst) || typeContainsJsSet(t.snd);
              case "fun": return typeContainsJsSet(t.dom) || typeContainsJsSet(t.cod);
              case "record": return t.fields.some((f) => typeContainsJsSet(f.type));
              case "taggedUnion": return t.branches.some((b) => typeContainsJsSet(b.payload));
              case "typeofUnion": return t.branches.some((b) => typeContainsJsSet(b.type));
              default: return false;
            }
          };
          if (typeContainsJsSet(l.type) || typeContainsJsSet(r.type)) {
            fail(expr, "equality on Set values is not supported (JS compares Sets by object reference, not element equality)");
          }
          if (isFunType(l.type)) fail(expr, "equality on functions is not supported");
          return { code: `(decide (${l.code} ${eqSym} ${r.code}))`, type: "Bool" };
        }
        default:
          return fail(expr, `unsupported binary operator '${expr.operatorToken.getText(sf)}'`);
      }
    });
  };

  // ---- loop analysis helpers -----------------------------------------------
  const branchStmts = (s: ts.Statement): ts.Statement[] => (ts.isBlock(s) ? [...s.statements] : [s]);

  const hasReturnStmt = (stmts: readonly ts.Statement[]): boolean => {
    for (const s of stmts) {
      if (ts.isReturnStatement(s)) return true;
      if (ts.isBlock(s) && hasReturnStmt(s.statements)) return true;
      if (ts.isIfStatement(s)) {
        if (hasReturnStmt(branchStmts(s.thenStatement))) return true;
        if (s.elseStatement && hasReturnStmt(branchStmts(s.elseStatement))) return true;
      }
      if (ts.isTryStatement(s)) {
        if (hasReturnStmt(s.tryBlock.statements)) return true;
        if (s.catchClause && hasReturnStmt(s.catchClause.block.statements)) return true;
      }
      if (ts.isSwitchStatement(s)) {
        for (const cl of s.caseBlock.clauses) {
          if (hasReturnStmt(cl.statements)) return true;
        }
      }
      if ((ts.isForStatement(s) || ts.isForOfStatement(s) || ts.isWhileStatement(s)) && hasReturnStmt(branchStmts(s.statement))) {
        return true;
      }
    }
    return false;
  };

  class DirectOptionRetry extends Error {}

  const hasNullishReturn = (stmts: readonly ts.Statement[]): boolean => {
    for (const s of stmts) {
      if (ts.isReturnStatement(s)) {
        const e = s.expression;
        if (
          !e ||
          e.kind === ts.SyntaxKind.NullKeyword ||
          (ts.isIdentifier(e) && e.text === "undefined") ||
          ts.isConditionalExpression(e) ||
          (ts.isBinaryExpression(e) &&
            (e.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken ||
              e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ||
              e.operatorToken.kind === ts.SyntaxKind.BarBarToken))
        ) {
          return true;
        }
      }
      if (ts.isBlock(s) && hasNullishReturn(s.statements)) return true;
      if (ts.isIfStatement(s)) {
        if (hasNullishReturn(branchStmts(s.thenStatement))) return true;
        if (s.elseStatement && hasNullishReturn(branchStmts(s.elseStatement))) return true;
      }
      if (ts.isSwitchStatement(s)) {
        for (const cl of s.caseBlock.clauses) {
          if (hasNullishReturn(cl.statements)) return true;
        }
      }
      if (
        (ts.isForStatement(s) || ts.isForOfStatement(s) || ts.isWhileStatement(s)) &&
        hasReturnStmt(branchStmts(s.statement))
      ) {
        return true;
      }
    }
    return false;
  };

  /** Collect variables from outer `env` mutated by a statement block (loop body).
   *  Also rejects labeled break/continue, throw, and disallowed early return loudly. */
  const collectLoopMutations = (
    bodyStmts: readonly ts.Statement[],
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    loopBound: Set<string>,
    allowReturn = false,
  ): string[] => {
    const mutated = new Set<string>();
    const innerBound = new Set(loopBound);

    const recordStepExprMut = (e: ts.Expression): void => {
      if (ts.isBinaryExpression(e) && isAssignOp(e.operatorToken.kind)) {
        if (
          e.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
          ts.isElementAccessExpression(e.left) &&
          ts.isIdentifier(e.left.expression)
        ) {
          const v = e.left.expression.text;
          if (!innerBound.has(v)) {
            if (!sctx.mutMaps?.has(v)) return fail(e, `cannot mutate '${v}[...]' (must be a local freshly-allocated object map)`);
            mutated.add(v);
          }
          return;
        }
        if (!ts.isIdentifier(e.left)) return fail(e, "only plain variable assignments are supported in loops");
        const v = e.left.text;
        if (!innerBound.has(v)) {
          if (!sctx.mutVars.has(v)) return fail(e, `cannot reassign non-mutable variable '${v}' (declare with 'let' inside the function)`);
          mutated.add(v);
        }
        return;
      }
      if (
        (ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) &&
        (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)
      ) {
        if (!ts.isIdentifier(e.operand)) return fail(e, "++/-- requires a plain variable");
        const v = e.operand.text;
        if (!innerBound.has(v)) {
          if (!sctx.mutVars.has(v)) fail(e, `cannot mutate non-mutable variable '${v}'`);
          mutated.add(v);
        }
        return;
      }
    };

    const checkStmt = (s: ts.Statement): void => {
      if (ts.isEmptyStatement(s)) return;
      if (ts.isBreakStatement(s)) {
        if (s.label) fail(s, "labeled 'break' is not supported in the reproof subset");
        return;
      }
      if (ts.isContinueStatement(s)) {
        if (s.label) fail(s, "labeled 'continue' is not supported in the reproof subset");
        return;
      }
      if (ts.isReturnStatement(s)) {
        if (allowReturn) return;
        fail(s, "early 'return' inside loops is not supported in the reproof subset");
      }
      if (ts.isThrowStatement(s)) {
        fail(s, "'throw' inside loops is not supported in the reproof subset");
      }
      if (ts.isTryStatement(s)) {
        fail(s, "'try'/'catch' inside loops is not yet modelled in the Lean subset");
      }
      if (ts.isBlock(s)) {
        for (const st of s.statements) checkStmt(st);
        return;
      }
      if (ts.isIfStatement(s)) {
        checkStmt(s.thenStatement);
        if (s.elseStatement) checkStmt(s.elseStatement);
        return;
      }
      if (ts.isVariableStatement(s)) {
        for (const d of s.declarationList.declarations) {
          collectBindingNames(d.name, innerBound);
        }
        return;
      }
      if (ts.isForOfStatement(s)) {
        const subBound = new Set(innerBound);
        if (ts.isVariableDeclarationList(s.initializer)) {
          const d = s.initializer.declarations[0];
          if (d) collectBindingNames(d.name, subBound);
        }
        for (const m of collectLoopMutations(branchStmts(s.statement), env, sctx, subBound, allowReturn)) {
          mutated.add(m);
        }
        return;
      }
      if (ts.isForStatement(s)) {
        const subBound = new Set(innerBound);
        if (s.initializer && ts.isVariableDeclarationList(s.initializer)) {
          for (const d of s.initializer.declarations) {
            if (ts.isIdentifier(d.name)) subBound.add(d.name.text);
          }
        } else if (s.incrementor) {
          recordStepExprMut(s.incrementor);
        }
        for (const m of collectLoopMutations(branchStmts(s.statement), env, sctx, subBound, allowReturn)) {
          mutated.add(m);
        }
        return;
      }
      if (ts.isWhileStatement(s)) {
        for (const m of collectLoopMutations(branchStmts(s.statement), env, sctx, new Set(innerBound), allowReturn)) {
          mutated.add(m);
        }
        return;
      }
      if (ts.isExpressionStatement(s)) {
        const e = s.expression;
        // x = ..., x += ..., x -= ..., x *= ...
        if (ts.isBinaryExpression(e) && isAssignOp(e.operatorToken.kind)) {
          recordStepExprMut(e);
          return;
        }
        // x++, ++x, x--, --x
        if (
          (ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) &&
          (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)
        ) {
          recordStepExprMut(e);
          return;
        }
        // arr.push(val) / arr.sort(cmp)
        if (
          ts.isCallExpression(e) &&
          ts.isPropertyAccessExpression(e.expression) &&
          !e.expression.questionDotToken &&
          (e.expression.name.text === "push" || e.expression.name.text === "sort") &&
          ts.isIdentifier(e.expression.expression)
        ) {
          const v = e.expression.expression.text;
          const m = e.expression.name.text;
          if (!innerBound.has(v)) {
            if (m === "sort") {
              if (!sctx.unaliasedArrays?.has(v)) {
                fail(e, `cannot call '${v}.sort()' on a parameter, non-local, or aliased array (would mutate shared array)`);
              }
            } else if (!sctx.mutArrays.has(v)) {
              fail(e, `cannot call '${v}.push()' on a parameter or non-local array (would mutate caller's array)`);
            }
            mutated.add(v);
          }
          return;
        }
        // World-threaded expression statement inside a loop (e.g. `impHelper(x);` or `obj[k];`)
        if (sctx.canUseWorldState) {
          if (ts.isElementAccessExpression(e)) {
            mutated.add(WORLD_VAR);
            return;
          }
          if (ts.isCallExpression(e) && ts.isIdentifier(e.expression) && !innerBound.has(e.expression.text)) {
            const res = resolveIdentInMod(currentMod, e.expression.text, e.expression);
            if (res?.kind === "fn" && sigs.get(res.canon)?.usesWorldState) {
              mutated.add(WORLD_VAR);
              return;
            }
          }
        }
        fail(s, "unsupported expression statement inside loop (only assignments, ++/--, and local arr.push() are supported)");
      }
      if (ts.isSwitchStatement(s)) {
        for (const cl of s.caseBlock.clauses) {
          const unwrap = (sts: readonly ts.Statement[]): readonly ts.Statement[] =>
            sts.length === 1 && ts.isBlock(sts[0]!) ? unwrap(sts[0]!.statements) : sts;
          for (const st of unwrap(cl.statements)) {
            checkStmt(st);
          }
        }
        return;
      }
      fail(s, "unsupported statement inside loop");
    };

    for (const s of bodyStmts) checkStmt(s);

    // Check if the loop body reads `TsOpaque_any[str]` or calls any world-threaded helper;
    // if so, thread `WORLD_VAR` through the loop's `List.foldl` state so reads/calls cannot be reordered/dropped.
    if (sctx.canUseWorldState && !mutated.has(WORLD_VAR)) {
      const typeHasAny = (t: LeanType): boolean => {
        if (typeof t === "string") return false;
        if (t.kind === "opaque") return t.name === "any";
        if (t.kind === "prod") return typeHasAny(t.fst) || typeHasAny(t.snd);
        if (t.kind === "fun") return typeHasAny(t.dom) || typeHasAny(t.cod);
        if (t.kind === "list" || t.kind === "option" || t.kind === "nullish" || t.kind === "async" || t.kind === "except") return typeHasAny(t.elem);
        if (t.kind === "record") return t.fields.some((f) => typeHasAny(f.type));
        if (t.kind === "taggedUnion") return t.branches.some((b) => typeHasAny(b.payload));
        if (t.kind === "typeofUnion") return t.branches.some((b) => typeHasAny(b.type));
        return false;
      };
      const envHasAny = [...env.values()].some(typeHasAny);
      let usesWorld = false;
      const scanWorld = (n: ts.Node): void => {
        if (usesWorld) return;
        if (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return;
        if (ts.isElementAccessExpression(n) && !n.questionDotToken && envHasAny) {
          if (ts.isIdentifier(n.expression)) {
            const et = env.get(n.expression.text);
            if (et && isOpaqueType(et) && et.name === "any") {
              usesWorld = true;
              return;
            }
          } else {
            usesWorld = true;
            return;
          }
        }
        if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && !innerBound.has(n.expression.text)) {
          const res = resolveIdentInMod(currentMod, n.expression.text, n.expression);
          if (res?.kind === "fn" && sigs.get(res.canon)?.usesWorldState) {
            usesWorld = true;
            return;
          }
          if (res?.kind === "library") {
            const cacheKey = `${currentMod.dir}\0${res.spec}\0${res.exportedName}`;
            let isDtsWorld = dtsWorldLibCache.get(cacheKey);
            if (isDtsWorld === undefined) {
              const dtsHit = resolvePackageDtsExport(typeLoader, currentMod.dir, res.spec, res.exportedName);
              isDtsWorld = dtsHit?.kind === "function";
              if (isDtsWorld) {
                // Only mark world-using if inferlib does not handle this library function purely.
                try {
                  inferLibraryFunction(res.spec, res.exportedName, n.arguments.map(() => "String"), dirname(resolve(fileName)));
                  isDtsWorld = false;
                } catch {
                  isDtsWorld = true;
                }
              }
              dtsWorldLibCache.set(cacheKey, isDtsWorld);
            }
            if (isDtsWorld) {
              usesWorld = true;
              return;
            }
          }
        }
        ts.forEachChild(n, scanWorld);
      };
      for (const s of bodyStmts) scanWorld(s);
      if (usesWorld) {
        markWorldUsed();
        mutated.add(WORLD_VAR);
      }
    }
    return [...mutated].sort();
  };

  const isAssignOp = (k: ts.SyntaxKind): boolean =>
    k === ts.SyntaxKind.EqualsToken ||
    k === ts.SyntaxKind.PlusEqualsToken ||
    k === ts.SyntaxKind.MinusEqualsToken ||
    k === ts.SyntaxKind.AsteriskEqualsToken;

  /** Check if `idxName` appears in `stmts` ONLY as `arrName[idxName]`, never bare or written to. */
  const onlyIndexedAccess = (stmts: readonly ts.Statement[], arrName: string, idxName: string): boolean => {
    let ok = true;
    const walk = (n: ts.Node): void => {
      if (!ok) return;
      if (ts.isIdentifier(n) && n.text === idxName) {
        const p = n.parent;
        if (
          p &&
          ts.isElementAccessExpression(p) &&
          p.argumentExpression === n &&
          ts.isIdentifier(p.expression) &&
          p.expression.text === arrName
        ) {
          return;
        }
        ok = false;
        return;
      }
      n.forEachChild(walk);
    };
    for (const s of stmts) walk(s);
    return ok;
  };

  const referencesIdent = (node: ts.Node, name: string): boolean => {
    let found = false;
    const walk = (n: ts.Node): void => {
      if (found) return;
      if (
        ts.isIdentifier(n) && n.text === name &&
        !(n.parent && ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)
      ) {
        found = true;
        return;
      }
      n.forEachChild(walk);
    };
    walk(node);
    return found;
  };

  /** Detect `new Array(countExpr)`. */
  const parseNewArrayCount = (expr: ts.Expression): ts.Expression | undefined => {
    if (
      ts.isNewExpression(expr) &&
      ts.isIdentifier(expr.expression) &&
      expr.expression.text === "Array" &&
      expr.arguments?.length === 1
    ) {
      return expr.arguments[0]!;
    }
    return undefined;
  };

  /** Detect `arr[idxName] = fillExpr` as a single-statement loop body. */
  const parseIndexedFillBody = (
    stmts: readonly ts.Statement[],
    arrName: string,
    idxName: string,
  ): ts.Expression | undefined => {
    if (stmts.length !== 1) return undefined;
    const s = stmts[0]!;
    if (!ts.isExpressionStatement(s)) return undefined;
    const e = s.expression;
    if (!ts.isBinaryExpression(e) || e.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return undefined;
    if (!ts.isElementAccessExpression(e.left)) return undefined;
    if (!ts.isIdentifier(e.left.expression) || e.left.expression.text !== arrName) return undefined;
    if (!ts.isIdentifier(e.left.argumentExpression) || e.left.argumentExpression.text !== idxName) return undefined;
    if (referencesIdent(e.right, arrName)) return undefined;
    return e.right;
  };

  /** Detect `isPromise(x)` or `!isPromise(x)` for TsAsync narrowing. */
  const parseIsPromiseCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
  ): { varName: string; negated: boolean; innerType: LeanType } | undefined => {
    let c = ts.isParenthesizedExpression(cond) ? cond.expression : cond;
    let negated = false;
    if (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken) {
      negated = true;
      c = ts.isParenthesizedExpression(c.operand) ? c.operand.expression : c.operand;
    }
    if (
      ts.isCallExpression(c) &&
      ts.isIdentifier(c.expression) &&
      c.expression.text === "isPromise" &&
      c.arguments.length === 1 &&
      ts.isIdentifier(c.arguments[0]!)
    ) {
      const varName = c.arguments[0]!.text;
      const t = env.get(varName);
      if (t && isAsyncType(t)) return { varName, negated, innerType: t.elem };
    }
    return undefined;
  };

  /** Detect `x === null` / `x !== null` / `x === undefined` / `x !== undefined` /
   *  `x === null || x === undefined` / `x !== null && x !== undefined` for Option narrowing. */
  const parseNullCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
  ): { varName: string; isNullCheck: boolean; innerType: LeanType } | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    if (!ts.isBinaryExpression(c)) return undefined;
    const op = c.operatorToken.kind;
    if (op === ts.SyntaxKind.BarBarToken || op === ts.SyntaxKind.AmpersandAmpersandToken) {
      const l = parseNullCheck(c.left, env);
      const r = parseNullCheck(c.right, env);
      if (l && r && l.varName === r.varName && l.isNullCheck === r.isNullCheck) {
        if ((op === ts.SyntaxKind.BarBarToken && l.isNullCheck) || (op === ts.SyntaxKind.AmpersandAmpersandToken && !l.isNullCheck)) {
          return l;
        }
      }
      return undefined;
    }
    const isEq = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken;
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    if (!isEq && !isNeq) return undefined;
    let id: ts.Identifier | undefined;
    if (ts.isIdentifier(c.left) && isNullOrUndefinedExpr(c.right)) id = c.left;
    else if (ts.isIdentifier(c.right) && isNullOrUndefinedExpr(c.left)) id = c.right;
    if (!id) return undefined;
    const t = env.get(id.text);
    if (!t || !isOptionType(t)) return undefined;
    if (isOpaqueType(t.elem) && (t.elem.name === "unknown" || t.elem.name === "any")) return undefined;
    return { varName: id.text, isNullCheck: isEq, innerType: t.elem };
  };

  /** Detect explicit null checks or bare `x` / `!x` on an immutable always-truthy Option. */
  const parseNullOrAlwaysTruthyCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    mutVars: ReadonlySet<string>,
  ): { varName: string; isNullCheck: boolean; innerType: LeanType } | undefined => {
    const nc = parseNullCheck(cond, env);
    if (nc) return nc;
    const tc = parseTruthyOptionCheck(cond, env, mutVars);
    if (tc && tc.guardKind === "truthy" && isAlwaysTruthyType(tc.innerType)) {
      return { varName: tc.varName, isNullCheck: tc.negated, innerType: tc.innerType };
    }
    return undefined;
  };

  /** Detect nullish checks (`r.alt !== null`, `rule[2] === null`) or always-truthy bare checks
   *  (`r.alt`, `!r.alt`, `rule[2]`) on immutable record property paths or tuple element accesses. */
  const parsePropNullOrTruthyCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    allowTruthy: boolean,
  ): { pathKey: string; targetCode: string; innerType: LeanType; isNullCheck: boolean } | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    let targetNode: ts.Expression | undefined;
    let isNullCheck = false;
    let viaTruthy = false;
    if (ts.isBinaryExpression(c)) {
      const op = c.operatorToken.kind;
      const isEq = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken;
      const isNeq = op === ts.SyntaxKind.ExclamationEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
      if (isEq || isNeq) {
        if (isNullOrUndefinedExpr(c.right) && !isNullOrUndefinedExpr(c.left)) {
          targetNode = c.left;
          isNullCheck = isEq;
        } else if (isNullOrUndefinedExpr(c.left) && !isNullOrUndefinedExpr(c.right)) {
          targetNode = c.right;
          isNullCheck = isEq;
        }
      }
    } else if (allowTruthy) {
      let neg = false;
      let inner = c;
      while (ts.isPrefixUnaryExpression(inner) && inner.operator === ts.SyntaxKind.ExclamationToken) {
        neg = !neg;
        inner = inner.operand;
        while (ts.isParenthesizedExpression(inner)) inner = inner.expression;
      }
      targetNode = inner;
      isNullCheck = neg;
      viaTruthy = true;
    }
    if (!targetNode) return undefined;
    while (ts.isParenthesizedExpression(targetNode)) targetNode = targetNode.expression;
    let pathKey: string | undefined;
    if (ts.isPropertyAccessExpression(targetNode)) {
      pathKey = immutablePropPathKey(targetNode, sctx.mutVars);
    } else if (ts.isElementAccessExpression(targetNode)) {
      pathKey = immutableIndexPathKey(targetNode, sctx.mutVars, sctx.mutArrays);
    }
    if (!pathKey || sctx.narrowedProps?.has(pathKey)) return undefined;
    const savedAbs = currentAbstracts ? new Map(currentAbstracts) : undefined;
    const savedWorld = currentWorldUsedRef?.used;
    let tRaw: TypedExpr | undefined;
    try {
      tRaw = transExpr(targetNode, env, undefined, sctx);
    } catch {
      tRaw = undefined;
    } finally {
      if (!tRaw) {
        if (savedAbs && currentAbstracts) {
          currentAbstracts.clear();
          for (const [k, v] of savedAbs) currentAbstracts.set(k, v);
        }
        if (currentWorldUsedRef && savedWorld !== undefined) currentWorldUsedRef.used = savedWorld;
      }
    }
    if (!tRaw || isExceptType(tRaw.type) || isWorldValType(tRaw.type) || !isOptionType(tRaw.type)) {
      if (savedAbs && currentAbstracts) {
        currentAbstracts.clear();
        for (const [k, v] of savedAbs) currentAbstracts.set(k, v);
      }
      if (currentWorldUsedRef && savedWorld !== undefined) currentWorldUsedRef.used = savedWorld;
      return undefined;
    }
    const innerType = tRaw.type.elem;
    if (isOpaqueType(innerType) && (innerType.name === "unknown" || innerType.name === "any")) return undefined;
    if (viaTruthy && !isAlwaysTruthyType(innerType)) return undefined;
    return { pathKey, targetCode: tRaw.code, innerType, isNullCheck };
  };

  interface NullishUndefCheckInfo {
    kind: "var" | "prop";
    varName?: string;
    pathKey?: string;
    targetCode: string;
    elemType: LeanType;
    /** "undef": strict `=== undefined`/`!== undefined`; "null": strict `=== null`/`!== null`; "both": loose `== null`/`!= null`. */
    matchKind: "undef" | "null" | "both";
    isEq: boolean;
  }

  /** Detect `x === undefined` / `opts.x === undefined` / `x === null` / `x == null`
   *  (and negated forms) on an immutable `TsNullish T` binding or property path. */
  const parseNullishUndefCheck = (
    cond: ts.Expression,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
  ): NullishUndefCheckInfo | undefined => {
    let c = cond;
    while (ts.isParenthesizedExpression(c)) c = c.expression;
    if (!ts.isBinaryExpression(c)) return undefined;
    const op = c.operatorToken.kind;
    const isStrictEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken;
    const isStrictNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    const isLooseEq = op === ts.SyntaxKind.EqualsEqualsToken;
    const isLooseNeq = op === ts.SyntaxKind.ExclamationEqualsToken;
    if (!isStrictEq && !isStrictNeq && !isLooseEq && !isLooseNeq) return undefined;
    const isEq = isStrictEq || isLooseEq;
    let targetNode: ts.Expression | undefined;
    let nullishSide: ts.Expression | undefined;
    if (isNullOrUndefinedExpr(c.right) && !isNullOrUndefinedExpr(c.left)) {
      targetNode = c.left;
      nullishSide = c.right;
    } else if (isNullOrUndefinedExpr(c.left) && !isNullOrUndefinedExpr(c.right)) {
      targetNode = c.right;
      nullishSide = c.left;
    }
    if (!targetNode || !nullishSide) return undefined;
    while (ts.isParenthesizedExpression(targetNode)) targetNode = targetNode.expression;
    const matchKind: "undef" | "null" | "both" =
      isLooseEq || isLooseNeq ? "both" : isUndefinedExpr(nullishSide) ? "undef" : "null";

    if (ts.isIdentifier(targetNode) && !sctx.mutVars.has(targetNode.text)) {
      const t = env.get(targetNode.text);
      if (t && isNullishType(t)) {
        return {
          kind: "var",
          varName: targetNode.text,
          targetCode: leanIdent(targetNode.text),
          elemType: t.elem,
          matchKind,
          isEq,
        };
      }
      return undefined;
    }
    if (ts.isPropertyAccessExpression(targetNode)) {
      const pathKey = immutablePropPathKey(targetNode, sctx.mutVars);
      if (!pathKey || sctx.narrowedProps?.has(pathKey)) return undefined;
      const savedAbs = currentAbstracts ? new Map(currentAbstracts) : undefined;
      const savedWorld = currentWorldUsedRef?.used;
      let tRaw: TypedExpr | undefined;
      try {
        tRaw = transExpr(targetNode, env, undefined, sctx);
      } catch {
        tRaw = undefined;
      } finally {
        if (!tRaw) {
          if (savedAbs && currentAbstracts) {
            currentAbstracts.clear();
            for (const [k, v] of savedAbs) currentAbstracts.set(k, v);
          }
          if (currentWorldUsedRef && savedWorld !== undefined) currentWorldUsedRef.used = savedWorld;
        }
      }
      if (!tRaw || isExceptType(tRaw.type) || isWorldValType(tRaw.type) || !isNullishType(tRaw.type)) {
        if (savedAbs && currentAbstracts) {
          currentAbstracts.clear();
          for (const [k, v] of savedAbs) currentAbstracts.set(k, v);
        }
        if (currentWorldUsedRef && savedWorld !== undefined) currentWorldUsedRef.used = savedWorld;
        return undefined;
      }
      return {
        kind: "prop",
        pathKey,
        targetCode: tRaw.code,
        elemType: tRaw.type.elem,
        matchKind,
        isEq,
      };
    }
    return undefined;
  };

  const emitNullishUndefBranch = (
    info: NullishUndefCheckInfo,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    at: ts.Node,
    what: string,
    buildThen: (armEnv: Map<string, LeanType>, armCtx: StmtCtx) => TypedExpr,
    buildElse: (armEnv: Map<string, LeanType>, armCtx: StmtCtx, thenType: LeanType) => TypedExpr,
  ): TypedExpr => {
    const narrowedType: LeanType = info.matchKind === "both" ? info.elemType : optionType(info.elemType);
    const bVar = info.kind === "var" ? leanIdent(info.varName!) : freshVar("optProp", env);
    const narrowEnv = new Map(env);
    let narrowCtx: StmtCtx = sctx;
    if (info.kind === "var") {
      narrowEnv.set(info.varName!, narrowedType);
      if (info.matchKind === "undef") {
        narrowCtx = {
          ...sctx,
          nullOnlyVars: new Set([...(sctx.nullOnlyVars ?? []), info.varName!]),
          undefOnlyVars: new Set([...(sctx.undefOnlyVars ?? [])].filter((x) => x !== info.varName)),
        };
      } else if (info.matchKind === "null") {
        narrowCtx = {
          ...sctx,
          undefOnlyVars: new Set([...(sctx.undefOnlyVars ?? []), info.varName!]),
          nullOnlyVars: new Set([...(sctx.nullOnlyVars ?? [])].filter((x) => x !== info.varName)),
        };
      }
    } else {
      const nextNarrow = new Map(sctx.narrowedProps ?? []);
      nextNarrow.set(info.pathKey!, { code: bVar, type: narrowedType });
      narrowCtx = { ...sctx, narrowedProps: nextNarrow };
    }
    const thenRaw = buildThen(info.isEq ? new Map(env) : narrowEnv, info.isEq ? sctx : narrowCtx);
    const elseRaw = buildElse(info.isEq ? narrowEnv : new Map(env), info.isEq ? narrowCtx : sctx, thenRaw.type);
    const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, at, what);
    const eqCode = info.isEq ? thenT.code : elseT.code;
    const neqCode = info.isEq ? elseT.code : thenT.code;
    const v = freshVar("nullishV", env);
    if (info.matchKind === "both") {
      const valArm =
        info.kind === "var"
          ? `(let ${bVar} : ${leanTypeCode(info.elemType)} := ${v}; ${neqCode})`
          : `(let ${bVar} : ${leanTypeCode(info.elemType)} := ${v}; ${neqCode})`;
      return {
        code: `(match ${info.targetCode} with | TsNullish.val ${v} => ${valArm} | TsNullish.nullVal => ${eqCode} | TsNullish.undefVal => ${eqCode})`,
        type: thenT.type,
      };
    }
    const optTy = leanTypeCode(optionType(info.elemType));
    const valArm = `(let ${bVar} : ${optTy} := some ${v}; ${neqCode})`;
    const otherNullArm = `(let ${bVar} : ${optTy} := none; ${neqCode})`;
    if (info.matchKind === "undef") {
      return {
        code: `(match ${info.targetCode} with | TsNullish.val ${v} => ${valArm} | TsNullish.nullVal => ${otherNullArm} | TsNullish.undefVal => ${eqCode})`,
        type: thenT.type,
      };
    }
    return {
      code: `(match ${info.targetCode} with | TsNullish.val ${v} => ${valArm} | TsNullish.nullVal => ${eqCode} | TsNullish.undefVal => ${otherNullArm})`,
      type: thenT.type,
    };
  };

  // ---- try/catch statement analysis helpers --------------------------------
  const alwaysTerminates = (stmts: readonly ts.Statement[]): boolean => {
    for (const s of stmts) {
      if (ts.isReturnStatement(s) || ts.isThrowStatement(s)) return true;
      if (ts.isBlock(s) && alwaysTerminates(s.statements)) return true;
      if (ts.isIfStatement(s) && s.elseStatement) {
        if (alwaysTerminates(branchStmts(s.thenStatement)) && alwaysTerminates(branchStmts(s.elseStatement))) {
          return true;
        }
      }
      if (ts.isTryStatement(s) && s.catchClause) {
        if (alwaysTerminates(s.tryBlock.statements) && alwaysTerminates(s.catchClause.block.statements)) {
          return true;
        }
      }
    }
    return false;
  };

  /** Collect outer `let` variables / local arrays mutated inside a `try` block (without crossing nested functions). */
  const collectTryMutations = (
    stmts: readonly ts.Statement[],
    env: Map<string, LeanType>,
    sctx: StmtCtx,
  ): string[] => {
    const mutated = new Set<string>();
    const walk = (n: ts.Node, shadowed: ReadonlySet<string>): void => {
      if (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return;
      if (ts.isVariableStatement(n)) {
        const nextShadowed = new Set(shadowed);
        for (const d of n.declarationList.declarations) {
          if (d.initializer) walk(d.initializer, shadowed);
          if (ts.isIdentifier(d.name)) nextShadowed.add(d.name.text);
        }
        return;
      }
      if (ts.isBinaryExpression(n) && isAssignOp(n.operatorToken.kind)) {
        if (ts.isIdentifier(n.left)) {
          const v = n.left.text;
          if (!shadowed.has(v) && env.has(v) && sctx.mutVars.has(v)) mutated.add(v);
        }
        walk(n.right, shadowed);
        return;
      }
      if (
        (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) &&
        (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
      ) {
        if (ts.isIdentifier(n.operand)) {
          const v = n.operand.text;
          if (!shadowed.has(v) && env.has(v) && sctx.mutVars.has(v)) mutated.add(v);
        }
        return;
      }
      if (
        ts.isCallExpression(n) &&
        ts.isPropertyAccessExpression(n.expression) &&
        (n.expression.name.text === "push" || n.expression.name.text === "splice") &&
        ts.isIdentifier(n.expression.expression)
      ) {
        const v = n.expression.expression.text;
        if (!shadowed.has(v) && env.has(v) && sctx.mutArrays.has(v)) mutated.add(v);
      }
      if (ts.isBlock(n)) {
        const blockShadowed = new Set(shadowed);
        for (const st of n.statements) {
          if (ts.isVariableStatement(st)) {
            for (const d of st.declarationList.declarations) {
              if (d.initializer) walk(d.initializer, blockShadowed);
              if (ts.isIdentifier(d.name)) blockShadowed.add(d.name.text);
            }
          } else {
            walk(st, blockShadowed);
          }
        }
        return;
      }
      n.forEachChild((c) => walk(c, shadowed));
    };
    const topShadowed = new Set<string>();
    for (const st of stmts) {
      if (ts.isVariableStatement(st)) {
        for (const d of st.declarationList.declarations) {
          if (d.initializer) walk(d.initializer, topShadowed);
          if (ts.isIdentifier(d.name)) topShadowed.add(d.name.text);
        }
      } else {
        walk(st, topShadowed);
      }
    }
    return [...mutated].sort();
  };

  const stateTupleExpr = (stateVars: string[]): string =>
    stateVars.length === 0 ? "()" : tupleExpr(stateVars.map((v) => leanIdent(v)));

  const wrapStmtReturn = (val: TypedExpr, sctx: StmtCtx): TypedExpr => {
    if (sctx.tryTarget) {
      if (sctx.tryTarget.mode === "direct") {
        if (sctx.tryTarget.stateVars.length > 0) {
          return { code: `(Except.ok ${val.code})`, type: tryExceptType(sctx.tryTarget.stateType, val.type) };
        }
        return { code: `(Except.ok ${val.code})`, type: exceptType(val.type) };
      }
      if (sctx.tryTarget.mode === "outcome") {
        return { code: `(TsOutcome.ret ${val.code})`, type: outcomeType(sctx.tryTarget.stateType, val.type) };
      }
    }
    if (sctx.inExcept) {
      return { code: `(Except.ok ${val.code})`, type: exceptType(val.type), ...(val.undefOnly ? { undefOnly: true } : {}) };
    }
    return val;
  };

  const wrapStmtThrow = (errCode: string, sctx: StmtCtx): TypedExpr => {
    if (sctx.tryTarget) {
      if (sctx.tryTarget.mode === "direct") {
        if (sctx.tryTarget.stateVars.length > 0) {
          const st = stateTupleExpr(sctx.tryTarget.stateVars);
          return { code: `(Except.error (${st}, ${errCode}))`, type: tryExceptType(sctx.tryTarget.stateType, sctx.tryTarget.retType) };
        }
        return { code: `(Except.error ${errCode})`, type: exceptType(sctx.tryTarget.retType) };
      }
      if (sctx.tryTarget.mode === "fallOnly") {
        if (sctx.tryTarget.stateVars.length > 0) {
          const st = stateTupleExpr(sctx.tryTarget.stateVars);
          return { code: `(Except.error (${st}, ${errCode}))`, type: tryExceptType(sctx.tryTarget.stateType, sctx.tryTarget.stateType) };
        }
        return { code: `(Except.error ${errCode})`, type: exceptType("Unit") };
      }
      const st = stateTupleExpr(sctx.tryTarget.stateVars);
      return { code: `(TsOutcome.err ${st} ${errCode})`, type: outcomeType(sctx.tryTarget.stateType, sctx.tryTarget.retType) };
    }
    const expInner = sctx.expectedReturn && isExceptType(sctx.expectedReturn)
      ? sctx.expectedReturn.elem
      : sctx.expectedReturn ?? neverType;
    return { code: `(Except.error ${errCode})`, type: exceptType(expInner) };
  };

  const bindStmtExcept = (
    e: TypedExpr,
    env: Map<string, LeanType>,
    sctx: StmtCtx,
    at: ts.Node,
    loopStateVars: string[] | undefined,
    cont: (vCode: string, vType: LeanType) => TypedExpr,
  ): TypedExpr => {
    if (isWorldExceptType(e.type)) {
      if (loopStateVars) {
        return fail(at, "throwing calls inside loops are not yet modelled in the Lean subset");
      }
      if (!sctx.inExcept || sctx.tryTarget) {
        return fail(at, "world-threaded throwing calls are not supported inside try/catch blocks");
      }
      const exInner = e.type.snd as ExceptLeanType;
      const p = freshVar("wRes", env);
      const errV = freshVar("exErr", env);
      const okV = freshVar("exVal", env);
      const okBranch = liftToWorldExcept(cont(okV, exInner.elem));
      return {
        code: `(let ${p} : ${leanTypeCode(e.type)} := ${e.code}; let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := ${p}.1; match ${p}.2 with | .error ${errV} => (${WORLD_VAR}, Except.error ${errV}) | .ok ${okV} => ${okBranch.code})`,
        type: okBranch.type,
        ...(okBranch.undefOnly ? { undefOnly: true } : {}),
      };
    }
    if (isWorldValType(e.type)) {
      const p = freshVar("wRes", env);
      const v = freshVar("wVal", env);
      const inner = cont(v, e.type.snd);
      const wrapped = loopStateVars ? inner : liftToWorldVal(inner);
      return {
        code: `(let ${p} : ${leanTypeCode(e.type)} := ${e.code}; let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := ${p}.1; let ${v} : ${leanTypeCode(e.type.snd)} := ${p}.2; ${wrapped.code})`,
        type: wrapped.type,
      };
    }
    if (!isExceptType(e.type)) return cont(e.code, e.type);
    if (loopStateVars) {
      return fail(at, "throwing calls inside loops are not yet modelled in the Lean subset");
    }
    if (!sctx.inExcept) {
      return fail(at, "throwing expression used outside an exception-tracked context");
    }
    const v = freshVar("exVal", env);
    const okBranch = cont(v, e.type.elem);
    if (!sctx.tryTarget || (sctx.tryTarget.mode === "direct" && sctx.tryTarget.stateVars.length === 0)) {
      if (isWorldValType(okBranch.type)) {
        const errV = freshVar("exErr", env);
        const wrappedOk = liftToWorldExcept(okBranch);
        return {
          code: `(match ${e.code} with | .error ${errV} => (${WORLD_VAR}, Except.error ${errV}) | .ok ${v} => ${wrappedOk.code})`,
          type: wrappedOk.type,
          ...(okBranch.undefOnly ? { undefOnly: true } : {}),
        };
      }
      if (okBranch.code === `(Except.ok ${v})` && isExceptType(okBranch.type) && sameLeanType(okBranch.type.elem, e.type.elem)) {
        return e;
      }
      return {
        code: `(Except.bind ${e.code} (fun (${v} : ${leanTypeCode(e.type.elem)}) => ${okBranch.code}))`,
        type: okBranch.type,
        ...(okBranch.undefOnly ? { undefOnly: true } : {}),
      };
    }
    const errV = freshVar("exErr", env);
    const errBranch = wrapStmtThrow(errV, sctx);
    const [okU, errU] = unifyBranches(okBranch, errBranch, at, "exception propagation");
    return {
      code: `(match ${e.code} with | .error ${errV} => ${errU.code} | .ok ${v} => ${okU.code})`,
      type: okU.type,
    };
  };

  // ---- statement-list translation ------------------------------------------
  const emitLoopStateTuple = (
    envIn: Map<string, LeanType>,
    sctx: StmtCtx,
    loopStateVars: string[],
    mode: "continue" | "break" | { returnCode: string },
  ): TypedExpr => {
    const codes = loopStateVars.map((v) => {
      if (sctx.earlyReturn && v === sctx.earlyReturn.retVar) {
        return typeof mode === "object" ? mode.returnCode : "none";
      }
      if (sctx.loopBreak && v === sctx.loopBreak.brkVar) {
        return mode === "continue" ? "false" : "true";
      }
      if (mode === "continue" && sctx.loopContinueStep && v === sctx.loopContinueStep.varName) {
        return sctx.loopContinueStep.delta === 1 ? `(${leanIdent(v)} + 1)` : `(${leanIdent(v)} - 1)`;
      }
      return leanIdent(v);
    });
    const types = loopStateVars.map((v) => envIn.get(v)!);
    const t = types.length === 1 ? types[0]! : tupleType(types);
    return { code: tupleExpr(codes), type: t };
  };

  /** Check if a local lexical variable `name` is reassigned (or if `eval` appears)
   *  in `declsAfter` / `stmtsAfter`, respecting inner lexical shadowing. */
  const scanLocalVarWrite = (
    name: string,
    declsAfter: readonly ts.VariableDeclaration[],
    stmtsAfter: readonly ts.Statement[],
    includeMemberMutation: boolean,
  ): boolean => {
    let written = false;
    const markTarget = (node: ts.Node, isDirectBindingWrite: boolean): void => {
      if (written) return;
      if (ts.isIdentifier(node)) {
        if (node.text === name && (isDirectBindingWrite || includeMemberMutation)) written = true;
      } else if (ts.isParenthesizedExpression(node) || ts.isNonNullExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
        markTarget(node.expression, isDirectBindingWrite);
      } else if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
        if (includeMemberMutation) markTarget(node.expression, false);
      } else if (ts.isArrayLiteralExpression(node)) {
        for (const el of node.elements) {
          if (ts.isSpreadElement(el)) markTarget(el.expression, isDirectBindingWrite);
          else if (ts.isBinaryExpression(el) && el.operatorToken.kind === ts.SyntaxKind.EqualsToken) markTarget(el.left, isDirectBindingWrite);
          else markTarget(el, isDirectBindingWrite);
        }
      } else if (ts.isObjectLiteralExpression(node)) {
        for (const p of node.properties) {
          if (ts.isShorthandPropertyAssignment(p)) {
            if (p.name.text === name && (isDirectBindingWrite || includeMemberMutation)) written = true;
          } else if (ts.isPropertyAssignment(p)) {
            if (ts.isBinaryExpression(p.initializer) && p.initializer.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
              markTarget(p.initializer.left, isDirectBindingWrite);
            } else {
              markTarget(p.initializer, isDirectBindingWrite);
            }
          } else if (ts.isSpreadAssignment(p)) {
            markTarget(p.expression, isDirectBindingWrite);
          }
        }
      }
    };
    const walkBindingExprs = (b: ts.BindingName): void => {
      if (written || ts.isIdentifier(b)) return;
      for (const el of b.elements) {
        if (ts.isOmittedExpression(el)) continue;
        if (el.propertyName && ts.isComputedPropertyName(el.propertyName)) walk(el.propertyName.expression);
        if (el.initializer) walk(el.initializer);
        walkBindingExprs(el.name);
      }
    };
    const walk = (n: ts.Node): void => {
      if (written) return;
      if (ts.isFunctionLike(n)) {
        const innerBound = new Set<string>();
        if ((ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n)) && n.name) innerBound.add(n.name.text);
        for (const p of n.parameters) {
          if (!innerBound.has(name)) {
            if (p.initializer) walk(p.initializer);
            walkBindingExprs(p.name);
          }
          collectBindingNames(p.name, innerBound);
        }
        if (innerBound.has(name)) return;
        const fnBody = (n as ts.FunctionLikeDeclarationBase).body;
        if (fnBody) walk(fnBody);
        return;
      }
      if (ts.isBlock(n)) {
        let shadowed = false;
        for (const st of n.statements) {
          if (written) return;
          if (ts.isVariableStatement(st) && (st.declarationList.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)) !== 0) {
            for (const d of st.declarationList.declarations) {
              if (!shadowed) {
                if (d.initializer) walk(d.initializer);
                walkBindingExprs(d.name);
              }
              const bNames = new Set<string>();
              collectBindingNames(d.name, bNames);
              if (bNames.has(name)) shadowed = true;
            }
          } else if (!shadowed) {
            walk(st);
          }
        }
        return;
      }
      if (ts.isCatchClause(n)) {
        if (n.variableDeclaration) {
          walkBindingExprs(n.variableDeclaration.name);
          const bNames = new Set<string>();
          collectBindingNames(n.variableDeclaration.name, bNames);
          if (bNames.has(name)) return;
        }
        walk(n.block);
        return;
      }
      if (ts.isForStatement(n) || ts.isForOfStatement(n) || ts.isForInStatement(n)) {
        let shadowed = false;
        if (n.initializer && ts.isVariableDeclarationList(n.initializer)) {
          const isLex = (n.initializer.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)) !== 0;
          for (const d of n.initializer.declarations) {
            if (!shadowed) {
              if (d.initializer) walk(d.initializer);
              walkBindingExprs(d.name);
            }
            if (isLex) {
              const bNames = new Set<string>();
              collectBindingNames(d.name, bNames);
              if (bNames.has(name)) shadowed = true;
            }
          }
        } else if (n.initializer) {
          if (ts.isForOfStatement(n) || ts.isForInStatement(n)) markTarget(n.initializer, true);
          else walk(n.initializer);
        }
        if (shadowed) return;
        if (ts.isForStatement(n)) {
          if (n.condition) walk(n.condition);
          if (n.incrementor) walk(n.incrementor);
        } else {
          walk(n.expression);
        }
        walk(n.statement);
        return;
      }
      if (ts.isCallExpression(n)) {
        if (ts.isIdentifier(n.expression) && n.expression.text === "eval") {
          written = true;
          return;
        }
        if (includeMemberMutation && ts.isPropertyAccessExpression(n.expression)) {
          const prop = n.expression.name.text;
          if (MUTATING_METHOD_NAMES.has(prop)) {
            markTarget(n.expression.expression, false);
          } else if (
            ts.isIdentifier(n.expression.expression) &&
            ((n.expression.expression.text === "Object" &&
              (prop === "assign" || prop === "defineProperty" || prop === "defineProperties" || prop === "setPrototypeOf")) ||
              (n.expression.expression.text === "Reflect" &&
                (prop === "set" || prop === "deleteProperty" || prop === "defineProperty" || prop === "setPrototypeOf"))) &&
            n.arguments.length >= 1
          ) {
            markTarget(n.arguments[0]!, false);
          }
        }
      } else if (ts.isBinaryExpression(n) && ASSIGNMENT_OP_KINDS.has(n.operatorToken.kind)) {
        markTarget(n.left, true);
      } else if (
        (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) &&
        (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
      ) {
        markTarget(n.operand, true);
      } else if (includeMemberMutation && ts.isDeleteExpression(n)) {
        markTarget(n.expression, false);
      }
      ts.forEachChild(n, walk);
    };
    let shadowed = false;
    for (const d of declsAfter) {
      if (written) return true;
      if (!shadowed) {
        if (d.initializer) walk(d.initializer);
        walkBindingExprs(d.name);
      }
      const bNames = new Set<string>();
      collectBindingNames(d.name, bNames);
      if (bNames.has(name)) shadowed = true;
    }
    if (!shadowed) {
      for (const st of stmtsAfter) {
        if (written) return true;
        if (ts.isVariableStatement(st) && (st.declarationList.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)) !== 0) {
          for (const d of st.declarationList.declarations) {
            if (!shadowed) {
              if (d.initializer) walk(d.initializer);
              walkBindingExprs(d.name);
            }
            const bNames = new Set<string>();
            collectBindingNames(d.name, bNames);
            if (bNames.has(name)) shadowed = true;
          }
        } else if (!shadowed) {
          walk(st);
        }
      }
    }
    return written;
  };
  const isLocalVarReassigned = (
    name: string,
    declsAfter: readonly ts.VariableDeclaration[],
    stmtsAfter: readonly ts.Statement[],
  ): boolean => scanLocalVarWrite(name, declsAfter, stmtsAfter, false);
  const isLocalVarMutated = (
    name: string,
    declsAfter: readonly ts.VariableDeclaration[],
    stmtsAfter: readonly ts.Statement[],
  ): boolean => scanLocalVarWrite(name, declsAfter, stmtsAfter, true);

  /** Translate a statement list; when `loopStateVars` is provided, falling off the end
   *  returns the tuple of updated loop state variables instead of requiring `return`. */
  const transStmts = (
    stmts: readonly ts.Statement[],
    envIn: Map<string, LeanType>,
    sctx: StmtCtx,
    loopStateVars?: string[],
  ): TypedExpr => {
    if (stmts.length === 0) {
      if (sctx.switchBreakRest) {
        if (sctx.switchBreakRest.allowFalloff) {
          return transStmts(sctx.switchBreakRest.rest, envIn, sctx.switchBreakRest.parentCtx, loopStateVars);
        }
        return fail(sctx.switchBreakRest.at, "switch case must end with 'return', 'throw', or 'break' (non-empty fallthrough is not supported)");
      }
      if (loopStateVars) {
        return emitLoopStateTuple(envIn, sctx, loopStateVars, "continue");
      }
      if (sctx.tryTarget) {
        if (sctx.tryTarget.mode === "fallOnly") {
          const st = stateTupleExpr(sctx.tryTarget.stateVars);
          if (sctx.tryTarget.stateVars.length > 0) {
            return { code: `(Except.ok ${st})`, type: tryExceptType(sctx.tryTarget.stateType, sctx.tryTarget.stateType) };
          }
          return { code: "(Except.ok ())", type: exceptType("Unit") };
        }
        if (sctx.tryTarget.mode === "outcome") {
          const st = stateTupleExpr(sctx.tryTarget.stateVars);
          return { code: `(TsOutcome.fall ${st})`, type: outcomeType(sctx.tryTarget.stateType, sctx.tryTarget.retType) };
        }
      }
      if (sctx.inExcept) {
        const expInner = sctx.expectedReturn && isExceptType(sctx.expectedReturn) ? sctx.expectedReturn.elem : sctx.expectedReturn;
        if (expInner === "Unit") return { code: "(Except.ok ())", type: exceptType("Unit") };
      }
      if (sctx.inVoidEffect) {
        return { code: WORLD_VAR, type: WORLD_TYPE };
      }
      if (sctx.returnUndefOnly && sctx.expectedReturn) {
        const expInner = isExceptType(sctx.expectedReturn) ? sctx.expectedReturn.elem : sctx.expectedReturn;
        if (isOptionType(expInner)) {
          return wrapStmtReturn({ code: "none", type: expInner, undefOnly: true }, sctx);
        }
      }
      fail(sf, "reached end of a function body without a return");
    }

    const [first, ...rest] = stmts as [ts.Statement, ...ts.Statement[]];

    if (ts.isEmptyStatement(first)) {
      return transStmts(rest, envIn, sctx, loopStateVars);
    }

    if (ts.isContinueStatement(first)) {
      if (first.label) return fail(first, "labeled 'continue' is not supported in the reproof subset");
      if (!loopStateVars) return fail(first, "'continue' is only allowed inside a loop");
      return emitLoopStateTuple(envIn, sctx, loopStateVars, "continue");
    }

    if (ts.isBreakStatement(first)) {
      if (first.label) return fail(first, "labeled 'break' is not supported in the reproof subset");
      if (sctx.switchBreakRest) {
        const { rest: swRest, parentCtx } = sctx.switchBreakRest;
        return transStmts(swRest, envIn, parentCtx, loopStateVars);
      }
      if (sctx.tryTarget) return fail(first, "'break' inside 'try' within a switch is not supported");
      if (!loopStateVars || !sctx.loopBreak) return fail(first, "'break' is only allowed inside a loop or switch");
      return emitLoopStateTuple(envIn, sctx, loopStateVars, "break");
    }

    if (ts.isThrowStatement(first)) {
      if (loopStateVars) return fail(first, "'throw' inside loops is not yet modelled in the Lean subset");
      if (sctx.inAsync) return fail(first, "'throw' inside async functions is not yet modelled in the Lean subset");
      if (sctx.inVoidEffect) return fail(first, "'throw' inside void-effect functions is not yet modelled in the Lean subset");
      if (!sctx.inExcept) return fail(first, "'throw' encountered outside exception-tracked function");
      const throwExpr = first.expression;
      if (isUndefinedExpr(throwExpr) && !envIn.has("undefined")) {
        return wrapStmtThrow("TsErr.undef", sctx);
      }
      if (isNullExpr(throwExpr)) {
        return wrapStmtThrow("TsErr.nullVal", sctx);
      }
      const thrownRaw = transExpr(throwExpr, envIn, undefined, sctx);
      return bindStmtExcept(thrownRaw, envIn, sctx, first, loopStateVars, (vCode, vType) =>
        wrapStmtThrow(liftToTsErr(vCode, vType, first), sctx),
      );
    }

    if (ts.isTryStatement(first)) {
      if (first.finallyBlock) {
        return fail(first.finallyBlock, "'finally' blocks are not modelled in the Lean subset");
      }
      if (!first.catchClause) {
        return fail(first, "'try' without 'catch' is not supported in the Lean subset");
      }
      if (loopStateVars) {
        return fail(first, "'try'/'catch' inside loops is not yet modelled in the Lean subset");
      }
      if (sctx.inAsync) {
        return fail(first, "'try'/'catch' inside async functions is not yet modelled in the Lean subset");
      }
      if (sctx.inVoidEffect) {
        return fail(first, "'try'/'catch' inside void-effect functions is not yet modelled in the Lean subset");
      }
      if (!sctx.inExcept) {
        return fail(first, "'try'/'catch' encountered outside exception-tracked function");
      }
      let catchVarName: string | undefined;
      if (first.catchClause.variableDeclaration) {
        const cv = first.catchClause.variableDeclaration;
        if (!ts.isIdentifier(cv.name)) {
          return fail(cv, "destructured 'catch' bindings are not supported in the Lean subset");
        }
        if (cv.type && cv.type.kind !== ts.SyntaxKind.UnknownKeyword) {
          return fail(cv.type, "'catch' variable annotation must be ': unknown' (or omitted)");
        }
        catchVarName = cv.name.text;
      }

      const tryStmts = first.tryBlock.statements;
      const catchStmts = first.catchClause.block.statements;
      const mutTryVars = collectTryMutations(tryStmts, envIn, sctx);
      const tryHasRet = hasReturnStmt(tryStmts);
      const tryAlwaysTerm = alwaysTerminates(tryStmts);
      const mode: TryTargetCtx["mode"] =
        tryAlwaysTerm
          ? "direct"
          : !tryHasRet
          ? "fallOnly"
          : "outcome";

      let stateType: LeanType = "Unit";
      if (mutTryVars.length > 0) {
        const types = mutTryVars.map((v) => envIn.get(v)!);
        stateType = types.length === 1 ? types[0]! : tupleType(types);
      }
      const outerRetType: LeanType = sctx.tryTarget
        ? sctx.tryTarget.retType
        : sctx.expectedReturn && isExceptType(sctx.expectedReturn)
        ? sctx.expectedReturn.elem
        : sctx.expectedReturn ?? neverType;

      const tryCtx: StmtCtx = {
        ...sctx,
        unaliasedArrays: new Set(),
        inExcept: true,
        switchBreakRest: undefined,
        tryTarget: { mode, stateVars: mutTryVars, stateType, retType: outerRetType },
      };
      const tryBody = transStmts(tryStmts, new Map(envIn), tryCtx);
      const afterTrySctx = dropEscapedUnaliased(sctx, first.tryBlock);

      const rebindState = (stVar: string, innerCode: string): string => {
        let code = innerCode;
        const len = mutTryVars.length;
        for (let i = len - 1; i >= 0; i--) {
          const v = mutTryVars[i]!;
          const vt = envIn.get(v)!;
          code = `(let ${leanIdent(v)} : ${leanTypeCode(vt)} := ${tupleProj(stVar, i, len)}; ${code})`;
        }
        return code;
      };

      const catchEnv = new Map(envIn);
      if (
        catchVarName &&
        envIn.has(catchVarName) &&
        (rest.length > 0 || Boolean(sctx.switchBreakRest) || Boolean(loopStateVars) || Boolean(sctx.tryTarget)) &&
        !alwaysTerminates(catchStmts)
      ) {
        return fail(
          first.catchClause,
          `catch variable '${catchVarName}' shadows an outer variable with statements following the try/catch block (rename the catch variable)`,
        );
      }
      const catchTmp = freshVar("catchErr", envIn);
      const catchParamLean = catchVarName ? leanIdent(catchVarName) : undefined;
      if (catchVarName) catchEnv.set(catchVarName, "TsErr");
      const catchCtx: StmtCtx = catchVarName
        ? stripShadowedFromCtx(afterTrySctx, new Set([catchVarName]))
        : afterTrySctx;
      const catchResult = transStmts([...catchStmts, ...rest], catchEnv, catchCtx);
      const wrapCatchBody = (bodyCode: string): string =>
        catchParamLean ? `(let ${catchParamLean} : TsErr := ${catchTmp}; ${bodyCode})` : bodyCode;

      if (mode === "direct") {
        const retVar = freshVar("tryRet", envIn);
        const tryRetElem = isExceptType(tryBody.type)
          ? tryBody.type.elem
          : isTryExceptType(tryBody.type)
          ? tryBody.type.ok
          : neverType;
        const okResult: TypedExpr = isNeverType(tryRetElem)
          ? { code: `(Empty.elim ${retVar})`, type: neverType }
          : wrapStmtReturn({ code: retVar, type: tryRetElem }, sctx);
        const [okU, catchU] = unifyBranches(okResult, catchResult, first, "'try/catch'");
        if (mutTryVars.length === 0) {
          const scrut = isNeverType(tryRetElem) ? `(${tryBody.code} : Except TsErr Empty)` : tryBody.code;
          return {
            code: `(match ${scrut} with | .ok ${retVar} => ${okU.code} | .error ${catchTmp} => ${wrapCatchBody(catchU.code)})`,
            type: okU.type,
          };
        }
        const stVar = freshVar("trySt", envIn);
        const scrut = isNeverType(tryRetElem)
          ? `(${tryBody.code} : Except (${leanTypeCode(stateType)} × TsErr) Empty)`
          : tryBody.code;
        return {
          code: `(match ${scrut} with | .ok ${retVar} => ${okU.code} | .error (${stVar}, ${catchTmp}) => ${rebindState(stVar, wrapCatchBody(catchU.code))})`,
          type: okU.type,
        };
      }

      const fallResult = transStmts(rest, new Map(envIn), afterTrySctx);
      if (mode === "fallOnly") {
        const [fallU, catchU] = unifyBranches(fallResult, catchResult, first, "'try/catch'");
        if (mutTryVars.length === 0) {
          return {
            code: `(match ${tryBody.code} with | .ok _ => ${fallU.code} | .error ${catchTmp} => ${wrapCatchBody(catchU.code)})`,
            type: fallU.type,
          };
        }
        const stVar = freshVar("trySt", envIn);
        return {
          code: `(match ${tryBody.code} with | .ok ${stVar} => ${rebindState(stVar, fallU.code)} | .error (${stVar}, ${catchTmp}) => ${rebindState(stVar, wrapCatchBody(catchU.code))})`,
          type: fallU.type,
        };
      }

      // General `mode === "outcome"` (try block can both `return` and fall through)
      const retVar = freshVar("tryRet", envIn);
      const stVar = mutTryVars.length === 0 ? "_" : freshVar("trySt", envIn);
      const tryRetElem = isOutcomeType(tryBody.type) ? tryBody.type.ret : neverType;
      const retResult: TypedExpr = isNeverType(tryRetElem)
        ? { code: `(Empty.elim ${retVar})`, type: neverType }
        : wrapStmtReturn({ code: retVar, type: tryRetElem }, sctx);
      const [retU0, fallU0] = unifyBranches(retResult, fallResult, first, "'try/catch'");
      const [retU, catchU] = unifyBranches(retU0, catchResult, first, "'try/catch'");
      const fallU = sameLeanType(fallU0.type, retU.type) ? fallU0 : coerceExpr(fallU0, retU.type, first, "'try/catch'");
      const scrut = isNeverType(tryRetElem) ? `(${tryBody.code} : TsOutcome ${leanTypeCode(stateType)} Empty)` : tryBody.code;
      return {
        code: `(match ${scrut} with | .ret ${retVar} => ${retU.code} | .fall ${stVar} => ${rebindState(stVar, fallU.code)} | .err ${stVar} ${catchTmp} => ${rebindState(stVar, wrapCatchBody(catchU.code))})`,
        type: retU.type,
      };
    }

    if (ts.isReturnStatement(first)) {
      if (loopStateVars) {
        if (!sctx.earlyReturn) return fail(first, "early 'return' inside loops is not supported");
        const retExpr = first.expression;
        const { retType, directOption } = sctx.earlyReturn;
        if (!retExpr) {
          if (directOption) throw new DirectOptionRetry();
          if (sctx.returnUndefOnly && isOptionType(retType)) {
            const retSlotCode = "(some none)";
            return emitLoopStateTuple(envIn, sctx, loopStateVars, { returnCode: retSlotCode });
          }
          if (isNullishType(retType)) {
            return emitLoopStateTuple(envIn, sctx, loopStateVars, { returnCode: "(some TsNullish.undefVal)" });
          }
          return fail(first, "bare 'return;' is not supported (functions must return a value)");
        }
        if (sctx.expectedReturnNode) {
          checkNarrowedTagCompat(retExpr, sctx.expectedReturnNode.node, sctx.expectedReturnNode.env, sctx);
        }
        const localSortRet = matchUnaliasedLocalSort(retExpr, envIn, sctx);
        const valRaw = localSortRet
          ? transSortCall(localSortRet.call, leanIdent(localSortRet.vName), localSortRet.curType, envIn, sctx, localSortRet.vName)
          : transExpr(retExpr, envIn, retType, sctx);
        return bindStmtExcept(valRaw, envIn, sctx, first, loopStateVars, (vCode, vType) => {
          recordPureNonPrimRead(first, vType);
          if (directOption && (isOptionType(vType) || isNullishType(vType) || isNullishLitType(vType))) {
            throw new DirectOptionRetry();
          }
          const val = coerceExpr({ code: vCode, type: vType, undefOnly: valRaw.undefOnly, nullOnly: valRaw.nullOnly }, retType, first, "early return statement");
          const retSlotCode = directOption ? val.code : `(some ${val.code})`;
          return emitLoopStateTuple(envIn, sctx, loopStateVars, { returnCode: retSlotCode });
        });
      }
      const retExpr = first.expression;
      if (!retExpr) {
        if (sctx.inVoidEffect) return { code: WORLD_VAR, type: WORLD_TYPE };
        const expInner = sctx.tryTarget
          ? sctx.tryTarget.retType
          : sctx.expectedReturn && isExceptType(sctx.expectedReturn)
          ? sctx.expectedReturn.elem
          : sctx.expectedReturn;
        if (sctx.inExcept && expInner === "Unit") {
          return wrapStmtReturn({ code: "()", type: "Unit" }, sctx);
        }
        if (sctx.returnUndefOnly && expInner && isOptionType(expInner)) {
          return wrapStmtReturn({ code: "none", type: expInner, undefOnly: true }, sctx);
        }
        if (!sctx.expectedReturn && !sctx.tryTarget && !sctx.inAsync) {
          return wrapStmtReturn({ code: "TsNullish.undefVal", type: UNDEF_LIT_TYPE }, sctx);
        }
        return fail(first, "bare 'return;' is not supported (functions must return a value)");
      }
      // Support `return await expr;` inside async functions.
      if (ts.isAwaitExpression(retExpr)) {
        if (!sctx.inAsync) return fail(retExpr, "'await' is only allowed inside an async function");
        const inner = transExpr(retExpr.expression, envIn, sctx.expectedReturn, sctx);
        if (isAsyncType(inner.type)) return { code: `(tsWrapPromise ${inner.code})`, type: inner.type };
        return { code: `(TsAsync.ok ${inner.code})`, type: asyncType(inner.type) };
      }
      const expRaw = sctx.tryTarget
        ? (isNeverType(sctx.tryTarget.retType) ? undefined : sctx.tryTarget.retType)
        : sctx.inAsync && sctx.expectedReturn && isAsyncType(sctx.expectedReturn)
        ? sctx.expectedReturn.elem
        : sctx.inExcept && sctx.expectedReturn && isExceptType(sctx.expectedReturn)
        ? sctx.expectedReturn.elem
        : sctx.expectedReturn;
      const retCtx: StmtCtx =
        !sctx.expectedReturn && !sctx.tryTarget && !sctx.inAsync
          ? { ...sctx, inferringReturn: true }
          : sctx;
      if (sctx.expectedReturnNode) {
        checkNarrowedTagCompat(retExpr, sctx.expectedReturnNode.node, sctx.expectedReturnNode.env, sctx);
      }
      const localSortRet = matchUnaliasedLocalSort(retExpr, envIn, retCtx);
      const val = localSortRet
        ? transSortCall(localSortRet.call, leanIdent(localSortRet.vName), localSortRet.curType, envIn, retCtx, localSortRet.vName)
        : transExpr(retExpr, envIn, expRaw, retCtx);
      const valInner = isWorldExceptType(val.type)
        ? (val.type.snd as ExceptLeanType).elem
        : isWorldValType(val.type)
        ? val.type.snd
        : isExceptType(val.type)
        ? val.type.elem
        : val.type;
      recordPureNonPrimRead(first, valInner);
      if (sctx.inVoidEffect && isWorldTransformer(val.type)) {
        return { code: `(${val.code} ${WORLD_VAR})`, type: WORLD_TYPE };
      }
      if (sctx.inAsync) {
        if (isAsyncType(val.type)) return { code: `(tsWrapPromise ${val.code})`, type: val.type };
        return { code: `(TsAsync.ok ${val.code})`, type: asyncType(val.type) };
      }
      if (sctx.inExcept) {
        return bindStmtExcept(val, envIn, sctx, first, loopStateVars, (vCode, vType) => {
          const coerced = expRaw ? coerceExpr({ code: vCode, type: vType, undefOnly: val.undefOnly }, expRaw, first, "return statement") : { code: vCode, type: vType, undefOnly: val.undefOnly };
          return wrapStmtReturn(coerced, sctx);
        });
      }
      return sctx.expectedReturn ? coerceExpr(val, sctx.expectedReturn, first, "return statement") : val;
    }

    if (ts.isVariableStatement(first)) {
      const isLet = (first.declarationList.flags & ts.NodeFlags.Let) !== 0;
      const decls = first.declarationList.declarations;

      // Special case: `const result: T[] = new Array(count); for (let i = 0; i < count; i++) result[i] = fillExpr;`
      if (decls.length === 1 && rest.length >= 1 && ts.isForStatement(rest[0]!)) {
        const decl = decls[0]!;
        if (ts.isIdentifier(decl.name) && decl.initializer) {
          const countExpr = parseNewArrayCount(decl.initializer);
          if (countExpr) {
            const arrName = decl.name.text;
            const annotated = annotationType(decl.type, `variable '${arrName}'`, decl);
            const forInfo = analyzeForLoop(rest[0]!);
            if (
              forInfo.ok &&
              forInfo.kind === "decl" &&
              forInfo.decls.length === 1 &&
              forInfo.dir === "up" &&
              !forInfo.bound.inclusive &&
              forInfo.bound.extraConds.length === 0 &&
              literalIntValue(forInfo.startNode) === 0 &&
              forInfo.bound.endNode.getText(sf) === countExpr.getText(sf)
            ) {
              const fillExpr = parseIndexedFillBody(forInfo.bodyStmts, arrName, forInfo.idxName);
              if (fillExpr) {
                const countT = transExpr(countExpr, envIn, "Int", sctx);
                if (countT.type !== "Int") fail(countExpr, "new Array(count) length must be Int");
                const fillEnv = new Map(envIn);
                fillEnv.set(forInfo.idxName, "Int");
                const elemExp = annotated && isListType(annotated) ? annotated.elem : undefined;
                const fillT = transExpr(fillExpr, fillEnv, elemExp, sctx);
                const listT = listType(fillT.type);
                if (annotated && !sameLeanType(annotated, listT)) {
                  fail(decl, `variable '${arrName}' is annotated ${leanTypeCode(annotated)} but filled with ${leanTypeCode(listT)}`);
                }
                const env2 = new Map(envIn);
                env2.set(arrName, listT);
                const sctx2: StmtCtx = {
                  ...dropEscapedUnaliased(sctx, [countExpr, fillExpr]),
                  mutArrays: new Set([...sctx.mutArrays, arrName]),
                  unaliasedArrays: new Set([...(dropEscapedUnaliased(sctx, [countExpr, fillExpr]).unaliasedArrays ?? []), arrName]),
                  mutVars: isLet ? new Set([...sctx.mutVars, arrName]) : sctx.mutVars,
                };
                const inner = transStmts(rest.slice(1), env2, sctx2, loopStateVars);
                const listCode = `(List.map (fun (${leanIdent(forInfo.idxName)} : Int) => ${fillT.code}) (tsRange 0 ${countT.code}))`;
                return { code: `(let ${leanIdent(arrName)} : ${leanTypeCode(listT)} := ${listCode}; ${inner.code})`, type: inner.type };
              }
            }
            return fail(decl, "'new Array(n)' is only supported when immediately filled by 'for (let i = 0; i < n; i++) arr[i] = expr'");
          }
        }
      }

      const go = (i: number, env: Map<string, LeanType>, curCtx: StmtCtx): TypedExpr => {
        if (i >= decls.length) return transStmts(rest, env, curCtx, loopStateVars);
        const decl = decls[i]!;
        const declInit = decl.initializer;
        if (!declInit) {
          if (isLet && ts.isIdentifier(decl.name)) {
            const annotated = annotationType(decl.type, `variable '${decl.name.text}'`, decl);
            if (annotated && (isOptionType(annotated) || annotated === "TsErr")) {
              const initCode = annotated === "TsErr" ? "TsErr.undef" : "none";
              const env2 = new Map(env);
              env2.set(decl.name.text, annotated);
              const nextCtx: StmtCtx = { ...curCtx, mutVars: new Set([...curCtx.mutVars, decl.name.text]) };
              const inner = go(i + 1, env2, nextCtx);
              return { code: `(let ${leanIdent(decl.name.text)} : ${leanTypeCode(annotated)} := ${initCode}; ${inner.code})`, type: inner.type };
            }
          }
          return fail(decl, "variable declarations need an initializer");
        }

        // `const x = cond ? await a : b;` or `const x = cond ? a : await b;` inside an async function
        if (
          ts.isConditionalExpression(declInit) &&
          (ts.isAwaitExpression(declInit.whenTrue) || ts.isAwaitExpression(declInit.whenFalse))
        ) {
          if (!curCtx.inAsync) return fail(declInit, "'await' is only allowed inside an async function");
          if (loopStateVars) return fail(declInit, "'await' inside loops is not yet supported");
          const declName = asIdent(decl.name, decl, "awaited conditional variable must be a plain identifier");
          const annotated = annotationType(decl.type, `variable '${declName.text}'`, decl);
          const condRaw = transExpr(declInit.condition, env, "Bool", curCtx);
          const condCode = toJsBool(condRaw.code, condRaw.type, env, declInit.condition, "ternary condition", false);
          const translateBranch = (br: ts.Expression, hint?: LeanType): TypedExpr => {
            if (ts.isAwaitExpression(br)) {
              const inner = transExpr(br.expression, env, hint ? asyncType(hint) : undefined, curCtx);
              return isAsyncType(inner.type) ? inner : { code: `(TsAsync.ok ${inner.code})`, type: asyncType(inner.type) };
            }
            const raw = transExpr(br, env, hint, curCtx);
            const coerced = hint ? coerceExpr(raw, hint, br, "ternary branch") : raw;
            return { code: `(TsAsync.sync ${coerced.code})`, type: asyncType(coerced.type) };
          };
          const tBr = translateBranch(declInit.whenTrue, annotated);
          const inferredHint = annotated ?? (isAsyncType(tBr.type) ? tBr.type.elem : tBr.type);
          const fBr = translateBranch(declInit.whenFalse, inferredHint);
          const [tUnified, fUnified] = unifyBranches(tBr, fBr, declInit, "conditional await");
          const innerType = (tUnified.type as { kind: "async"; elem: LeanType }).elem;
          const env2 = new Map(env);
          env2.set(declName.text, innerType);
          const inner = go(i + 1, env2, curCtx);
          const asyncSrc = `(if ${condCode} then ${tUnified.code} else ${fUnified.code})`;
          if (isAsyncType(inner.type)) {
            return { code: `(tsThen ${asyncSrc} (fun (${leanIdent(declName.text)} : ${leanTypeCode(innerType)}) => ${inner.code}))`, type: inner.type };
          }
          return { code: `(tsThenPure ${asyncSrc} (fun (${leanIdent(declName.text)} : ${leanTypeCode(innerType)}) => ${inner.code}))`, type: asyncType(inner.type) };
        }

        // `const x = await expr;` or `const [a, b] = await expr;` inside an async function
        if (ts.isAwaitExpression(declInit)) {
          if (!curCtx.inAsync) return fail(declInit, "'await' is only allowed inside an async function");
          if (loopStateVars) return fail(declInit, "'await' inside loops is not yet supported");
          const annotated = annotationType(decl.type, "awaited variable", decl);
          const awaited = transExpr(declInit.expression, env, annotated ? asyncType(annotated) : undefined, curCtx);
          const innerType = isAsyncType(awaited.type) ? awaited.type.elem : awaited.type;
          if (annotated && !sameLeanType(annotated, innerType)) {
            fail(decl, `awaited variable is annotated ${leanTypeCode(annotated)} but awaited value is ${leanTypeCode(innerType)}`);
          }
          const env2 = new Map(env);
          const asyncSrc = isAsyncType(awaited.type) ? awaited.code : `(TsAsync.ok ${awaited.code})`;
          if (ts.isIdentifier(decl.name)) {
            const declName = decl.name;
            env2.set(declName.text, innerType);
            const isReassigned = isLet && isLocalVarReassigned(declName.text, decls.slice(i + 1), rest);
            const nextMutVars = new Set(curCtx.mutVars);
            if (isReassigned) nextMutVars.add(declName.text);
            else nextMutVars.delete(declName.text);
            const nextCtx: StmtCtx = {
              ...curCtx,
              mutVars: nextMutVars,
            };
            const inner = go(i + 1, env2, nextCtx);
            if (isAsyncType(inner.type)) {
              return { code: `(tsThen ${asyncSrc} (fun (${leanIdent(declName.text)} : ${leanTypeCode(innerType)}) => ${inner.code}))`, type: inner.type };
            }
            return { code: `(tsThenPure ${asyncSrc} (fun (${leanIdent(declName.text)} : ${leanTypeCode(innerType)}) => ${inner.code}))`, type: asyncType(inner.type) };
          }
          const tmp = freshVar("awaited", env2);
          const freshArrs = new Set<string>();
          const undefOut = new Set<string>();
          const nullOut = new Set<string>();
          const wrap = preparePattern(decl.name, tmp, innerType, env2, decl, curCtx, freshArrs, undefOut, nullOut);
          const boundNames = new Set<string>();
          collectBindingNames(decl.name, boundNames);
          const stripped = stripShadowedFromCtx(curCtx, boundNames);
          const nextMutVars = new Set(stripped.mutVars);
          const nextUndefOnly = new Set(stripped.undefOnlyVars ?? []);
          const nextNullOnly = new Set(stripped.nullOnlyVars ?? []);
          for (const bn of boundNames) {
            if (isLet && isLocalVarReassigned(bn, decls.slice(i + 1), rest)) {
              nextMutVars.add(bn);
            } else {
              nextMutVars.delete(bn);
              if (undefOut.has(bn)) nextUndefOnly.add(bn);
              if (nullOut.has(bn)) nextNullOnly.add(bn);
            }
          }
          const nextCtx: StmtCtx = {
            ...stripped,
            mutVars: nextMutVars,
            undefOnlyVars: nextUndefOnly,
            nullOnlyVars: nextNullOnly,
            ...(freshArrs.size > 0 ? { mutArrays: new Set([...stripped.mutArrays, ...freshArrs]) } : {}),
          };
          const inner = go(i + 1, env2, nextCtx);
          const wrapped = wrap(inner.code);
          if (isAsyncType(inner.type)) {
            return { code: `(tsThen ${asyncSrc} (fun (${tmp} : ${leanTypeCode(innerType)}) => ${wrapped}))`, type: inner.type };
          }
          return { code: `(tsThenPure ${asyncSrc} (fun (${tmp} : ${leanTypeCode(innerType)}) => ${wrapped}))`, type: asyncType(inner.type) };
        }

        // Destructuring declaration: `const`/`let { a, b } = expr;` or `const`/`let [x, y] = expr;`
        if (!ts.isIdentifier(decl.name)) {
          const annotated = annotationType(decl.type, "destructured variable", decl);
          const initRaw = transExpr(declInit, env, annotated, curCtx);
          return bindStmtExcept(initRaw, env, curCtx, decl, loopStateVars, (initCode, initType) => {
            const init = annotated ? coerceExpr({ code: initCode, type: initType }, annotated, decl, "destructured variable") : { code: initCode, type: initType };
            const env2 = new Map(env);
            const tmp = freshVar("destr", env2);
            const freshArrs = new Set<string>();
            const undefOut = new Set<string>();
            const nullOut = new Set<string>();
            const wrap = preparePattern(decl.name, tmp, init.type, env2, decl, curCtx, freshArrs, undefOut, nullOut);
            const boundNames = new Set<string>();
            collectBindingNames(decl.name, boundNames);
            const stripped = stripShadowedFromCtx(dropEscapedUnaliased(curCtx, declInit), boundNames);
            const nextMutVars = new Set(stripped.mutVars);
            const nextUndefOnly = new Set(stripped.undefOnlyVars ?? []);
            const nextNullOnly = new Set(stripped.nullOnlyVars ?? []);
            for (const bn of boundNames) {
              if (isLet && isLocalVarReassigned(bn, decls.slice(i + 1), rest)) {
                nextMutVars.add(bn);
              } else {
                nextMutVars.delete(bn);
                if (undefOut.has(bn)) nextUndefOnly.add(bn);
                if (nullOut.has(bn)) nextNullOnly.add(bn);
              }
            }
            const nextCtx: StmtCtx = {
              ...stripped,
              mutVars: nextMutVars,
              undefOnlyVars: nextUndefOnly,
              nullOnlyVars: nextNullOnly,
              mutArrays: new Set([...stripped.mutArrays, ...freshArrs]),
              unaliasedArrays: new Set([...(stripped.unaliasedArrays ?? []), ...freshArrs]),
            };
            const inner = go(i + 1, env2, nextCtx);
            return { code: `(let ${tmp} : ${leanTypeCode(init.type)} := ${init.code}; ${wrap(inner.code)})`, type: inner.type, ...(inner.undefOnly ? { undefOnly: true } : {}) };
          });
        }

        const declName = decl.name;
        const isReassigned = isLet && isLocalVarReassigned(declName.text, decls.slice(i + 1), rest);
        const isMutated = isLet && isLocalVarMutated(declName.text, decls.slice(i + 1), rest);
        const newMapInit = unwrapNewCtorExpr(declInit, "Map");
        if (newMapInit && isUnshadowedBuiltinCtor("Map", env, curCtx)) {
          if (isReassigned || isMutated) {
            return fail(decl, "mutable 'let' Map bindings are not supported (use 'const' or unmodified 'let' for read-only static Maps)");
          }
          const mapTypeAnn = decl.type ? extractMapTypeAnnotation(decl.type, currentMod.typeEnv) : undefined;
          if (decl.type && !mapTypeAnn) {
            return fail(decl.type, `static Map variable '${declName.text}' type annotation must be Map<K, V> or ReadonlyMap<K, V>`);
          }
          const parsedMap = parseNewMapExpr(newMapInit, env, curCtx, mapTypeAnn);
          const stripped = stripShadowedFromCtx(curCtx, new Set([declName.text]));
          const nextJsMaps = new Map(stripped.localJsMaps ?? []);
          const mapLeanVar = freshVar(`map_${declName.text}`, env);
          nextJsMaps.set(declName.text, {
            keyType: parsedMap.keyType,
            valType: parsedMap.valType,
            valUndefOnly: parsedMap.valUndefOnly,
            leanCode: mapLeanVar,
          });
          const env2 = new Map(env);
          env2.delete(declName.text);
          const inner = go(i + 1, env2, { ...stripped, localJsMaps: nextJsMaps });
          const listTypeCode = `List (${leanTypeCode(parsedMap.keyType)} × ${leanTypeCode(parsedMap.valType)})`;
          return {
            code: `(let ${mapLeanVar} : ${listTypeCode} := ${parsedMap.code}; ${inner.code})`,
            type: inner.type,
            ...(inner.undefOnly ? { undefOnly: true } : {}),
            ...(inner.nullOnly ? { nullOnly: true } : {}),
          };
        }
        const annotated = annotationType(decl.type, `variable '${declName.text}'`, decl);
        if (decl.type) {
          checkNarrowedTagCompat(declInit, decl.type, currentMod.typeEnv, curCtx);
        }
        if (!isReassigned && !annotated) {
          const staticRe = resolveStaticRegex(declInit, env, curCtx);
          if (staticRe) {
            const stripped = stripShadowedFromCtx(curCtx, new Set([declName.text]));
            const nextRegexes = new Map(stripped.localRegexes ?? []);
            nextRegexes.set(declName.text, staticRe);
            const env2 = new Map(env);
            env2.delete(declName.text);
            return go(i + 1, env2, { ...stripped, localRegexes: nextRegexes });
          }
        }
        const isEmptyObjInit = ts.isObjectLiteralExpression(declInit) && declInit.properties.length === 0;
        const isNullProtoInit = isObjectCreateNull(declInit, currentMod, env, curCtx);
        let effectiveExpected = annotated;
        if (!effectiveExpected && (isEmptyObjInit || isNullProtoInit)) {
          // Infer local mutable map type for unannotated `const out = {};` / `Object.create(null)`
          // when subsequent statements write `out[k] = v`.
          const stmtsAfter = [
            ...first.declarationList.declarations.slice(i + 1).map(() => undefined),
            ...rest,
          ];
          let hasIndexWrite = false;
          const scanWrite = (n: ts.Node): void => {
            if (hasIndexWrite) return;
            if (
              ts.isBinaryExpression(n) &&
              n.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
              ts.isElementAccessExpression(n.left) &&
              ts.isIdentifier(n.left.expression) &&
              n.left.expression.text === declName.text
            ) {
              hasIndexWrite = true;
              return;
            }
            ts.forEachChild(n, scanWrite);
          };
          for (const st of stmtsAfter) if (st) scanWrite(st);
          if (hasIndexWrite) {
            const expRet = curCtx.expectedReturn && isExceptType(curCtx.expectedReturn)
              ? curCtx.expectedReturn.elem
              : curCtx.expectedReturn;
            if (expRet && isFunType(expRet) && (expRet.dom === "String" || expRet.dom === "Int")) {
              effectiveExpected = expRet;
            } else {
              effectiveExpected = funType("String", optionType(opaqueType("any")));
            }
          }
        }
        // Handle `const sorted = localArr.sort(cmp);` on an unaliased local fresh array.
        const localSortInit = matchUnaliasedLocalSort(declInit, env, curCtx);
        if (localSortInit) {
          const sortedRaw = transSortCall(
            localSortInit.call,
            leanIdent(localSortInit.vName),
            localSortInit.curType,
            env,
            curCtx,
            localSortInit.vName,
          );
          const init = annotated
            ? coerceExpr(sortedRaw, annotated, decl, `variable '${declName.text}'`)
            : sortedRaw;
          const env2 = new Map(env);
          env2.set(declName.text, init.type);
          const baseAfter = stripShadowedFromCtx(
            dropEscapedUnaliased(curCtx, localSortInit.call.arguments[0]!),
            new Set([declName.text]),
          );
          const srcName = localSortInit.vName;
          const srcUsedAfter =
            decls.slice(i + 1).some((d) => d.initializer && exprReferencesAny(d.initializer, new Set([srcName]))) ||
            stmtsReferenceIdent(rest, srcName);
          const nextMutArrays = new Set(baseAfter.mutArrays);
          const nextUnaliased = new Set(baseAfter.unaliasedArrays ?? []);
          if (!srcUsedAfter || declName.text === srcName) {
            nextMutArrays.delete(srcName);
            nextUnaliased.delete(srcName);
            nextMutArrays.add(declName.text);
            nextUnaliased.add(declName.text);
          } else {
            // `declName` and `srcName` alias the same sorted array: forbid later mutation on both.
            nextMutArrays.delete(srcName);
            nextUnaliased.delete(srcName);
            nextMutArrays.delete(declName.text);
            nextUnaliased.delete(declName.text);
          }
          const nextMutVars = new Set(baseAfter.mutVars);
          if (isReassigned) nextMutVars.add(declName.text);
          else nextMutVars.delete(declName.text);
          const nextCtx: StmtCtx = {
            ...baseAfter,
            mutVars: nextMutVars,
            mutArrays: nextMutArrays,
            unaliasedArrays: nextUnaliased,
          };
          const inner = go(i + 1, env2, nextCtx);
          const srcLean = leanIdent(srcName);
          const dstLean = leanIdent(declName.text);
          const wrapped =
            declName.text === srcName
              ? `(let ${dstLean} : ${leanTypeCode(init.type)} := ${init.code}; ${inner.code})`
              : `(let ${srcLean} : ${leanTypeCode(localSortInit.curType)} := ${sortedRaw.code}; (let ${dstLean} : ${leanTypeCode(init.type)} := ${srcLean}; ${inner.code}))`;
          return {
            code: wrapped,
            type: inner.type,
            ...(inner.undefOnly ? { undefOnly: true } : {}),
            ...(inner.nullOnly ? { nullOnly: true } : {}),
          };
        }
        const initRaw = transExpr(declInit, env, effectiveExpected, curCtx);
        return bindStmtExcept(initRaw, env, curCtx, decl, loopStateVars, (initCode, initType) => {
          const effAnnotated =
            annotated &&
            typeContainsStatelessRegex(initType) &&
            sameLeanType(initType, mapOpaqueRegExpToStateless(annotated))
              ? initType
              : annotated;
          const init = effAnnotated ? coerceExpr({ code: initCode, type: initType }, effAnnotated, decl, `variable '${declName.text}'`) : { code: initCode, type: initType };
          const env2 = new Map(env);
          env2.set(declName.text, init.type);
          const isFreshArray = isFreshArrayExpr(declInit, init.type, env);
          const afterInitUnaliased = new Set(dropEscapedUnaliased(curCtx, declInit).unaliasedArrays ?? []);
          if (isFreshArray) afterInitUnaliased.add(declName.text);
          else afterInitUnaliased.delete(declName.text);
          const isFreshMap = (isEmptyObjInit || isNullProtoInit) && isFunType(init.type) && (init.type.dom === "String" || init.type.dom === "Int");
          const nextStaticMaps = new Map(curCtx.localStaticMaps ?? []);
          if (!isReassigned && !isMutated && !isExceptType(initRaw.type) && initRaw.staticMap && !isFreshMap) nextStaticMaps.set(declName.text, initRaw.staticMap);
          else nextStaticMaps.delete(declName.text);
          const nextStaticRecords = new Map(curCtx.localStaticRecords ?? []);
          if (!isReassigned && !isMutated && !isExceptType(initRaw.type) && initRaw.staticRecord) nextStaticRecords.set(declName.text, initRaw.staticRecord);
          else nextStaticRecords.delete(declName.text);
          const nextProtoFree = new Set(curCtx.protoFreeStrings ?? []);
          if (
            !isReassigned &&
            init.type === "String" &&
            (isProtoFreeStringType(decl.type) || isProtoFreeStringExpr(declInit, curCtx.protoFreeStrings))
          ) {
            nextProtoFree.add(declName.text);
          } else {
            nextProtoFree.delete(declName.text);
          }
          const nextProtoFreeOpt = new Set(curCtx.protoFreeOptionVars ?? []);
          let initIsProtoFreeOpt = false;
          if (!isReassigned && isOptionType(init.type) && init.type.elem === "String" && ts.isElementAccessExpression(declInit) && ts.isIdentifier(declInit.expression)) {
            let sm = curCtx.localStaticMaps?.get(declInit.expression.text);
            if (!sm) {
              const resolvedMap = resolveIdentInMod(currentMod, declInit.expression.text, declInit.expression);
              if (resolvedMap?.kind === "global") sm = globals.get(resolvedMap.canon)?.staticMap;
            }
            if (sm?.allValuesProtoFree) initIsProtoFreeOpt = true;
          }
          if (initIsProtoFreeOpt) nextProtoFreeOpt.add(declName.text);
          else nextProtoFreeOpt.delete(declName.text);
          const nextUndefOnly = new Set(curCtx.undefOnlyVars ?? []);
          if (!isReassigned && isOptionType(init.type) && (initRaw.undefOnly || isUndefOnlyTypeNode(decl.type) || isUndefOnlyExpr(declInit, env, curCtx))) {
            nextUndefOnly.add(declName.text);
          } else {
            nextUndefOnly.delete(declName.text);
          }
          const nextNullOnly = new Set(curCtx.nullOnlyVars ?? []);
          if (!isReassigned && isOptionType(init.type) && (initRaw.nullOnly || isNullOnlyTypeNode(decl.type))) {
            nextNullOnly.add(declName.text);
          } else {
            nextNullOnly.delete(declName.text);
          }
          const nextMutMaps = new Set(curCtx.mutMaps ?? []);
          if (isFreshMap) nextMutMaps.add(declName.text);
          else nextMutMaps.delete(declName.text);
          const nextNullProtoMaps = new Set(curCtx.nullProtoMaps ?? []);
          if (isFreshMap && isNullProtoInit) nextNullProtoMaps.add(declName.text);
          else nextNullProtoMaps.delete(declName.text);
          const nextLocalRegexes = new Map(curCtx.localRegexes ?? []);
          if (!isReassigned && !isExceptType(initRaw.type) && initRaw.staticRegex) nextLocalRegexes.set(declName.text, initRaw.staticRegex);
          else nextLocalRegexes.delete(declName.text);
          const nextLocalJsMaps = new Map(curCtx.localJsMaps ?? []);
          nextLocalJsMaps.delete(declName.text);
          const nextNarrowedUnion = new Map(curCtx.narrowedUnion ?? []);
          nextNarrowedUnion.delete(declName.text);
          if (!isReassigned && !annotated) {
            let initIdCur = declInit;
            while (ts.isParenthesizedExpression(initIdCur)) initIdCur = initIdCur.expression;
            if (ts.isIdentifier(initIdCur) && !curCtx.mutVars.has(initIdCur.text) && curCtx.narrowedUnion?.has(initIdCur.text)) {
              const srcInfo = curCtx.narrowedUnion.get(initIdCur.text)!;
              if (sameLeanType(init.type, srcInfo.unionType)) {
                nextNarrowedUnion.set(declName.text, srcInfo);
              }
            }
          }
          const nextClosedStrings = new Map(curCtx.closedStringSets ?? []);
          if (!isReassigned && init.type === "String") {
            const annClosed = extractClosedStringUnion(decl.type, currentMod.typeEnv);
            let initCur = declInit;
            while (ts.isParenthesizedExpression(initCur)) initCur = initCur.expression;
            if (annClosed && annClosed.length > 0) {
              nextClosedStrings.set(declName.text, new Set(annClosed));
            } else if (ts.isStringLiteral(initCur) || ts.isNoSubstitutionTemplateLiteral(initCur)) {
              nextClosedStrings.set(declName.text, new Set([initCur.text]));
            } else if (ts.isIdentifier(initCur) && !curCtx.mutVars.has(initCur.text) && curCtx.closedStringSets?.has(initCur.text)) {
              nextClosedStrings.set(declName.text, curCtx.closedStringSets.get(initCur.text)!);
            } else {
              nextClosedStrings.delete(declName.text);
            }
          } else {
            nextClosedStrings.delete(declName.text);
          }
          const nextUncheckedCast = new Set(curCtx.uncheckedCastVars ?? []);
          if (!isReassigned && initRaw.fromUncheckedCast) nextUncheckedCast.add(declName.text);
          else nextUncheckedCast.delete(declName.text);
          const nextMutVars = new Set(curCtx.mutVars);
          if (isReassigned) nextMutVars.add(declName.text);
          else nextMutVars.delete(declName.text);
          const nextMutArrays = new Set(curCtx.mutArrays);
          if (isFreshArray) nextMutArrays.add(declName.text);
          else nextMutArrays.delete(declName.text);
          const nextCtx: StmtCtx = {
            ...curCtx,
            mutVars: nextMutVars,
            mutArrays: nextMutArrays,
            unaliasedArrays: afterInitUnaliased,
            mutMaps: nextMutMaps,
            nullProtoMaps: nextNullProtoMaps,
            localStaticMaps: nextStaticMaps,
            localStaticRecords: nextStaticRecords,
            protoFreeStrings: nextProtoFree,
            protoFreeOptionVars: nextProtoFreeOpt,
            undefOnlyVars: nextUndefOnly,
            nullOnlyVars: nextNullOnly,
            localRegexes: nextLocalRegexes,
            localJsMaps: nextLocalJsMaps,
            narrowedUnion: nextNarrowedUnion,
            closedStringSets: nextClosedStrings,
            uncheckedCastVars: nextUncheckedCast,
          };
          const inner = go(i + 1, env2, nextCtx);
          return {
            code: `(let ${leanIdent(declName.text)} : ${leanTypeCode(init.type)} := ${init.code}; ${inner.code})`,
            type: inner.type,
            ...(inner.undefOnly ? { undefOnly: true } : {}),
            ...(inner.nullOnly ? { nullOnly: true } : {}),
          };
        });
      };
      return go(0, envIn, sctx);
    }

    // Expression statements: local reassignment (`x = e`, `x += e`, `x++`), `arr.push(v)`, and throwing calls
    if (ts.isExpressionStatement(first)) {
      const e = first.expression;
      // localMap[key] = val
      if (
        ts.isBinaryExpression(e) &&
        e.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isElementAccessExpression(e.left) &&
        ts.isIdentifier(e.left.expression)
      ) {
        const vName = e.left.expression.text;
        const curType = envIn.get(vName);
        if (!curType || !isFunType(curType) || (curType.dom !== "String" && curType.dom !== "Int")) {
          return fail(e, `'${vName}' must be a local object map for '${vName}[k] = v'`);
        }
        if (!sctx.mutMaps?.has(vName)) {
          return fail(e, `cannot mutate '${vName}[...]' on a non-local or parameter object (would mutate caller's object)`);
        }
        const keyNode = e.left.argumentExpression;
        if (
          curType.dom === "String" &&
          !sctx.nullProtoMaps?.has(vName) &&
          !isProtoFreeStringExpr(keyNode, sctx.protoFreeStrings)
        ) {
          return fail(
            e,
            "assigning to a plain object literal with an unrestricted string key may mutate '__proto__'; use Object.create(null) or a closed/proto-free key",
          );
        }
        const keyRaw = transExpr(keyNode, envIn, curType.dom, sctx);
        return bindStmtExcept(keyRaw, envIn, sctx, keyNode, loopStateVars, (kCode, kType) => {
          if (!sameLeanType(kType, curType.dom)) {
            return fail(keyNode, `map key must be ${leanTypeCode(curType.dom)} (got ${leanTypeCode(kType)})`);
          }
          const valExp = isOptionType(curType.cod) ? curType.cod.elem : curType.cod;
          const valRaw = transExpr(e.right, envIn, valExp, sctx);
          return bindStmtExcept(valRaw, envIn, sctx, e.right, loopStateVars, (vCode, vType) => {
            const valCode =
              isOptionType(curType.cod) && sameLeanType(vType, curType.cod.elem)
                ? `(some ${vCode})`
                : coerceExpr({ code: vCode, type: vType }, curType.cod, e.right, `${vName}[k] = v`).code;
            const vLean = leanIdent(vName);
            const kv = freshVar("mapK", envIn);
            const updated = `(fun (${kv} : ${curType.dom}) => if (decide (${kv} = ${kCode})) then ${valCode} else (${vLean} ${kv}))`;
            const inner = transStmts(rest, envIn, dropEscapedUnaliased(sctx, e), loopStateVars);
            return { code: `(let ${vLean} : ${leanTypeCode(curType)} := ${updated}; ${inner.code})`, type: inner.type };
          });
        });
      }
      // x = rhs, x += rhs, x -= rhs, x *= rhs
      if (ts.isBinaryExpression(e) && isAssignOp(e.operatorToken.kind)) {
        if (!ts.isIdentifier(e.left)) return fail(e, "only plain variable assignments are supported");
        const vName = e.left.text;
        const curType = envIn.get(vName);
        if (!curType) return fail(e.left, `unknown variable '${vName}'`);
        if (!sctx.mutVars.has(vName)) return fail(e, `cannot reassign '${vName}' (must be a local 'let' variable)`);
        const rhsRaw = transExpr(e.right, envIn, curType, sctx);
        return bindStmtExcept(rhsRaw, envIn, sctx, e, loopStateVars, (rhsCode, rhsType) => {
          const rhs: TypedExpr = { code: rhsCode, type: rhsType };
          let nextExpr: TypedExpr;
          if (e.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
            nextExpr = coerceExpr(rhs, curType, e, `assignment to '${vName}'`);
          } else if (e.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken && curType === "String" && rhs.type === "String") {
            nextExpr = { code: `(${leanIdent(vName)} ++ ${rhs.code})`, type: "String" };
          } else {
            if (curType !== "Int" || rhs.type !== "Int") fail(e, "compound assignment requires Int operands");
            const opStr = e.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken
              ? "+"
              : e.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken
              ? "-"
              : "*";
            nextExpr = { code: `(${leanIdent(vName)} ${opStr} ${rhs.code})`, type: "Int" };
          }
          const afterAssignCtx = dropEscapedUnaliased(sctx, e.right);
          const nextUnaliased = new Set(afterAssignCtx.unaliasedArrays ?? []);
          nextUnaliased.delete(vName);
          const inner = transStmts(rest, envIn, { ...afterAssignCtx, unaliasedArrays: nextUnaliased }, loopStateVars);
          return { code: `(let ${leanIdent(vName)} : ${leanTypeCode(curType)} := ${nextExpr.code}; ${inner.code})`, type: inner.type };
        });
      }
      // x++, ++x, x--, --x
      if (
        (ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) &&
        (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)
      ) {
        if (!ts.isIdentifier(e.operand)) return fail(e, "++/-- requires a plain variable");
        const vName = e.operand.text;
        const curType = envIn.get(vName);
        if (curType !== "Int") return fail(e, `'${vName}' must be Int for ++/--`);
        if (!sctx.mutVars.has(vName)) return fail(e, `cannot mutate '${vName}' (must be a local 'let' variable)`);
        const opStr = e.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-";
        const inner = transStmts(rest, envIn, sctx, loopStateVars);
        return { code: `(let ${leanIdent(vName)} : Int := (${leanIdent(vName)} ${opStr} 1); ${inner.code})`, type: inner.type };
      }
      // localArr.push(val)
      if (
        ts.isCallExpression(e) &&
        ts.isPropertyAccessExpression(e.expression) &&
        e.expression.name.text === "push" &&
        ts.isIdentifier(e.expression.expression)
      ) {
        if (e.arguments.length !== 1) return fail(e, ".push() takes exactly 1 argument");
        const vName = e.expression.expression.text;
        const curType = envIn.get(vName);
        if (!curType || !isListType(curType)) return fail(e, `'${vName}' must be a local array for .push()`);
        if (!sctx.mutArrays.has(vName)) return fail(e, `cannot call '${vName}.push()' on a parameter array (would mutate caller's array)`);
        const valRaw = transExpr(e.arguments[0]!, envIn, curType.elem, sctx);
        return bindStmtExcept(valRaw, envIn, sctx, e, loopStateVars, (vCode, vType) => {
          const val = coerceExpr({ code: vCode, type: vType }, curType.elem, e.arguments[0]!, `${vName}.push()`);
          const inner = transStmts(rest, envIn, dropEscapedUnaliased(sctx, e), loopStateVars);
          return { code: `(let ${leanIdent(vName)} : ${leanTypeCode(curType)} := (${leanIdent(vName)} ++ [${val.code}]); ${inner.code})`, type: inner.type };
        });
      }
      // localArr.splice(idx, 0, val)
      if (
        ts.isCallExpression(e) &&
        ts.isPropertyAccessExpression(e.expression) &&
        e.expression.name.text === "splice" &&
        ts.isIdentifier(e.expression.expression)
      ) {
        if (e.arguments.length !== 3 || literalIntValue(e.arguments[1]!) !== 0) {
          return fail(e, ".splice() is only supported for single-element insertion: arr.splice(idx, 0, val)");
        }
        const vName = e.expression.expression.text;
        const curType = envIn.get(vName);
        if (!curType || !isListType(curType)) return fail(e, `'${vName}' must be a local array for .splice()`);
        if (!sctx.mutArrays.has(vName)) return fail(e, `cannot call '${vName}.splice()' on a parameter array (would mutate caller's array)`);
        const idxRaw = transExpr(e.arguments[0]!, envIn, "Int", sctx);
        return bindStmtExcept(idxRaw, envIn, sctx, e.arguments[0]!, loopStateVars, (idxCode, idxType) => {
          if (idxType !== "Int") return fail(e.arguments[0]!, ".splice() index must be Int");
          const valRaw = transExpr(e.arguments[2]!, envIn, curType.elem, sctx);
          return bindStmtExcept(valRaw, envIn, sctx, e.arguments[2]!, loopStateVars, (vCode, vType) => {
            const val = coerceExpr({ code: vCode, type: vType }, curType.elem, e.arguments[2]!, `${vName}.splice()`);
            const inner = transStmts(rest, envIn, dropEscapedUnaliased(sctx, e), loopStateVars);
            const vLean = leanIdent(vName);
            const spliced = `(((tsListSlice ${vLean} 0 ${idxCode}) ++ [${val.code}]) ++ (tsListSlice ${vLean} ${idxCode} (${vLean}.length : Int)))`;
            return { code: `(let ${vLean} : ${leanTypeCode(curType)} := ${spliced}; ${inner.code})`, type: inner.type };
          });
        });
      }
      // localArr.sort(cmp)
      if (
        ts.isCallExpression(e) &&
        ts.isPropertyAccessExpression(e.expression) &&
        !e.expression.questionDotToken &&
        e.expression.name.text === "sort" &&
        ts.isIdentifier(e.expression.expression)
      ) {
        const vName = e.expression.expression.text;
        const curType = envIn.get(vName);
        if (!curType || !isListType(curType)) return fail(e, `'${vName}' must be a local array for .sort()`);
        if (!sctx.unaliasedArrays?.has(vName)) {
          return fail(
            e,
            `cannot call '${vName}.sort()' on a parameter, global, or potentially-aliased array (would mutate shared array); copy first with '[...${vName}].sort(...)'`,
          );
        }
        const sorted = transSortCall(e, leanIdent(vName), curType, envIn, sctx, vName);
        const nextCtx = dropEscapedUnaliased(sctx, e.arguments[0]!);
        const inner = transStmts(rest, envIn, nextCtx, loopStateVars);
        return { code: `(let ${leanIdent(vName)} : ${leanTypeCode(curType)} := ${sorted.code}; ${inner.code})`, type: inner.type };
      }
      // Void effect statement inside a void-effect function: thread TsWorld through the call!
      if (sctx.inVoidEffect) {
        const innerE = ts.isVoidExpression(e) ? e.expression : e;
        const eff = transExpr(innerE, envIn, undefined, sctx);
        if (isWorldTransformer(eff.type)) {
          const inner = transStmts(rest, envIn, sctx, loopStateVars);
          return { code: `(let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := (${eff.code} ${WORLD_VAR}); ${inner.code})`, type: inner.type };
        }
      }
      // Throwing call statement inside exception mode (e.g. `assertValid(x);` or `run();`)
      if (sctx.inExcept && ts.isCallExpression(e)) {
        const callRes = transExpr(e, envIn, undefined, sctx);
        if (isExceptType(callRes.type)) {
          return bindStmtExcept(callRes, envIn, sctx, first, loopStateVars, () =>
            transStmts(rest, envIn, sctx, loopStateVars),
          );
        }
      }
      // World-threaded call or dynamic `any[k]` statement whose result is discarded (still updates TsWorld!)
      if (sctx.canUseWorldState && (ts.isCallExpression(e) || ts.isElementAccessExpression(e))) {
        const effRes = transExpr(e, envIn, undefined, sctx);
        if (isWorldValType(effRes.type)) {
          return bindStmtExcept(effRes, envIn, sctx, first, loopStateVars, () =>
            transStmts(rest, envIn, sctx, loopStateVars),
          );
        }
      }
      return fail(first, "unsupported expression statement (only local assignments, ++/--, local arr.push(), and throwing calls are supported)");
    }

    // Structured `for (const x of xs) { ... }` (supports destructuring, break, continue, early return)
    if (ts.isForOfStatement(first)) {
      if (!ts.isVariableDeclarationList(first.initializer) || first.initializer.declarations.length !== 1) {
        return fail(first, "for-of requires a single variable binding: for (const x of xs)");
      }
      const elemDecl = first.initializer.declarations[0]!;
      const iterExpr = transExpr(first.expression, envIn, undefined, sctx);
      if (!isListType(iterExpr.type)) return fail(first.expression, `for-of requires an array/list iterable (got ${leanTypeCode(iterExpr.type)})`);
      recordPureNonPrimRead(first.expression, iterExpr.type);
      const isPat = !ts.isIdentifier(elemDecl.name);
      const isLetLoop = (first.initializer.flags & ts.NodeFlags.Let) !== 0;
      const elemVarName = ts.isIdentifier(elemDecl.name) ? elemDecl.name.text : freshVar("elem", envIn);
      const elemPat = isPat ? { pat: elemDecl.name, at: elemDecl } : undefined;
      const boundNames = new Set<string>();
      collectBindingNames(elemDecl.name, boundNames);
      const bodyStmts = branchStmts(first.statement);
      if (isPat && isLetLoop) {
        for (const bn of boundNames) {
          if (isLocalVarReassigned(bn, [], bodyStmts)) {
            return fail(elemDecl, `reassignment of destructured 'let' loop variable '${bn}' is not supported (only unmodified 'let' destructuring is supported in for-of)`);
          }
        }
      }
      const hasEarlyRet =
        (!loopStateVars || Boolean(sctx.earlyReturn)) &&
        !sctx.inAsync &&
        !sctx.tryTarget &&
        !sctx.inVoidEffect &&
        hasReturnStmt(bodyStmts);
      const hasBrk = hasLoopBreak(bodyStmts);
      const mutated = collectLoopMutations(bodyStmts, envIn, sctx, boundNames, hasEarlyRet);
      if (!hasEarlyRet && mutated.length === 0) {
        if (elemPat) preparePattern(elemPat.pat, leanIdent(elemVarName), iterExpr.type.elem, new Map(envIn), elemPat.at, sctx);
        return transStmts(rest, envIn, sctx, loopStateVars);
      }
      // If iterating `for (const [k, v] of Object.entries(closedRec))` where none of
      // `closedRec`'s declared field names are `Object.prototype` keys, `k` is proto-free.
      let extraProtoFreeKeys: string[] | undefined;
      if (
        ts.isArrayBindingPattern(elemDecl.name) &&
        elemDecl.name.elements.length >= 1 &&
        ts.isBindingElement(elemDecl.name.elements[0]!) &&
        ts.isIdentifier(elemDecl.name.elements[0]!.name) &&
        ts.isCallExpression(first.expression) &&
        ts.isPropertyAccessExpression(first.expression.expression) &&
        ts.isIdentifier(first.expression.expression.expression) &&
        first.expression.expression.expression.text === "Object" &&
        !envIn.has("Object") &&
        first.expression.expression.name.text === "entries" &&
        first.expression.arguments.length === 1
      ) {
        const recArg = transExpr(first.expression.arguments[0]!, envIn, undefined, sctx);
        if (isRecordType(recArg.type) && recArg.type.fields.every((f) => !OBJECT_PROTO_KEYS.has(f.name))) {
          extraProtoFreeKeys = [elemDecl.name.elements[0]!.name.text];
        }
      }
      return emitLoopFold(iterExpr.code, iterExpr.type.elem, elemVarName, bodyStmts, mutated, rest, envIn, sctx, {
        outerLoopState: loopStateVars,
        elemPat,
        hasEarlyRet,
        hasBreak: hasBrk,
        extraProtoFreeKeys,
      });
    }

    // Structured `for` loop: ascending/decrementing, multi-init, extra `&&` guards, break/continue/return, or prior-init `for (; cond; step)`
    if (ts.isForStatement(first)) {
      const analyzed = analyzeForLoop(first);
      if (!analyzed.ok) {
        return fail(first, analyzed.reason);
      }
      if (analyzed.kind === "prior") {
        return emitBoundedPriorLoop(
          first,
          analyzed.idxName,
          analyzed.bound,
          analyzed.dir,
          analyzed.headerStep,
          analyzed.flow,
          analyzed.bodyStmts,
          first.condition!,
          rest,
          envIn,
          sctx,
          loopStateVars,
        );
      }
      const { decls, idxName, startNode, bound, dir, bodyStmts } = analyzed;
      const declNames = new Set<string>(decls.map((d) => (d.name as ts.Identifier).text));
      const hasEarlyRet =
        (!loopStateVars || Boolean(sctx.earlyReturn)) &&
        !sctx.inAsync &&
        !sctx.tryTarget &&
        !sctx.inVoidEffect &&
        hasReturnStmt(bodyStmts);
      const hasBrk = hasLoopBreak(bodyStmts);
      const mutated = collectLoopMutations(bodyStmts, envIn, sctx, declNames, hasEarlyRet);
      if (!hasEarlyRet && mutated.length === 0) {
        return transStmts(rest, envIn, sctx, loopStateVars);
      }

      // Translate `for` initializers in declaration order; extra decls are loop-invariant and scoped strictly to the loop.
      const preEnv = new Map(envIn);
      const extraEnvTypes = new Map<string, LeanType>();
      const extraShadowNames: string[] = [];
      const extraDeclInits = new Map<string, ts.Expression>();
      const letWrappers: ((inner: string) => string)[] = [];
      let startCode = "";
      for (let di = 0; di < decls.length; di++) {
        const d = decls[di]!;
        const dName = (d.name as ts.Identifier).text;
        const dInit = d.initializer!;
        if (dName === idxName) {
          const startT = transExpr(dInit, preEnv, "Int", sctx);
          if (startT.type !== "Int") return fail(dInit, "for-loop start value must be Int");
          const usedByLaterDecl = decls.slice(di + 1).some((later) => later.initializer && exprReferencesAny(later.initializer, new Set([idxName])));
          if (usedByLaterDecl) {
            preEnv.set(idxName, "Int");
            letWrappers.push((inner) => `(let ${leanIdent(idxName)} : Int := ${startT.code}; ${inner})`);
            startCode = leanIdent(idxName);
          } else {
            startCode = startT.code;
          }
        } else {
          const annotated = annotationType(d.type, `variable '${dName}'`, d);
          const initRaw = transExpr(dInit, preEnv, annotated, sctx);
          if (isExceptType(initRaw.type)) {
            return fail(dInit, "throwing calls inside for-loop initializers are not yet modelled in the Lean subset");
          }
          const init = annotated ? coerceExpr(initRaw, annotated, d, `variable '${dName}'`) : initRaw;
          preEnv.set(dName, init.type);
          extraEnvTypes.set(dName, init.type);
          extraShadowNames.push(dName);
          extraDeclInits.set(dName, dInit);
          letWrappers.push((inner) => `(let ${leanIdent(dName)} : ${leanTypeCode(init.type)} := ${init.code}; ${inner})`);
        }
      }
      const wrapFold =
        letWrappers.length > 0
          ? (inner: string): string => {
            let acc = inner;
            for (let wi = letWrappers.length - 1; wi >= 0; wi--) acc = letWrappers[wi]!(acc);
            return acc;
          }
          : undefined;

      // Smart direct-list lowering when looping ascending 0..xs.length or 1..xs.length and i is only used as xs[i].
      const startLit = literalIntValue(startNode);
      if (dir === "up" && !bound.inclusive && bound.extraConds.length === 0 && (startLit === 0 || startLit === 1)) {
        let resolvedEnd: ts.Expression = bound.endNode;
        let canSkipExtraWrap = decls.length === 1;
        if (
          ts.isIdentifier(bound.endNode) &&
          extraDeclInits.has(bound.endNode.text) &&
          decls.length === 2 &&
          !stmtsReferenceIdent(bodyStmts, bound.endNode.text)
        ) {
          resolvedEnd = extraDeclInits.get(bound.endNode.text)!;
          canSkipExtraWrap = true;
        }
        if (
          canSkipExtraWrap &&
          ts.isPropertyAccessExpression(resolvedEnd) &&
          resolvedEnd.name.text === "length" &&
          ts.isIdentifier(resolvedEnd.expression)
        ) {
          const arrName = resolvedEnd.expression.text;
          const arrType = envIn.get(arrName);
          if (arrType && isListType(arrType) && !mutated.includes(arrName) && onlyIndexedAccess(bodyStmts, arrName, idxName)) {
            const elemVar = freshVar("el", envIn);
            const listCode = startLit === 0 ? leanIdent(arrName) : `(List.drop 1 ${leanIdent(arrName)})`;
            const subSctx = { ...sctx, indexSub: { arrName, idxName, elemVar, elemType: arrType.elem } };
            return emitLoopFold(listCode, arrType.elem, elemVar, bodyStmts, mutated, rest, envIn, subSctx, {
              outerLoopState: loopStateVars,
              hasEarlyRet,
              hasBreak: hasBrk,
            });
          }
        }
      }

      const endT = transExpr(bound.endNode, preEnv, "Int", sctx);
      if (endT.type !== "Int") return fail(bound.endNode, "for-loop bound must be Int");
      const rangeCode =
        dir === "up"
          ? `(tsRange ${startCode} ${bound.inclusive ? `(${endT.code} + 1)` : endT.code})`
          : `(tsRangeDown ${startCode} ${bound.inclusive ? `(${endT.code} - 1)` : endT.code})`;
      return emitLoopFold(rangeCode, "Int", idxName, bodyStmts, mutated, rest, envIn, sctx, {
        outerLoopState: loopStateVars,
        hasEarlyRet,
        hasBreak: hasBrk,
        guardExprs: bound.extraConds,
        wrapFold,
        bodyEnvExtras: extraEnvTypes,
        extraShadowNames,
      });
    }

    // Exact-bounded monotonic `while (cond) { ... }` loop
    if (ts.isWhileStatement(first)) {
      const analyzed = analyzeWhileLoop(first);
      if (!analyzed.ok) {
        return fail(first, analyzed.reason);
      }
      return emitBoundedPriorLoop(
        first,
        analyzed.idxName,
        analyzed.bound,
        analyzed.dir,
        0,
        analyzed.flow,
        analyzed.bodyStmts,
        first.expression,
        rest,
        envIn,
        sctx,
        loopStateVars,
      );
    }

    if (ts.isIfStatement(first)) {
      sctx = dropEscapedUnaliased(sctx, first.expression);
      // Join-point lowering for sequential pure-mutation `if` statements (e.g. `if (c) { fields.push(...); }`)
      // so `rest` is emitted once instead of duplicated exponentially across 2^N paths.
      const isRealRest = rest.length > 0 && !(rest.length === 1 && rest[0]!.pos < 0 && ts.isReturnStatement(rest[0]!));
      if (
        isRealRest &&
        !loopStateVars &&
        !sctx.inAsync &&
        !sctx.inExcept &&
        !sctx.inVoidEffect &&
        !sctx.mutMaps?.size
      ) {
        const collectPureIfMutated = (node: ts.Statement): Set<string> | undefined => {
          const mutated = new Set<string>();
          let ok = true;
          const scanStmt = (s: ts.Node): void => {
            if (!ok) return;
            if (ts.isArrowFunction(s) || ts.isFunctionExpression(s) || ts.isFunctionDeclaration(s)) return;
            if (
              ts.isReturnStatement(s) ||
              ts.isThrowStatement(s) ||
              ts.isBreakStatement(s) ||
              ts.isContinueStatement(s) ||
              ts.isTryStatement(s) ||
              ts.isForStatement(s) ||
              ts.isForOfStatement(s) ||
              ts.isForInStatement(s) ||
              ts.isWhileStatement(s) ||
              ts.isDoStatement(s) ||
              ts.isSwitchStatement(s)
            ) {
              ok = false;
              return;
            }
            if (ts.isVariableDeclaration(s)) {
              const bound = new Set<string>();
              collectBindingNames(s.name, bound);
              for (const b of bound) {
                if (sctx.mutVars.has(b) || sctx.mutArrays.has(b)) {
                  ok = false;
                  return;
                }
              }
            }
            if (
              ts.isBinaryExpression(s) &&
              s.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
              s.operatorToken.kind <= ts.SyntaxKind.LastAssignment
            ) {
              if (ts.isIdentifier(s.left) && sctx.mutVars.has(s.left.text)) {
                mutated.add(s.left.text);
              } else {
                ok = false;
                return;
              }
            }
            if (
              (ts.isPrefixUnaryExpression(s) || ts.isPostfixUnaryExpression(s)) &&
              (s.operator === ts.SyntaxKind.PlusPlusToken || s.operator === ts.SyntaxKind.MinusMinusToken)
            ) {
              if (ts.isIdentifier(s.operand) && sctx.mutVars.has(s.operand.text)) {
                mutated.add(s.operand.text);
              } else {
                ok = false;
                return;
              }
            }
            if (
              ts.isCallExpression(s) &&
              ts.isPropertyAccessExpression(s.expression) &&
              !s.expression.questionDotToken &&
              (s.expression.name.text === "push" || s.expression.name.text === "sort")
            ) {
              if (
                ts.isIdentifier(s.expression.expression) &&
                (s.expression.name.text === "sort"
                  ? sctx.unaliasedArrays?.has(s.expression.expression.text)
                  : sctx.mutArrays.has(s.expression.expression.text))
              ) {
                mutated.add(s.expression.expression.text);
              } else {
                ok = false;
                return;
              }
            }
            ts.forEachChild(s, scanStmt);
          };
          scanStmt(node);
          return ok ? mutated : undefined;
        };
        const mutatedByIf =
          collectEscapedArrays(first, sctx.unaliasedArrays).size === 0 ? collectPureIfMutated(first) : undefined;
        if (mutatedByIf && mutatedByIf.size === 1) {
          const [targetVar] = mutatedByIf;
          const targetType = envIn.get(targetVar!);
          if (targetType) {
            const retStmt = ts.factory.createReturnStatement(ts.factory.createIdentifier(targetVar!));
            const ifOnly = transStmts([first, retStmt], envIn, { ...sctx, expectedReturn: targetType }, undefined);
            return bindStmtExcept(ifOnly, envIn, sctx, first, undefined, (vCode, vType) => {
              const nextEnv = new Map(envIn);
              nextEnv.set(targetVar!, vType);
              const tail = transStmts(rest, nextEnv, dropEscapedUnaliased(sctx, first), undefined);
              return {
                code: `(let ${leanIdent(targetVar!)} : ${leanTypeCode(vType)} := ${vCode}; ${tail.code})`,
                type: tail.type,
              };
            });
          }
        }
      }
      const BUILTIN_SHADOW_NAMES = new Set([
        "undefined", "Math", "Number", "Object", "Array", "Boolean", "Promise", "Set",
        "Error", "TypeError", "RangeError", "SyntaxError", "ReferenceError", "URIError", "EvalError",
        "String", "RegExp", "Date", "JSON", "Map", "NaN", "Infinity", "Symbol", "BigInt", "isPromise",
      ]);
      const isOuterBlockScopeName = (name: string): boolean =>
        envIn.has(name) ||
        Boolean(sctx.localJsMaps?.has(name)) ||
        Boolean(sctx.localRegexes?.has(name)) ||
        Boolean(sctx.localStaticMaps?.has(name)) ||
        Boolean(sctx.localStaticRecords?.has(name)) ||
        Boolean(sctx.narrowedUnion?.has(name)) ||
        (loopStateVars?.includes(name) ?? false) ||
        currentMod.fnLikes.has(name) ||
        currentMod.globalDecls.has(name) ||
        currentMod.enums.has(name) ||
        currentMod.imports.has(name) ||
        currentMod.namespaceImports.has(name) ||
        currentMod.typeEnv.enums.has(name) ||
        globalDeclMap.has(name) ||
        BUILTIN_SHADOW_NAMES.has(name);
      const checkBlockFallthroughShadowing = (stmts: readonly ts.Statement[], scopeKind: string): void => {
        if (alwaysTerminates(stmts)) return;
        for (const s of stmts) {
          if (
            ts.isFunctionDeclaration(s) ||
            ts.isForOfStatement(s) ||
            ts.isForInStatement(s) ||
            ts.isWhileStatement(s) ||
            ts.isDoStatement(s)
          ) {
            continue;
          }
          if (ts.isForStatement(s)) {
            if (s.initializer && ts.isVariableDeclarationList(s.initializer)) {
              for (const d of s.initializer.declarations) {
                const names = new Set<string>();
                collectBindingNames(d.name, names);
                for (const name of names) {
                  if (isOuterBlockScopeName(name)) {
                    fail(d, `local variable '${name}' in ${scopeKind} shadows an outer binding across block exit (rename the local variable)`);
                  }
                }
              }
            }
            continue;
          }
          if (ts.isVariableStatement(s)) {
            for (const d of s.declarationList.declarations) {
              const names = new Set<string>();
              collectBindingNames(d.name, names);
              for (const name of names) {
                if (isOuterBlockScopeName(name)) {
                  fail(d, `local variable '${name}' in ${scopeKind} shadows an outer binding across block exit (rename the local variable)`);
                }
              }
            }
            continue;
          }
          if (ts.isBlock(s)) {
            checkBlockFallthroughShadowing(s.statements, scopeKind);
            continue;
          }
          if (ts.isIfStatement(s)) {
            checkBlockFallthroughShadowing(branchStmts(s.thenStatement), scopeKind);
            if (s.elseStatement) checkBlockFallthroughShadowing(branchStmts(s.elseStatement), scopeKind);
            continue;
          }
          if (ts.isTryStatement(s)) {
            checkBlockFallthroughShadowing(s.tryBlock.statements, scopeKind);
            if (s.catchClause) {
              if (s.catchClause.variableDeclaration) {
                const names = new Set<string>();
                collectBindingNames(s.catchClause.variableDeclaration.name, names);
                for (const name of names) {
                  if (isOuterBlockScopeName(name)) {
                    fail(s.catchClause, `catch variable '${name}' in ${scopeKind} shadows an outer binding across block exit (rename the catch variable)`);
                  }
                }
              }
              checkBlockFallthroughShadowing(s.catchClause.block.statements, scopeKind);
            }
            if (s.finallyBlock) checkBlockFallthroughShadowing(s.finallyBlock.statements, scopeKind);
            continue;
          }
          if (ts.isSwitchStatement(s)) {
            for (const c of s.caseBlock.clauses) checkBlockFallthroughShadowing(c.statements, scopeKind);
            continue;
          }
        }
      };
      // Discriminated-union tag narrowing: `if (res.ok)` / `if (!res.ok)` / `if (res.kind === "ok")`
      const tuCheck = parseTaggedUnionCheck(first.expression, envIn, sctx.mutVars);
      if (tuCheck) {
        const { varName, unionType, matchIdx, negated } = tuCheck;
        const transScopedIfBranch = (
          branchStmt: ts.Statement | undefined,
          brEnv: Map<string, LeanType>,
          brCtx: StmtCtx,
        ): TypedExpr => {
          if (!branchStmt) return transStmts(rest, brEnv, brCtx, loopStateVars);
          const bStmts = branchStmts(branchStmt);
          if (rest.length === 0 || alwaysTerminates(bStmts)) {
            return transStmts(bStmts, brEnv, brCtx, loopStateVars);
          }
          checkBlockFallthroughShadowing(bStmts, "if branch");
          return transStmts([...bStmts, ...rest], brEnv, brCtx, loopStateVars);
        };
        const alreadyNarrowed = sctx.narrowedUnion?.get(varName);
        if (alreadyNarrowed && sameLeanType(alreadyNarrowed.unionType, unionType)) {
          const takeThen = negated ? alreadyNarrowed.branchIdx !== matchIdx : alreadyNarrowed.branchIdx === matchIdx;
          const chosenStmt = takeThen ? first.thenStatement : first.elseStatement;
          return transScopedIfBranch(chosenStmt, new Map(envIn), sctx);
        }
        const vLean = leanIdent(varName);
        const len = unionType.branches.length;
        const armResults: { pat: string; expr: TypedExpr }[] = [];
        for (let bi = 0; bi < len; bi++) {
          const pVar = freshVar(`${varName}_p`, envIn);
          const nextNarrow = new Map(sctx.narrowedUnion ?? []);
          nextNarrow.set(varName, { unionType, branchIdx: bi, payloadVar: pVar });
          const brCtx: StmtCtx = { ...sctx, narrowedUnion: nextNarrow };
          const takeThen = negated ? bi !== matchIdx : bi === matchIdx;
          const chosenStmt = takeThen ? first.thenStatement : first.elseStatement;
          const armExpr = transScopedIfBranch(chosenStmt, new Map(envIn), brCtx);
          armResults.push({ pat: taggedUnionPat(bi, len, pVar), expr: armExpr });
        }
        const unifiedArms = armResults.map((a) => a.expr);
        for (let i = 1; i < unifiedArms.length; i++) {
          const [u0, ui] = unifyBranches(unifiedArms[0]!, unifiedArms[i]!, first, "'if'");
          unifiedArms[0] = u0;
          unifiedArms[i] = ui;
        }
        const unifiedType = unifiedArms[0]!.type;
        for (let i = 0; i < unifiedArms.length; i++) {
          if (!sameLeanType(unifiedArms[i]!.type, unifiedType)) {
            unifiedArms[i] = coerceExpr(unifiedArms[i]!, unifiedType, first, "'if'");
          }
        }
        const armsCode = armResults.map((a, i) => `| ${a.pat} => ${unifiedArms[i]!.code}`).join(" ");
        return { code: `(match ${vLean} with ${armsCode})`, type: unifiedType };
      }

      // Sound optional-field `'prop' in obj` guard: `if (!('prop' in obj)) { return false; } return <expr>;`
      // ONLY when `<expr>` provably evaluates to `false` whenever `obj.prop` is nullish (invariant to absent vs undefined).
      if (!first.elseStatement && rest.length === 1 && ts.isReturnStatement(rest[0]!) && rest[0]!.expression) {
        const inOpt = parseOptionalFieldInCheck(first.expression, envIn, sctx.mutVars);
        if (inOpt && inOpt.negated) {
          const thenList = branchStmts(first.thenStatement);
          if (
            thenList.length === 1 &&
            ts.isReturnStatement(thenList[0]!) &&
            thenList[0]!.expression &&
            thenList[0]!.expression.kind === ts.SyntaxKind.FalseKeyword &&
            isProvablyFalseWhenFieldNullish(rest[0]!.expression, inOpt.varName, inOpt.propName, envIn, sctx)
          ) {
            return transStmts(rest, envIn, sctx, loopStateVars);
          }
        }
      }
      // Narrow `if (typeof x === "object" && x !== null)` / `if (x !== null && typeof x === "object")`
      // and negated `if (typeof x !== "object" || x === null)` / `if (x === null || typeof x !== "object")`
      // (and `if (typeof x === "object")` / `if (typeof x !== "object")` ONLY when `x` is strictly `undefOnly`).
      {
        let condU = first.expression;
        while (ts.isParenthesizedExpression(condU)) condU = condU.expression;
        let optObjNarrow: { varName: string; innerType: LeanType; negated: boolean } | undefined;
        if (ts.isBinaryExpression(condU) && condU.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
          const tL = parseTypeofObjectOnOption(condU.left, envIn, sctx.mutVars);
          const nR = parseNullCheck(condU.right, envIn);
          if (tL && !tL.negated && nR && !nR.isNullCheck && tL.varName === nR.varName) {
            optObjNarrow = { varName: tL.varName, innerType: tL.innerType, negated: false };
          } else {
            const nL = parseNullCheck(condU.left, envIn);
            const tR = parseTypeofObjectOnOption(condU.right, envIn, sctx.mutVars);
            if (nL && !nL.isNullCheck && tR && !tR.negated && nL.varName === tR.varName) {
              optObjNarrow = { varName: tR.varName, innerType: tR.innerType, negated: false };
            }
          }
        } else if (ts.isBinaryExpression(condU) && condU.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
          const tL = parseTypeofObjectOnOption(condU.left, envIn, sctx.mutVars);
          const nR = parseNullCheck(condU.right, envIn);
          if (tL && tL.negated && nR && nR.isNullCheck && tL.varName === nR.varName) {
            optObjNarrow = { varName: tL.varName, innerType: tL.innerType, negated: true };
          } else {
            const nL = parseNullCheck(condU.left, envIn);
            const tR = parseTypeofObjectOnOption(condU.right, envIn, sctx.mutVars);
            if (nL && nL.isNullCheck && tR && tR.negated && nL.varName === tR.varName) {
              optObjNarrow = { varName: tR.varName, innerType: tR.innerType, negated: true };
            }
          }
        } else {
          const tOnly = parseTypeofObjectOnOption(condU, envIn, sctx.mutVars);
          if (tOnly && sctx.undefOnlyVars?.has(tOnly.varName)) {
            optObjNarrow = tOnly;
          }
        }
        if (optObjNarrow) {
          const { varName, innerType, negated } = optObjNarrow;
          const vLean = leanIdent(varName);
          const thenList = [...branchStmts(first.thenStatement), ...rest];
          const elseList = first.elseStatement ? [...branchStmts(first.elseStatement), ...rest] : rest;
          const objStmts = negated ? elseList : thenList;
          const nonObjStmts = negated ? thenList : elseList;
          const noneRes = transStmts(nonObjStmts, new Map(envIn), sctx, loopStateVars);
          let someRes: TypedExpr;
          if (isTypeofUnionType(innerType)) {
            const objIdx = innerType.branches.findIndex((b) => b.tag === "object");
            const uEnv = new Map(envIn);
            uEnv.set(varName, innerType);
            someRes = emitTypeofUnionMatch(varName, innerType, uEnv, first, "'if'", (bi, armEnv) =>
              transStmts(bi === objIdx ? objStmts : nonObjStmts, armEnv, sctx, loopStateVars),
            );
          } else {
            const narrowEnv = new Map(envIn);
            narrowEnv.set(varName, innerType);
            someRes = transStmts(objStmts, narrowEnv, sctx, loopStateVars);
          }
          const [noneU, someU] = unifyBranches(noneRes, someRes, first, "'if'");
          return {
            code: `(Option.elim ${vLean} ${noneU.code} (fun (${vLean} : ${leanTypeCode(innerType)}) => ${someU.code}))`,
            type: noneU.type,
          };
        }
      }
      // `if (typeof x === "string")` / `if (Array.isArray(x))` narrowing on typeof-discriminated union
      const tyuCheck = parseTypeofUnionCheck(first.expression, envIn, sctx.mutVars, sctx.uncheckedCastVars);
      if (tyuCheck) {
        const { varName, unionType, matchIdx, negated } = tyuCheck;
        return emitTypeofUnionMatch(varName, unionType, envIn, first, "'if'", (bi, armEnv) => {
          const takeThen = negated ? bi !== matchIdx : bi === matchIdx;
          const armStmts = takeThen
            ? [...branchStmts(first.thenStatement), ...rest]
            : first.elseStatement
            ? [...branchStmts(first.elseStatement), ...rest]
            : rest;
          return transStmts(armStmts, armEnv, sctx, loopStateVars);
        });
      }

      // `if (err instanceof Error)` / `if (err instanceof SubError)` narrowing on TsErr
      const iofCheck = parseInstanceOfErrorCheck(first.expression, envIn, sctx.mutVars);
      if (iofCheck) {
        const { varName, negated, isBaseError, targetTag } = iofCheck;
        const vLean = leanIdent(varName);
        const cVar = freshVar(`${varName}_ctor`, envIn);
        const nVar = freshVar(`${varName}_name`, envIn);
        const mVar = freshVar(`${varName}_msg`, envIn);
        const errEnv = new Map(envIn);
        errEnv.set(varName, "TsError");
        const thenRaw = transStmts(
          [...branchStmts(first.thenStatement), ...rest],
          negated ? new Map(envIn) : errEnv,
          sctx,
          loopStateVars,
        );
        const elseRaw = first.elseStatement
          ? transStmts([...branchStmts(first.elseStatement), ...rest], negated ? errEnv : new Map(envIn), sctx, loopStateVars)
          : transStmts(rest, negated ? errEnv : new Map(envIn), sctx, loopStateVars);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
        const errCode = negated ? elseT.code : thenT.code;
        const otherCode = negated ? thenT.code : elseT.code;
        const errBind = `(let ${vLean} : (String × String × String) := (${cVar}, ${nVar}, ${mVar}); ${errCode})`;
        if (isBaseError) {
          return {
            code: `(match ${vLean} with | .errObj ${cVar} ${nVar} ${mVar} => ${errBind} | _ => ${otherCode})`,
            type: thenT.type,
          };
        }
        const tags = collectMatchingErrorTags(targetTag);
        const tagCond = tags.map((t) => `(decide (${cVar} = ${JSON.stringify(t)}))`).join(" || ");
        return {
          code: `(match ${vLean} with | .errObj ${cVar} ${nVar} ${mVar} => (if (${tagCond}) then ${errBind} else ${otherCode}) | _ => ${otherCode})`,
          type: thenT.type,
        };
      }

      // TsAsync `isPromise(x)` narrowing
      const isProm = parseIsPromiseCheck(first.expression, envIn);
      if (isProm) {
        const { varName, negated, innerType } = isProm;
        const vLean = leanIdent(varName);
        const syncEnv = new Map(envIn);
        syncEnv.set(varName, innerType);
        const thenRaw = transStmts(
          [...branchStmts(first.thenStatement), ...rest],
          negated ? syncEnv : new Map(envIn),
          sctx,
          loopStateVars,
        );
        const elseRaw = first.elseStatement
          ? transStmts([...branchStmts(first.elseStatement), ...rest], negated ? new Map(envIn) : syncEnv, sctx, loopStateVars)
          : transStmts(rest, negated ? new Map(envIn) : syncEnv, sctx, loopStateVars);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
        const syncCode = negated ? thenT.code : elseT.code;
        const promCode = negated ? elseT.code : thenT.code;
        return {
          code: `(match ${vLean} with | .sync ${vLean} => ${syncCode} | _ => ${promCode})`,
          type: thenT.type,
        };
      }

      // Option null/undefined narrowing: `if (x !== null)` / `if (x === null)`
      const nullCheck = parseNullCheck(first.expression, envIn);
      if (nullCheck) {
        const { varName, isNullCheck, innerType } = nullCheck;
        const narrowEnv = new Map(envIn);
        narrowEnv.set(varName, innerType);
        const narrowCtx: StmtCtx =
          innerType === "String" && sctx.protoFreeOptionVars?.has(varName)
            ? { ...sctx, protoFreeStrings: new Set([...(sctx.protoFreeStrings ?? []), varName]) }
            : sctx;
        const thenRaw = transStmts(
          [...branchStmts(first.thenStatement), ...rest],
          isNullCheck ? new Map(envIn) : narrowEnv,
          isNullCheck ? sctx : narrowCtx,
          loopStateVars,
        );
        const elseRaw = first.elseStatement
          ? transStmts(
            [...branchStmts(first.elseStatement), ...rest],
            isNullCheck ? narrowEnv : new Map(envIn),
            isNullCheck ? narrowCtx : sctx,
            loopStateVars,
          )
          : transStmts(rest, isNullCheck ? narrowEnv : new Map(envIn), isNullCheck ? narrowCtx : sctx, loopStateVars);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
        const noneBranch = isNullCheck ? thenT.code : elseT.code;
        const someBranch = isNullCheck ? elseT.code : thenT.code;
        const vLean = leanIdent(varName);
        return {
          code: `(Option.elim ${vLean} ${noneBranch} (fun (${vLean} : ${leanTypeCode(innerType)}) => ${someBranch}))`,
          type: thenT.type,
        };
      }
      // Sound runtime type-predicate Option narrowing: `if (!isObject(x))` / `if (!isObject(x.prop))`
      // ONLY fires when the predicate's actual runtime body provably returns `false` on `none` and `true` on `some`
      // (never trusts `x is T` annotations!).
      {
        let condExpr = first.expression;
        while (ts.isParenthesizedExpression(condExpr)) condExpr = condExpr.expression;
        let negated = false;
        if (ts.isPrefixUnaryExpression(condExpr) && condExpr.operator === ts.SyntaxKind.ExclamationToken) {
          negated = true;
          condExpr = condExpr.operand;
          while (ts.isParenthesizedExpression(condExpr)) condExpr = condExpr.expression;
        }
        if (ts.isCallExpression(condExpr) && condExpr.arguments.length === 1 && ts.isIdentifier(condExpr.expression) && !envIn.has(condExpr.expression.text)) {
          const calleeName = condExpr.expression.text;
          const resolved = resolveIdentInMod(currentMod, calleeName, condExpr);
          let predKind: RuntimeTypePredKind | undefined;
          if (resolved?.kind === "fn" && reachableRuntimePredFns.has(resolved.canon)) {
            predKind = reachableRuntimePredFns.get(resolved.canon);
          } else if (resolved?.kind === "library") {
            try {
              const targetTmp = transExpr(condExpr.arguments[0]!, envIn, undefined, sctx);
              const libDef = inferLibraryFunction(resolved.spec, resolved.exportedName, [targetTmp.type], dirname(resolve(fileName)));
              if (libDef.kind === "direct" && libDef.term.k === "typePred") predKind = libDef.term.pred;
            } catch {
              // ignore; fall through to standard translation
            }
          }
          if (predKind === "object" || predKind === "string" || predKind === "number" || predKind === "boolean") {
            let targetNode = condExpr.arguments[0]!;
            while (ts.isParenthesizedExpression(targetNode)) targetNode = targetNode.expression;
            const isPlainVar = ts.isIdentifier(targetNode) && !sctx.mutVars.has(targetNode.text);
            const isImmProp =
              ts.isPropertyAccessExpression(targetNode) &&
              !targetNode.questionDotToken &&
              ts.isIdentifier(targetNode.expression) &&
              !sctx.mutVars.has(targetNode.expression.text);
            if (isPlainVar || isImmProp) {
              const targetRaw = transExpr(targetNode, envIn, undefined, sctx);
              if (!isExceptType(targetRaw.type) && isOptionType(targetRaw.type)) {
                const innerType = targetRaw.type.elem;
                let innerAlwaysTrue = false;
                try {
                  const testPred = emitRuntimeTypePred(predKind, "_v", innerType, undefined, envIn, sctx, condExpr);
                  innerAlwaysTrue = testPred.code === "true";
                } catch {
                  innerAlwaysTrue = false;
                }
                if (innerAlwaysTrue) {
                  const thenStmts = branchStmts(first.thenStatement);
                  const isEmptyLiteralEarlyReturn =
                    !first.elseStatement &&
                    !loopStateVars &&
                    sctx.expectedReturn === undefined &&
                    thenStmts.length === 1 &&
                    ts.isReturnStatement(thenStmts[0]!) &&
                    thenStmts[0]!.expression !== undefined &&
                    ((ts.isObjectLiteralExpression(thenStmts[0]!.expression) && thenStmts[0]!.expression.properties.length === 0) ||
                      (ts.isArrayLiteralExpression(thenStmts[0]!.expression) && thenStmts[0]!.expression.elements.length === 0));
                  const binderName = isPlainVar
                    ? leanIdent((targetNode as ts.Identifier).text)
                    : freshVar(`${(targetNode as ts.PropertyAccessExpression).name.text}_val`, envIn);
                  const narrowEnv = new Map(envIn);
                  let narrowCtx = sctx;
                  if (isPlainVar) {
                    narrowEnv.set((targetNode as ts.Identifier).text, innerType);
                  } else {
                    const propKey = `${((targetNode as ts.PropertyAccessExpression).expression as ts.Identifier).text}.${(targetNode as ts.PropertyAccessExpression).name.text}`;
                    const nextNarrowProps = new Map(sctx.narrowedProps ?? []);
                    nextNarrowProps.set(propKey, { code: binderName, type: innerType });
                    narrowCtx = { ...sctx, narrowedProps: nextNarrowProps };
                  }
                  let thenRaw: TypedExpr;
                  let elseRaw: TypedExpr;
                  if (isEmptyLiteralEarlyReturn && negated) {
                    elseRaw = transStmts(rest, narrowEnv, narrowCtx, loopStateVars);
                    thenRaw = transStmts(thenStmts, new Map(envIn), { ...sctx, expectedReturn: elseRaw.type }, loopStateVars);
                  } else {
                    thenRaw = transStmts(
                      [...thenStmts, ...rest],
                      negated ? new Map(envIn) : narrowEnv,
                      negated ? sctx : narrowCtx,
                      loopStateVars,
                    );
                    elseRaw = first.elseStatement
                      ? transStmts(
                        [...branchStmts(first.elseStatement), ...rest],
                        negated ? narrowEnv : new Map(envIn),
                        negated ? narrowCtx : sctx,
                        loopStateVars,
                      )
                      : transStmts(rest, negated ? narrowEnv : new Map(envIn), negated ? narrowCtx : sctx, loopStateVars);
                  }
                  const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
                  const noneBranch = negated ? thenT.code : elseT.code;
                  const someBranch = negated ? elseT.code : thenT.code;
                  return {
                    code: `(Option.elim ${targetRaw.code} ${noneBranch} (fun (${binderName} : ${leanTypeCode(innerType)}) => ${someBranch}))`,
                    type: thenT.type,
                  };
                }
              }
            }
          }
        }
      }
      // Narrow `if (x !== null && rhs)` / `if (hit && rhs)` (for always-truthy Option)
      if (
        ts.isBinaryExpression(first.expression) &&
        first.expression.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken
      ) {
        const leftCheck = parseNullOrAlwaysTruthyCheck(first.expression.left, envIn, sctx.mutVars);
        if (leftCheck && !leftCheck.isNullCheck) {
          const { varName, innerType } = leftCheck;
          const vLean = leanIdent(varName);
          const narrowEnv = new Map(envIn);
          narrowEnv.set(varName, innerType);
          const rhsCond = transExpr(first.expression.right, narrowEnv, "Bool", sctx);
          const thenRaw = transStmts([...branchStmts(first.thenStatement), ...rest], narrowEnv, sctx, loopStateVars);
          const elseRaw = first.elseStatement
            ? transStmts([...branchStmts(first.elseStatement), ...rest], new Map(envIn), sctx, loopStateVars)
            : transStmts(rest, new Map(envIn), sctx, loopStateVars);
          if (isWorldValType(rhsCond.type) && rhsCond.type.snd === "Bool") {
            const thenW = loopStateVars ? thenRaw : liftToWorldVal(thenRaw);
            const elseW = loopStateVars ? elseRaw : liftToWorldVal(elseRaw);
            const [thenT, elseT] = unifyBranches(thenW, elseW, first, "'if'");
            const p = freshVar("wRes", narrowEnv);
            const bv = freshVar("wVal", narrowEnv);
            const someBody = `(let ${p} : ${leanTypeCode(rhsCond.type)} := ${rhsCond.code}; let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := ${p}.1; let ${bv} : Bool := ${p}.2; if ${bv} then ${thenT.code} else ${elseT.code})`;
            return {
              code: `(Option.elim ${vLean} ${elseT.code} (fun (${vLean} : ${leanTypeCode(innerType)}) => ${someBody}))`,
              type: thenT.type,
            };
          }
          if (rhsCond.type !== "Bool") fail(first.expression.right, "&& right operand must be Bool");
          const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
          return {
            code: `(Option.elim ${vLean} ${elseT.code} (fun (${vLean} : ${leanTypeCode(innerType)}) => (if ${rhsCond.code} then ${thenT.code} else ${elseT.code})))`,
            type: thenT.type,
          };
        }
      }
      // Narrow `if (x === null || rhs)` / `if (!x || rhs)` (for always-truthy Option)
      if (
        ts.isBinaryExpression(first.expression) &&
        first.expression.operatorToken.kind === ts.SyntaxKind.BarBarToken
      ) {
        const leftCheck = parseNullOrAlwaysTruthyCheck(first.expression.left, envIn, sctx.mutVars);
        if (leftCheck && leftCheck.isNullCheck) {
          const { varName, innerType } = leftCheck;
          const vLean = leanIdent(varName);
          const narrowEnv = new Map(envIn);
          narrowEnv.set(varName, innerType);
          const rhsCond = transExpr(first.expression.right, narrowEnv, "Bool", sctx);
          const thenRaw = transStmts([...branchStmts(first.thenStatement), ...rest], new Map(envIn), sctx, loopStateVars);
          const elseRaw = first.elseStatement
            ? transStmts([...branchStmts(first.elseStatement), ...rest], narrowEnv, sctx, loopStateVars)
            : transStmts(rest, narrowEnv, sctx, loopStateVars);
          if (isWorldValType(rhsCond.type)) {
            const rInner = rhsCond.type.snd;
            const p = freshVar("wRes", narrowEnv);
            const bv = freshVar("wVal", narrowEnv);
            const condCode = rInner === "Bool" ? bv : toJsBool(bv, rInner, narrowEnv, first.expression.right, "'||' condition", false);
            const thenW = loopStateVars ? thenRaw : liftToWorldVal(thenRaw);
            const elseW = loopStateVars ? elseRaw : liftToWorldVal(elseRaw);
            const [thenT, elseT] = unifyBranches(thenW, elseW, first, "'if'");
            const someBody = `(let ${p} : ${leanTypeCode(rhsCond.type)} := ${rhsCond.code}; let ${WORLD_VAR} : ${leanTypeCode(WORLD_TYPE)} := ${p}.1; let ${bv} : ${leanTypeCode(rInner)} := ${p}.2; if ${condCode} then ${thenT.code} else ${elseT.code})`;
            return {
              code: `(Option.elim ${vLean} ${thenT.code} (fun (${vLean} : ${leanTypeCode(innerType)}) => ${someBody}))`,
              type: thenT.type,
            };
          }
          const rhsBool = rhsCond.type === "Bool" ? rhsCond.code : toJsBool(rhsCond.code, rhsCond.type, narrowEnv, first.expression.right, "'||' condition", false);
          const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
          return {
            code: `(Option.elim ${vLean} ${thenT.code} (fun (${vLean} : ${leanTypeCode(innerType)}) => (if ${rhsBool} then ${thenT.code} else ${elseT.code})))`,
            type: thenT.type,
          };
        }
      }

      // Narrow `closedStringSets` across `if (v === "lit")` / `if (v !== "lit")`
      let thenClosedCtx = sctx;
      let elseClosedCtx = sctx;
      if (ts.isBinaryExpression(first.expression)) {
        const op = first.expression.operatorToken.kind;
        const isEqLit = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken;
        const isNeqLit = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken;
        if (isEqLit || isNeqLit) {
          let idNode: ts.Identifier | undefined;
          let litText: string | undefined;
          if (ts.isIdentifier(first.expression.left) && ts.isStringLiteral(first.expression.right)) {
            idNode = first.expression.left;
            litText = first.expression.right.text;
          } else if (ts.isIdentifier(first.expression.right) && ts.isStringLiteral(first.expression.left)) {
            idNode = first.expression.right;
            litText = first.expression.left.text;
          }
          if (idNode && litText !== undefined && !sctx.mutVars.has(idNode.text) && sctx.closedStringSets?.has(idNode.text)) {
            const curSet = sctx.closedStringSets.get(idNode.text)!;
            const eqMap = new Map(sctx.closedStringSets);
            eqMap.set(idNode.text, new Set([litText]));
            const neqSet = new Set([...curSet].filter((k) => k !== litText));
            const neqMap = new Map(sctx.closedStringSets);
            if (neqSet.size > 0) neqMap.set(idNode.text, neqSet);
            else neqMap.delete(idNode.text);
            thenClosedCtx = { ...sctx, closedStringSets: isEqLit ? eqMap : neqMap };
            elseClosedCtx = { ...sctx, closedStringSets: isEqLit ? neqMap : eqMap };
          }
        }
      }

      // Sound strict primitive-literal equality narrowing on `Option T`:
      // `if (x === true || x === false || x === 'same-origin')` narrows `x : T` in `then` (never `else`);
      // `if (x !== true && x !== false)` narrows `x : T` in `else` (never `then`).
      const optEqCheck = parseStrictPrimEqOptionCheck(first.expression, envIn, sctx.mutVars);
      if (optEqCheck) {
        const narrowEnv = new Map(envIn);
        narrowEnv.set(optEqCheck.varName, optEqCheck.innerType);
        const thenRaw = transStmts(
          [...branchStmts(first.thenStatement), ...rest],
          optEqCheck.negated ? new Map(envIn) : narrowEnv,
          sctx,
          loopStateVars,
        );
        const elseRaw = first.elseStatement
          ? transStmts(
            [...branchStmts(first.elseStatement), ...rest],
            optEqCheck.negated ? narrowEnv : new Map(envIn),
            sctx,
            loopStateVars,
          )
          : transStmts(rest, optEqCheck.negated ? narrowEnv : new Map(envIn), sctx, loopStateVars);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
        return emitStrictPrimEqOptionBranch(
          optEqCheck,
          optEqCheck.negated ? elseT.code : thenT.code,
          optEqCheck.negated ? thenT.code : elseT.code,
          thenT.type,
          envIn,
        );
      }

      // Sound truthy-only narrowing across `&&` / `||` chains (e.g. `if (Number.isSafeInteger(x) && x >= 0)` / `if (!Number.isSafeInteger(x) || x < 0)`)
      const chainIf = tryEmitOptionGuardChainBranch(
        first.expression,
        envIn,
        sctx,
        first,
        "'if' condition",
        (thenEnv) => transStmts([...branchStmts(first.thenStatement), ...rest], thenEnv, sctx, loopStateVars),
        (elseEnv) =>
          first.elseStatement
            ? transStmts([...branchStmts(first.elseStatement), ...rest], elseEnv, sctx, loopStateVars)
            : transStmts(rest, elseEnv, sctx, loopStateVars),
        loopStateVars,
      );
      if (chainIf) return chainIf;

      // Sound truthiness narrowing: `if (x)` / `if (!x)` for Option x
      const truthyCheck = parseTruthyOptionCheck(first.expression, envIn, sctx.mutVars);
      if (truthyCheck) {
        const narrowEnv = new Map(envIn);
        narrowEnv.set(truthyCheck.varName, truthyCheck.innerType);
        const thenRaw = transStmts(
          [...branchStmts(first.thenStatement), ...rest],
          truthyCheck.negated ? new Map(envIn) : narrowEnv,
          sctx,
          loopStateVars,
        );
        const elseRaw = first.elseStatement
          ? transStmts([...branchStmts(first.elseStatement), ...rest], truthyCheck.negated ? narrowEnv : new Map(envIn), sctx, loopStateVars)
          : transStmts(rest, truthyCheck.negated ? narrowEnv : new Map(envIn), sctx, loopStateVars);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
        return emitTruthyOptionBranch(
          truthyCheck,
          truthyCheck.negated ? elseT.code : thenT.code,
          truthyCheck.negated ? thenT.code : elseT.code,
          thenT.type,
          envIn,
          first.expression,
          "'if' condition",
        );
      }

      // Sound optional-chain property narrowing: `if (a?.b)`, `if (!a?.b)`, `if (a.b?.c)`, `if (cond && a?.b)`, `if (a?.b?.trim())`, `if (a?.b?.length)`
      // NEVER narrows the falsy-of-chain branch.
      const optPropIf = parseOptPropChainCond(first.expression, envIn, sctx.mutVars);
      if (optPropIf) {
        const thenBranchStmts = [...branchStmts(first.thenStatement), ...rest];
        const elseBranchStmts = first.elseStatement
          ? [...branchStmts(first.elseStatement), ...rest]
          : rest;
        const truthyStmts = optPropIf.negated ? elseBranchStmts : thenBranchStmts;
        const falsyStmts = optPropIf.negated ? thenBranchStmts : elseBranchStmts;
        return emitOptPropChainBranch(
          optPropIf,
          envIn,
          sctx,
          first.expression,
          "'if' condition",
          (narrowEnv, truthyCtx) => transStmts(truthyStmts, narrowEnv, truthyCtx, loopStateVars),
          () => transStmts(falsyStmts, new Map(envIn), sctx, loopStateVars),
          first,
          "'if'",
          (prefRaw, build) => bindStmtExcept(prefRaw, envIn, sctx, first.expression, loopStateVars, build),
        );
      }

      // Property/tuple-index null/truthiness narrowing in `if`: `if (r.alt !== null) { ... }` / `if (rule[2] === null) continue;`
      const propNullIf = parsePropNullOrTruthyCheck(first.expression, envIn, sctx, true);
      if (propNullIf) {
        const bVar = freshVar("optProp", envIn);
        const nextNarrow = new Map(sctx.narrowedProps ?? []);
        nextNarrow.set(propNullIf.pathKey, { code: bVar, type: propNullIf.innerType });
        const narrowCtx: StmtCtx = { ...sctx, narrowedProps: nextNarrow };
        const thenRaw = transStmts(
          [...branchStmts(first.thenStatement), ...rest],
          new Map(envIn),
          propNullIf.isNullCheck ? sctx : narrowCtx,
          loopStateVars,
        );
        const elseRaw = first.elseStatement
          ? transStmts(
              [...branchStmts(first.elseStatement), ...rest],
              new Map(envIn),
              propNullIf.isNullCheck ? narrowCtx : sctx,
              loopStateVars,
            )
          : transStmts(rest, new Map(envIn), propNullIf.isNullCheck ? narrowCtx : sctx, loopStateVars);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
        const noneCode = propNullIf.isNullCheck ? thenT.code : elseT.code;
        const someCode = propNullIf.isNullCheck ? elseT.code : thenT.code;
        return {
          code: `(Option.elim ${propNullIf.targetCode} ${noneCode} (fun (${bVar} : ${leanTypeCode(propNullIf.innerType)}) => ${someCode}))`,
          type: thenT.type,
        };
      }

      // TsNullish narrowing in `if`: `if (opts.x === undefined) ...` / `if (x !== undefined) ...`
      const nullishIf = parseNullishUndefCheck(first.expression, envIn, sctx);
      if (nullishIf) {
        return emitNullishUndefBranch(
          nullishIf,
          envIn,
          sctx,
          first,
          "'if'",
          (armEnv, armCtx) => transStmts([...branchStmts(first.thenStatement), ...rest], armEnv, armCtx, loopStateVars),
          (armEnv, armCtx) =>
            first.elseStatement
              ? transStmts([...branchStmts(first.elseStatement), ...rest], armEnv, armCtx, loopStateVars)
              : transStmts(rest, armEnv, armCtx, loopStateVars),
        );
      }

      const condRaw = transExpr(first.expression, envIn, "Bool", sctx);
      return bindStmtExcept(condRaw, envIn, sctx, first.expression, loopStateVars, (cCode, cType) => {
        const condCode = toJsBool(cCode, cType, envIn, first.expression, "'if' condition", false);
        const thenRaw = transStmts([...branchStmts(first.thenStatement), ...rest], new Map(envIn), thenClosedCtx, loopStateVars);
        const elseRaw = first.elseStatement
          ? transStmts([...branchStmts(first.elseStatement), ...rest], new Map(envIn), elseClosedCtx, loopStateVars)
          : transStmts(rest, new Map(envIn), elseClosedCtx, loopStateVars);
        const [thenT, elseT] = unifyBranches(thenRaw, elseRaw, first, "'if'");
        return {
          code: `(if ${condCode} then ${thenT.code} else ${elseT.code})`,
          type: thenT.type,
          ...(thenT.undefOnly && elseT.undefOnly ? { undefOnly: true } : {}),
          ...(thenT.nullOnly && elseT.nullOnly ? { nullOnly: true } : {}),
        };
      });
    }

    if (ts.isSwitchStatement(first)) {
      sctx = dropEscapedUnaliased(sctx, first.expression);
      const unwrapSingleBlock = (stmts: readonly ts.Statement[]): readonly ts.Statement[] =>
        stmts.length === 1 && ts.isBlock(stmts[0]!) ? unwrapSingleBlock(stmts[0]!.statements) : stmts;
      const stripTrailingBreak = (rawStmts: readonly ts.Statement[]): { body: ts.Statement[]; hasBreak: boolean } => {
        const stmts = unwrapSingleBlock(rawStmts);
        if (stmts.length > 0 && ts.isBreakStatement(stmts[stmts.length - 1]!)) {
          return { body: stmts.slice(0, -1), hasBreak: true };
        }
        return { body: [...stmts], hasBreak: false };
      };
      const endsInReturnOrThrow = (rawStmts: readonly ts.Statement[]): boolean => {
        const stmts = unwrapSingleBlock(rawStmts);
        if (stmts.length === 0) return false;
        const last = stmts[stmts.length - 1]!;
        return ts.isReturnStatement(last) || ts.isThrowStatement(last);
      };
      const hasSwitchLocalBreak = (stmts: readonly ts.Statement[]): boolean => {
        for (const s of stmts) {
          if (ts.isBreakStatement(s)) return true;
          if (ts.isBlock(s) && hasSwitchLocalBreak(s.statements)) return true;
          if (ts.isIfStatement(s)) {
            if (hasSwitchLocalBreak(branchStmts(s.thenStatement))) return true;
            if (s.elseStatement && hasSwitchLocalBreak(branchStmts(s.elseStatement))) return true;
          }
          if (ts.isTryStatement(s)) {
            if (hasSwitchLocalBreak(s.tryBlock.statements)) return true;
            if (s.catchClause && hasSwitchLocalBreak(s.catchClause.block.statements)) return true;
            if (s.finallyBlock && hasSwitchLocalBreak(s.finallyBlock.statements)) return true;
          }
        }
        return false;
      };
      const BUILTIN_SHADOW_NAMES = new Set([
        "undefined", "Math", "Number", "Object", "Array", "Boolean", "Promise", "Set",
        "Error", "TypeError", "RangeError", "SyntaxError", "ReferenceError", "URIError", "EvalError",
        "String", "RegExp", "Date", "JSON", "Map", "NaN", "Infinity", "Symbol", "BigInt", "isPromise",
      ]);
      const isOuterSwitchScopeName = (name: string): boolean =>
        envIn.has(name) ||
        (loopStateVars?.includes(name) ?? false) ||
        currentMod.fnLikes.has(name) ||
        currentMod.globalDecls.has(name) ||
        currentMod.enums.has(name) ||
        currentMod.imports.has(name) ||
        currentMod.namespaceImports.has(name) ||
        currentMod.typeEnv.enums.has(name) ||
        globalDeclMap.has(name) ||
        BUILTIN_SHADOW_NAMES.has(name);
      const checkSwitchClauseShadowing = (stmts: readonly ts.Statement[]): void => {
        for (const s of stmts) {
          if (
            ts.isFunctionDeclaration(s) ||
            ts.isForOfStatement(s) ||
            ts.isForInStatement(s) ||
            ts.isWhileStatement(s) ||
            ts.isDoStatement(s)
          ) {
            continue;
          }
          if (ts.isForStatement(s)) {
            if (s.initializer && ts.isVariableDeclarationList(s.initializer)) {
              for (const d of s.initializer.declarations) {
                const names = new Set<string>();
                collectBindingNames(d.name, names);
                for (const name of names) {
                  if (isOuterSwitchScopeName(name)) {
                    fail(d, `local variable '${name}' in switch case shadows an outer binding across switch exit (rename the local variable)`);
                  }
                }
              }
            }
            continue;
          }
          if (ts.isVariableStatement(s)) {
            for (const d of s.declarationList.declarations) {
              const names = new Set<string>();
              collectBindingNames(d.name, names);
              for (const name of names) {
                if (isOuterSwitchScopeName(name)) {
                  fail(d, `local variable '${name}' in switch case shadows an outer binding across switch exit (rename the local variable)`);
                }
              }
            }
            continue;
          }
          if (ts.isBlock(s)) {
            checkSwitchClauseShadowing(s.statements);
            continue;
          }
          if (ts.isIfStatement(s)) {
            checkSwitchClauseShadowing(branchStmts(s.thenStatement));
            if (s.elseStatement) checkSwitchClauseShadowing(branchStmts(s.elseStatement));
            continue;
          }
          if (ts.isTryStatement(s)) {
            checkSwitchClauseShadowing(s.tryBlock.statements);
            if (s.catchClause) {
              if (s.catchClause.variableDeclaration) {
                const names = new Set<string>();
                collectBindingNames(s.catchClause.variableDeclaration.name, names);
                for (const name of names) {
                  if (isOuterSwitchScopeName(name)) {
                    fail(s.catchClause, `catch variable '${name}' in switch case shadows an outer binding across switch exit (rename the catch variable)`);
                  }
                }
              }
              checkSwitchClauseShadowing(s.catchClause.block.statements);
            }
            if (s.finallyBlock) checkSwitchClauseShadowing(s.finallyBlock.statements);
            continue;
          }
          if (ts.isSwitchStatement(s)) {
            for (const c of s.caseBlock.clauses) checkSwitchClauseShadowing(c.statements);
            continue;
          }
        }
      };
      const transSwitchClause = (
        body: readonly ts.Statement[],
        terminatesWithBreak: boolean,
        allowFalloff: boolean,
        clauseCtx: StmtCtx,
        clauseNode: ts.Node,
      ): TypedExpr => {
        const hasLocalBrk = hasSwitchLocalBreak(body);
        const canExitSwitch = terminatesWithBreak || allowFalloff || hasLocalBrk;
        if (canExitSwitch) {
          checkSwitchClauseShadowing(body);
        }
        if (canExitSwitch || clauseCtx.switchBreakRest !== undefined) {
          const swCtx: StmtCtx = {
            ...clauseCtx,
            switchBreakRest: { rest, parentCtx: sctx, allowFalloff: terminatesWithBreak || allowFalloff, at: clauseNode },
          };
          return transStmts(body, new Map(envIn), swCtx, loopStateVars);
        }
        return transStmts(body, new Map(envIn), clauseCtx, loopStateVars);
      };

      // Discriminated-union tag switch: `switch (entry.kind) { case "a": ... }` (supports string enum members too).
      let scrutUnwrapped = first.expression;
      while (ts.isParenthesizedExpression(scrutUnwrapped)) scrutUnwrapped = scrutUnwrapped.expression;
      if (
        ts.isPropertyAccessExpression(scrutUnwrapped) &&
        ts.isIdentifier(scrutUnwrapped.expression) &&
        !sctx.mutVars.has(scrutUnwrapped.expression.text) &&
        !sctx.narrowedUnion?.has(scrutUnwrapped.expression.text)
      ) {
        const uVar = scrutUnwrapped.expression.text;
        const uType = envIn.get(uVar);
        if (uType && isTaggedUnionType(uType) && scrutUnwrapped.name.text === uType.tagField) {
          const clauses = first.caseBlock.clauses;
          const groups: { exprs: ts.Expression[]; stmts: ts.Statement[]; terminatesWithBreak: boolean }[] = [];
          let pendingExprs: ts.Expression[] = [];
          let defaultStmts: ts.Statement[] | undefined;
          let defaultBreaks = false;
          for (const clause of clauses) {
            if (ts.isDefaultClause(clause)) {
              if (defaultStmts !== undefined) return fail(clause, "duplicate 'default' clause in switch");
              const { body, hasBreak } = stripTrailingBreak(clause.statements);
              const isLastClause = clause === clauses[clauses.length - 1];
              if (!hasBreak && !endsInReturnOrThrow(body) && !isLastClause) {
                return fail(clause, "non-final 'default' clause falling through into next case is not supported");
              }
              if (pendingExprs.length > 0) {
                const defaultCanFalloff = hasBreak || (isLastClause && !endsInReturnOrThrow(body));
                groups.push({ exprs: [...pendingExprs], stmts: body, terminatesWithBreak: defaultCanFalloff });
                pendingExprs = [];
              }
              defaultStmts = body;
              defaultBreaks = hasBreak;
              continue;
            }
            if (clause.statements.length === 0) {
              pendingExprs.push(clause.expression);
              continue;
            }
            const { body, hasBreak } = stripTrailingBreak(clause.statements);
            if (!hasBreak && !endsInReturnOrThrow(body)) {
              return fail(clause, "switch case must end with 'return', 'throw', or 'break' (non-empty fallthrough is not supported)");
            }
            groups.push({ exprs: [...pendingExprs, clause.expression], stmts: body, terminatesWithBreak: hasBreak });
            pendingExprs = [];
          }
          if (pendingExprs.length > 0) return fail(first, "trailing empty case clause in switch is not supported");
          const branchToGroup = new Map<number, { stmts: ts.Statement[]; terminatesWithBreak: boolean }>();
          let allCaseKeysStatic = true;
          for (const g of groups) {
            for (const ce of g.exprs) {
              const key = resolveTaggedLiteralKey(ce, uType.tagType, envIn);
              if (key === undefined) {
                allCaseKeysStatic = false;
                break;
              }
              const bi = uType.branches.findIndex((b) => b.tagKey === key);
              if (bi >= 0 && !branchToGroup.has(bi)) {
                branchToGroup.set(bi, { stmts: g.stmts, terminatesWithBreak: g.terminatesWithBreak });
              }
            }
            if (!allCaseKeysStatic) break;
          }
          if (allCaseKeysStatic) {
            const vLean = leanIdent(uVar);
            const len = uType.branches.length;
            const switchCaseCtx: StmtCtx = { ...sctx, loopBreak: undefined };
            const armResults: { pat: string; expr: TypedExpr }[] = [];
            for (let bi = 0; bi < len; bi++) {
              const pVar = freshVar(`${uVar}_p`, envIn);
              const nextNarrow = new Map(sctx.narrowedUnion ?? []);
              nextNarrow.set(uVar, { unionType: uType, branchIdx: bi, payloadVar: pVar });
              const brCtx: StmtCtx = { ...switchCaseCtx, narrowedUnion: nextNarrow };
              const matched = branchToGroup.get(bi);
              let armExpr: TypedExpr;
              if (matched) {
                armExpr = transSwitchClause(matched.stmts, matched.terminatesWithBreak, false, brCtx, first);
              } else if (defaultStmts !== undefined) {
                armExpr = transSwitchClause(defaultStmts, defaultBreaks, !endsInReturnOrThrow(defaultStmts), brCtx, first);
              } else if (rest.length > 0 || loopStateVars) {
                armExpr = transStmts(rest, new Map(envIn), { ...sctx, narrowedUnion: nextNarrow }, loopStateVars);
              } else {
                return fail(first, `switch on '${uVar}.${uType.tagField}' is missing case for '${uType.branches[bi]!.tagKey}'`);
              }
              armResults.push({ pat: taggedUnionPat(bi, len, pVar), expr: armExpr });
            }
            const unifiedArms = armResults.map((a) => a.expr);
            for (let i = 1; i < unifiedArms.length; i++) {
              const [u0, ui] = unifyBranches(unifiedArms[0]!, unifiedArms[i]!, first, "'switch'");
              unifiedArms[0] = u0;
              unifiedArms[i] = ui;
            }
            const unifiedType = unifiedArms[0]!.type;
            for (let i = 0; i < unifiedArms.length; i++) {
              if (!sameLeanType(unifiedArms[i]!.type, unifiedType)) {
                unifiedArms[i] = coerceExpr(unifiedArms[i]!, unifiedType, first, "'switch'");
              }
            }
            const armsCode = armResults.map((a, i) => `| ${a.pat} => ${unifiedArms[i]!.code}`).join(" ");
            return { code: `(match ${vLean} with ${armsCode})`, type: unifiedType };
          }
        }
      }

      const scrutRaw = transExpr(first.expression, envIn, undefined, sctx);
      return bindStmtExcept(scrutRaw, envIn, sctx, first.expression, loopStateVars, (scrutCode, scrutType) => {
        const scrutOptElem =
          isOptionType(scrutType) && (scrutType.elem === "Int" || scrutType.elem === "String" || scrutType.elem === "Bool")
            ? scrutType.elem
            : undefined;
        if (scrutType !== "Int" && scrutType !== "String" && scrutType !== "Bool" && !scrutOptElem) {
          return fail(first.expression, `switch expression must be number, string, boolean, or nullable primitive (got ${leanTypeCode(scrutType)})`);
        }
        const caseExpType: LeanType = scrutOptElem ?? scrutType;
        const swVar = freshVar("sw", envIn);
        const clauses = first.caseBlock.clauses;
        const groups: { exprs: ts.Expression[]; stmts: ts.Statement[]; terminatesWithBreak: boolean }[] = [];
        let pendingExprs: ts.Expression[] = [];
        let defaultStmts: ts.Statement[] | undefined;
        let defaultBreaks = false;

        for (const clause of clauses) {
          if (ts.isDefaultClause(clause)) {
            if (defaultStmts !== undefined) {
              return fail(clause, "duplicate 'default' clause in switch");
            }
            const { body, hasBreak } = stripTrailingBreak(clause.statements);
            const isLastClause = clause === clauses[clauses.length - 1];
            if (!hasBreak && !endsInReturnOrThrow(body) && !isLastClause) {
              return fail(clause, "non-final 'default' clause falling through into next case is not supported");
            }
            if (pendingExprs.length > 0) {
              const defaultCanFalloff = hasBreak || (isLastClause && !endsInReturnOrThrow(body));
              groups.push({ exprs: [...pendingExprs], stmts: body, terminatesWithBreak: defaultCanFalloff });
              pendingExprs = [];
            }
            defaultStmts = body;
            defaultBreaks = hasBreak;
            continue;
          }
          if (clause.statements.length === 0) {
            pendingExprs.push(clause.expression);
            continue;
          }
          const { body, hasBreak } = stripTrailingBreak(clause.statements);
          if (!hasBreak && !endsInReturnOrThrow(body)) {
            return fail(clause, "switch case must end with 'return', 'throw', or 'break' (non-empty fallthrough is not supported)");
          }
          groups.push({ exprs: [...pendingExprs, clause.expression], stmts: body, terminatesWithBreak: hasBreak });
          pendingExprs = [];
        }
        if (pendingExprs.length > 0) {
          return fail(first, "trailing empty case clause in switch is not supported");
        }

        const switchCaseCtx: StmtCtx = { ...sctx, loopBreak: undefined };
        let acc: TypedExpr;
        if (defaultStmts !== undefined) {
          acc = transSwitchClause(defaultStmts, defaultBreaks, !endsInReturnOrThrow(defaultStmts), switchCaseCtx, first);
        } else if (rest.length > 0 || loopStateVars) {
          acc = transStmts(rest, new Map(envIn), sctx, loopStateVars);
        } else {
          return fail(first, "switch without a 'default' clause requires a fallback statement after the switch");
        }

        for (let i = groups.length - 1; i >= 0; i--) {
          const g = groups[i]!;
          const conds = g.exprs.map((e) => {
            const ev = transExpr(e, envIn, caseExpType, sctx);
            if (!sameLeanType(ev.type, caseExpType)) {
              fail(e, `switch case type ${leanTypeCode(ev.type)} does not match switch expression type ${leanTypeCode(caseExpType)}`);
            }
            return scrutOptElem ? `(decide (${swVar} = some ${ev.code}))` : `(decide (${swVar} = ${ev.code}))`;
          });
          const condCode = conds.reduce((a, b) => `(${a} || ${b})`);
          const brRaw = transSwitchClause(g.stmts, g.terminatesWithBreak, false, switchCaseCtx, first);
          const [brT, accT] = unifyBranches(brRaw, acc, first, "'switch'");
          acc = { code: `(if ${condCode} then ${brT.code} else ${accT.code})`, type: brT.type };
        }
        return { code: `(let ${swVar} : ${leanTypeCode(scrutType)} := ${scrutCode}; ${acc.code})`, type: acc.type };
      });
    }

    if (ts.isBlock(first)) {
      if (rest.length === 0 || alwaysTerminates(first.statements)) {
        return transStmts(first.statements, envIn, sctx, loopStateVars);
      }
      const BUILTIN_BLK_SHADOW = new Set([
        "undefined", "Math", "Number", "Object", "Array", "Boolean", "Promise", "Set",
        "Error", "TypeError", "RangeError", "SyntaxError", "ReferenceError", "URIError", "EvalError",
        "String", "RegExp", "Date", "JSON", "Map", "NaN", "Infinity", "Symbol", "BigInt", "isPromise",
      ]);
      const checkBlkShadow = (stmts: readonly ts.Statement[]): void => {
        if (alwaysTerminates(stmts)) return;
        const isOuterBlk = (name: string): boolean =>
          envIn.has(name) ||
          Boolean(sctx.localJsMaps?.has(name)) ||
          Boolean(sctx.localRegexes?.has(name)) ||
          Boolean(sctx.localStaticMaps?.has(name)) ||
          Boolean(sctx.localStaticRecords?.has(name)) ||
          Boolean(sctx.narrowedUnion?.has(name)) ||
          (loopStateVars?.includes(name) ?? false) ||
          currentMod.fnLikes.has(name) ||
          currentMod.globalDecls.has(name) ||
          currentMod.enums.has(name) ||
          currentMod.imports.has(name) ||
          currentMod.namespaceImports.has(name) ||
          currentMod.typeEnv.enums.has(name) ||
          globalDeclMap.has(name) ||
          BUILTIN_BLK_SHADOW.has(name);
        for (const s of stmts) {
          if (ts.isVariableStatement(s)) {
            for (const d of s.declarationList.declarations) {
              const names = new Set<string>();
              collectBindingNames(d.name, names);
              for (const name of names) {
                if (isOuterBlk(name)) {
                  fail(d, `local variable '${name}' in block shadows an outer binding across block exit (rename the local variable)`);
                }
              }
            }
          } else if (ts.isForStatement(s)) {
            if (s.initializer && ts.isVariableDeclarationList(s.initializer)) {
              for (const d of s.initializer.declarations) {
                const names = new Set<string>();
                collectBindingNames(d.name, names);
                for (const name of names) {
                  if (isOuterBlk(name)) {
                    fail(d, `local variable '${name}' in block shadows an outer binding across block exit (rename the local variable)`);
                  }
                }
              }
            }
          } else if (ts.isBlock(s)) {
            checkBlkShadow(s.statements);
          } else if (ts.isIfStatement(s)) {
            checkBlkShadow(branchStmts(s.thenStatement));
            if (s.elseStatement) checkBlkShadow(branchStmts(s.elseStatement));
          } else if (ts.isTryStatement(s)) {
            checkBlkShadow(s.tryBlock.statements);
            if (s.catchClause) {
              if (s.catchClause.variableDeclaration) {
                const names = new Set<string>();
                collectBindingNames(s.catchClause.variableDeclaration.name, names);
                for (const name of names) {
                  if (isOuterBlk(name)) {
                    fail(s.catchClause, `catch variable '${name}' in block shadows an outer binding across block exit (rename the catch variable)`);
                  }
                }
              }
              checkBlkShadow(s.catchClause.block.statements);
            }
            if (s.finallyBlock) checkBlkShadow(s.finallyBlock.statements);
          } else if (ts.isSwitchStatement(s)) {
            for (const c of s.caseBlock.clauses) checkBlkShadow(c.statements);
          }
        }
      };
      checkBlkShadow(first.statements);
      return transStmts([...first.statements, ...rest], envIn, sctx, loopStateVars);
    }
    return fail(first, "unsupported statement in reproof subset");
  };

  /** Remove shadowed loop-bound variable names from `sctx` metadata for a loop body. */
  const shadowLoopBindings = (
    sctx: StmtCtx,
    pat: ts.BindingName | undefined,
    elemVarName: string,
    freshArrs: Set<string>,
    extraNames?: readonly string[],
    bindElem = true,
    extraProtoFreeKeys?: readonly string[],
  ): StmtCtx => {
    const names = new Set<string>(bindElem ? [elemVarName] : []);
    if (pat) collectBindingNames(pat, names);
    if (extraNames) for (const n of extraNames) names.add(n);
    const stripped = stripShadowedFromCtx(sctx, names);
    const nextMutArrays = new Set([...stripped.mutArrays, ...freshArrs]);
    const nextUnaliasedArrays = new Set([...(stripped.unaliasedArrays ?? []), ...freshArrs]);
    const nextProtoFree = new Set(stripped.protoFreeStrings ?? []);
    if (extraProtoFreeKeys) {
      for (const pk of extraProtoFreeKeys) nextProtoFree.add(pk);
    }
    return {
      ...stripped,
      mutArrays: nextMutArrays,
      unaliasedArrays: nextUnaliasedArrays,
      protoFreeStrings: nextProtoFree,
      loopBreak: undefined,
      switchBreakRest: undefined,
      loopContinueStep: undefined,
    };
  };

  interface LoopFoldOpts {
    outerLoopState?: string[];
    elemPat?: { pat: ts.BindingName; at: ts.Node };
    hasEarlyRet?: boolean;
    hasBreak?: boolean;
    guardExprs?: readonly ts.Expression[];
    wrapFold?: (foldCode: string) => string;
    bodyEnvExtras?: Map<string, LeanType>;
    extraShadowNames?: readonly string[];
    bindElemInBody?: boolean;
    continueStep?: { varName: string; delta: 1 | -1 };
    extraProtoFreeKeys?: readonly string[];
  }

  /** Unified `List.foldl` emitter supporting plain loops, `break`, `continue`, early `return`, and extra `&&` guards. */
  const emitLoopFold = (
    listCode: string,
    elemType: LeanType,
    elemVarName: string,
    bodyStmts: readonly ts.Statement[],
    mutated: string[],
    rest: readonly ts.Statement[],
    envIn: Map<string, LeanType>,
    sctx: StmtCtx,
    opts: LoopFoldOpts = {},
  ): TypedExpr => {
    const {
      outerLoopState,
      elemPat,
      hasEarlyRet = false,
      hasBreak = false,
      guardExprs = [],
      wrapFold,
      bodyEnvExtras,
      extraShadowNames,
      bindElemInBody = true,
      continueStep,
      extraProtoFreeKeys,
    } = opts;
    const effectiveBreak = hasBreak || guardExprs.length > 0;
    const elemLean = leanIdent(elemVarName);
    const applyWrap = (code: string): string => (wrapFold ? wrapFold(code) : code);

    const bodyEnv = new Map(envIn);
    if (bodyEnvExtras) {
      for (const [k, v] of bodyEnvExtras) bodyEnv.set(k, v);
    }
    if (bindElemInBody) bodyEnv.set(elemVarName, elemType);
    const freshArrs = new Set<string>();
    const patWrap = elemPat ? preparePattern(elemPat.pat, elemLean, elemType, bodyEnv, elemPat.at, sctx, freshArrs) : undefined;
    const afterLoopSctx = dropEscapedUnaliased(sctx, [...bodyStmts, ...guardExprs]);
    const baseBodySctxRaw = shadowLoopBindings(afterLoopSctx, elemPat ? elemPat.pat : undefined, elemVarName, freshArrs, extraShadowNames, bindElemInBody, extraProtoFreeKeys);
    const loopThreadsWorld = mutated.includes(WORLD_VAR);
    const baseBodySctx: StmtCtx = loopThreadsWorld ? baseBodySctxRaw : { ...baseBodySctxRaw, canUseWorldState: false };

    const wrapGuard = (innerCode: string, stateVars: string[], bodySctx: StmtCtx): string => {
      if (guardExprs.length === 0) return innerCode;
      const breakTuple = emitLoopStateTuple(bodyEnv, bodySctx, stateVars, "break");
      let code = innerCode;
      for (let gi = guardExprs.length - 1; gi >= 0; gi--) {
        const gExpr = guardExprs[gi]!;
        const gRaw = transExpr(gExpr, bodyEnv, "Bool", bodySctx);
        if (isExceptType(gRaw.type)) {
          return fail(gExpr, "throwing calls inside loop conditions are not yet modelled in the Lean subset");
        }
        const gCode = toJsBool(gRaw.code, gRaw.type, bodyEnv, gExpr, "loop condition", false);
        code = `(if ${gCode} then ${code} else ${breakTuple.code})`;
      }
      return code;
    };

    // ---- Fast-path: neither early return nor break (preserves exact Lean output for existing loops) ----
    if (!hasEarlyRet && !effectiveBreak) {
      const bodySctx: StmtCtx = continueStep ? { ...baseBodySctx, loopContinueStep: continueStep } : baseBodySctx;
      const bodyResult = transStmts(bodyStmts, bodyEnv, bodySctx, mutated);
      const wrappedBody = patWrap ? patWrap(bodyResult.code) : bodyResult.code;
      const afterLoopRaw = transStmts(rest, envIn, afterLoopSctx, outerLoopState);
      const afterLoop = loopThreadsWorld && !outerLoopState ? liftToWorldVal(afterLoopRaw) : afterLoopRaw;

      if (mutated.length === 1) {
        const v = mutated[0]!;
        const vt = envIn.get(v)!;
        const vl = leanIdent(v);
        const foldCode = applyWrap(
          `(List.foldl (fun (${vl} : ${leanTypeCode(vt)}) (${elemLean} : ${leanTypeCode(elemType)}) => ${wrappedBody}) ${vl} ${listCode})`,
        );
        return {
          code: `(let ${vl} : ${leanTypeCode(vt)} := ${foldCode}; ${afterLoop.code})`,
          type: afterLoop.type,
        };
      }

      const stateTypes = mutated.map((v) => envIn.get(v)!);
      const stateType = stateTypes.length === 1 ? stateTypes[0]! : tupleType(stateTypes);
      const initTuple = tupleExpr(mutated.map((v) => leanIdent(v)));
      const accVar = freshVar("loopAcc", bodyEnv);
      const resVar = freshVar("loopRes", envIn);
      let unpackedBody = wrappedBody;
      let unpackedAfter = afterLoop.code;
      for (let i = mutated.length - 1; i >= 0; i--) {
        const vl = leanIdent(mutated[i]!);
        const vt = leanTypeCode(stateTypes[i]!);
        unpackedBody = `(let ${vl} : ${vt} := ${tupleProj(accVar, i, mutated.length)}; ${unpackedBody})`;
        unpackedAfter = `(let ${vl} : ${vt} := ${tupleProj(resVar, i, mutated.length)}; ${unpackedAfter})`;
      }
      const foldCode = applyWrap(
        `(List.foldl (fun (${accVar} : ${leanTypeCode(stateType)}) (${elemLean} : ${leanTypeCode(elemType)}) => ${unpackedBody}) ${initTuple} ${listCode})`,
      );
      return {
        code: `(let ${resVar} : ${leanTypeCode(stateType)} := ${foldCode}; ${unpackedAfter})`,
        type: afterLoop.type,
      };
    }

    // ---- General path: break and/or early return ----
    const emitGeneralLoop = (disableDirectOption: boolean): TypedExpr => {
      const stateVars: string[] = [];
      const stateTypes: LeanType[] = [];
      const initSlots: string[] = [];
      const genBodyEnv = new Map(bodyEnv);

      let retVar: string | undefined;
      let retType: LeanType | undefined;
      let directOption = false;
      let retSlotType: LeanType | undefined;
      if (hasEarlyRet) {
        if (outerLoopState && sctx.earlyReturn) {
          retType = sctx.earlyReturn.retType;
        } else if (sctx.expectedReturn) {
          retType = sctx.expectedReturn;
        } else {
          const savedAbstracts = currentAbstracts ? new Map(currentAbstracts) : undefined;
          const savedWorldUsed = currentWorldUsedRef?.used;
          let inferred: LeanType | undefined;
          const mergeInferred = (cand: LeanType | undefined, candUndefOnly?: boolean): void => {
            if (!cand || isNeverType(cand)) return;
            const unwrapped = isWorldValType(cand) ? cand.snd : cand;
            if (isNeverType(unwrapped)) return;
            if (!inferred) {
              inferred = unwrapped;
              return;
            }
            if (isNullishLitType(inferred) && !isNullishLitType(unwrapped)) {
              if (isNullishType(unwrapped)) inferred = unwrapped;
              else if (isOptionType(unwrapped)) {
                if (candUndefOnly) inferred = nullishType(unwrapped.elem);
              } else {
                inferred = nullishType(unwrapped);
              }
            } else if (isNullishLitType(unwrapped) && !isNullishLitType(inferred)) {
              if (isNullishType(inferred)) return;
              if (!isOptionType(inferred)) inferred = nullishType(inferred);
            } else if (isNullishType(unwrapped) && !isNullishType(inferred)) {
              if (sameLeanType(unwrapped.elem, inferred) || (isOptionType(inferred) && sameLeanType(inferred.elem, unwrapped.elem))) {
                inferred = unwrapped;
              }
            } else if (isOptionType(unwrapped) && sameLeanType(unwrapped.elem, inferred)) {
              inferred = unwrapped;
            } else if (isExceptType(unwrapped) && !isExceptType(inferred)) {
              inferred = (isOptionType(inferred) || isNullishType(inferred)) && sameLeanType(inferred.elem, unwrapped.elem)
                ? exceptType(inferred)
                : unwrapped;
            }
          };
          try {
            if (rest.length > 0) {
              try {
                const probeRest = transStmts(rest, new Map(envIn), sctx, undefined);
                mergeInferred(probeRest.type, probeRest.undefOnly);
              } catch { /* fall through to body return probing */ }
            }
            const probeBodyRets = (stmts: readonly ts.Statement[], pEnv: Map<string, LeanType>): void => {
              const curEnv = new Map(pEnv);
              for (const st of stmts) {
                if (ts.isReturnStatement(st) && st.expression) {
                  try {
                    const r = transExpr(st.expression, curEnv, undefined, { ...baseBodySctx, inferringReturn: true });
                    mergeInferred(r.type, r.undefOnly);
                  } catch { /* ignore unresolvable probe branch */ }
                } else if (ts.isVariableStatement(st)) {
                  for (const d of st.declarationList.declarations) {
                    if (ts.isIdentifier(d.name) && d.initializer) {
                      try {
                        const ann = annotationType(d.type, `variable '${d.name.text}'`, d);
                        const r = transExpr(d.initializer, curEnv, ann, baseBodySctx);
                        curEnv.set(d.name.text, ann ?? (isWorldValType(r.type) ? r.type.snd : r.type));
                      } catch { /* ignore */ }
                    }
                  }
                } else if (ts.isBlock(st)) {
                  probeBodyRets(st.statements, curEnv);
                } else if (ts.isIfStatement(st)) {
                  probeBodyRets(branchStmts(st.thenStatement), curEnv);
                  if (st.elseStatement) probeBodyRets(branchStmts(st.elseStatement), curEnv);
                }
              }
            };
            probeBodyRets(bodyStmts, genBodyEnv);
          } finally {
            if (savedAbstracts && currentAbstracts) {
              currentAbstracts.clear();
              for (const [k, v] of savedAbstracts) currentAbstracts.set(k, v);
            }
            if (currentWorldUsedRef && savedWorldUsed !== undefined) {
              currentWorldUsedRef.used = savedWorldUsed;
            }
          }
          if (sctx.inExcept && inferred && !isExceptType(inferred)) inferred = exceptType(inferred);
          if (!inferred || isNeverType(inferred) || isNullishLitType(inferred)) {
            return fail(bodyStmts[0]!, "could not infer return type for early 'return' inside loop; add an explicit return type annotation");
          }
          retType = inferred;
        }
        const restIsNullReturn =
          !outerLoopState &&
          rest.length === 1 &&
          ts.isReturnStatement(rest[0]!) &&
          rest[0]!.expression !== undefined &&
          (rest[0]!.expression.kind === ts.SyntaxKind.NullKeyword ||
            (ts.isIdentifier(rest[0]!.expression) && rest[0]!.expression.text === "undefined"));
        directOption =
          !disableDirectOption &&
          !outerLoopState &&
          sctx.expectedReturn !== undefined &&
          isOptionType(retType) &&
          restIsNullReturn &&
          !hasNullishReturn(bodyStmts);
        retSlotType = directOption ? retType : optionType(retType);
        retVar = freshVar("retOpt", genBodyEnv);
        genBodyEnv.set(retVar, retSlotType);
        stateVars.push(retVar);
        stateTypes.push(retSlotType);
        initSlots.push("none");
      }

      let brkVar: string | undefined;
      const brkIdx = stateVars.length;
      if (effectiveBreak) {
        brkVar = freshVar("brk", genBodyEnv);
        genBodyEnv.set(brkVar, "Bool");
        stateVars.push(brkVar);
        stateTypes.push("Bool");
        initSlots.push("false");
      }

      const mutStartIdx = stateVars.length;
      for (const v of mutated) {
        stateVars.push(v);
        stateTypes.push(envIn.get(v)!);
        initSlots.push(leanIdent(v));
      }

      const stateType = stateTypes.length === 1 ? stateTypes[0]! : tupleType(stateTypes);
      const initState = tupleExpr(initSlots);

      const accVar = freshVar("acc", genBodyEnv);
      const bodySctx: StmtCtx = {
        ...baseBodySctx,
        earlyReturn: hasEarlyRet ? { retVar: retVar!, retType: retType!, directOption } : undefined,
        loopBreak: effectiveBreak ? { brkVar: brkVar! } : undefined,
        loopContinueStep: continueStep,
      };
      const bodyRes = transStmts(bodyStmts, genBodyEnv, bodySctx, stateVars);
      let stepBody = wrapGuard(bodyRes.code, stateVars, bodySctx);
      if (patWrap) stepBody = patWrap(stepBody);
      for (let i = stateVars.length - 1; i >= mutStartIdx; i--) {
        const v = stateVars[i]!;
        const proj = stateVars.length === 1 ? accVar : tupleProj(accVar, i, stateVars.length);
        stepBody = `(let ${leanIdent(v)} : ${leanTypeCode(stateTypes[i]!)} := ${proj}; ${stepBody})`;
      }
      if (hasEarlyRet && !effectiveBreak) {
        // Preserve exact existing early-return step shape when there is no break slot.
        const retProj0 = stateVars.length === 1 ? accVar : tupleProj(accVar, 0, stateVars.length);
        if (stepBody.includes(leanIdent(retVar!))) {
          stepBody = `(let ${leanIdent(retVar!)} : ${leanTypeCode(retSlotType!)} := ${retProj0}; ${stepBody})`;
        }
      }

      let guardedStep = stepBody;
      if (effectiveBreak) {
        const brkProj = stateVars.length === 1 ? accVar : tupleProj(accVar, brkIdx, stateVars.length);
        guardedStep = `(if ${brkProj} then ${accVar} else ${guardedStep})`;
      }
      if (hasEarlyRet) {
        const retProj = stateVars.length === 1 ? accVar : tupleProj(accVar, 0, stateVars.length);
        const useIsSome =
          stateVars.length === 1 &&
          !loopThreadsWorld &&
          !sameLeanType(retSlotType!, { kind: "option", elem: "Bool" });
        guardedStep = useIsSome
          ? `(if (${retProj}).isSome then ${accVar} else ${guardedStep})`
          : `(match ${retProj} with | some _ => ${accVar} | none => ${guardedStep})`;
      }

      const foldCode = applyWrap(
        `(List.foldl (fun (${accVar} : ${leanTypeCode(stateType)}) (${elemLean} : ${leanTypeCode(elemType)}) => ${guardedStep}) ${initState} ${listCode})`,
      );

      if (hasEarlyRet) {
        if (outerLoopState) {
          const outerEarly = sctx.earlyReturn!;
          const resVar = freshVar("loopRes", envIn);
          const afterEnv = new Map(envIn);
          afterEnv.set(retVar!, retSlotType!);
          const rVar = freshVar("retVal", afterEnv);
          const fallbackRaw = transStmts(rest, afterEnv, afterLoopSctx, outerLoopState);
          const retValProj = stateVars.length === 1 ? resVar : tupleProj(resVar, 0, stateVars.length);
          const outerRetCode = outerEarly.directOption ? rVar : `(some ${rVar})`;
          const propagateCode = emitLoopStateTuple(envIn, sctx, outerLoopState, { returnCode: outerRetCode }).code;
          let afterCode = `(match ${retValProj} with | some ${rVar} => ${propagateCode} | none => ${fallbackRaw.code})`;
          for (let i = mutated.length - 1; i >= 0; i--) {
            const v = mutated[i]!;
            const proj = tupleProj(resVar, mutStartIdx + i, stateVars.length);
            afterCode = `(let ${leanIdent(v)} : ${leanTypeCode(envIn.get(v)!)} := ${proj}; ${afterCode})`;
          }
          return {
            code: `(let ${resVar} : ${leanTypeCode(stateType)} := ${foldCode}; ${afterCode})`,
            type: fallbackRaw.type,
          };
        }
        if (directOption && !effectiveBreak && mutated.length === 0) {
          return { code: foldCode, type: retType! };
        }
        const resVar = freshVar("loopRes", envIn);
        const afterEnv = new Map(envIn);
        afterEnv.set(retVar!, retSlotType!);
        const rVar = freshVar("retVal", afterEnv);
        const afterSctx: StmtCtx = afterLoopSctx.expectedReturn ? afterLoopSctx : { ...afterLoopSctx, expectedReturn: retType! };
        const fallbackRaw = transStmts(rest, afterEnv, afterSctx, undefined);
        const retUsesWorld = loopThreadsWorld || isWorldValType(fallbackRaw.type);
        const fallback = retUsesWorld ? liftToWorldVal(fallbackRaw) : fallbackRaw;
        const retValProj = stateVars.length === 1 ? resVar : tupleProj(resVar, 0, stateVars.length);
        const someRetCode = retUsesWorld
          ? (directOption ? `(${WORLD_VAR}, some ${rVar})` : `(${WORLD_VAR}, ${rVar})`)
          : (directOption ? `some ${rVar}` : rVar);
        let afterCode =
          !retUsesWorld && !directOption && isOptionType(retType!) && fallback.code === "none"
            ? `(Option.elim ${retValProj} none (fun ${rVar} => ${rVar}))`
            : !retUsesWorld && !directOption && stateVars.length === 1 && retType !== "Bool"
            ? `(Option.getD ${retValProj} ${fallback.code})`
            : `(match ${retValProj} with | some ${rVar} => ${someRetCode} | none => ${fallback.code})`;
        for (let i = mutated.length - 1; i >= 0; i--) {
          const v = mutated[i]!;
          const proj = tupleProj(resVar, mutStartIdx + i, stateVars.length);
          afterCode = `(let ${leanIdent(v)} : ${leanTypeCode(envIn.get(v)!)} := ${proj}; ${afterCode})`;
        }
        return {
          code: `(let ${resVar} : ${leanTypeCode(stateType)} := ${foldCode}; ${afterCode})`,
          type: retUsesWorld ? worldValType(retType!) : retType!,
        };
      }

      // Break-only (no early return): unpack mutated variables and continue with `rest` (supports nested loops via `outerLoopState`).
      const resVar = freshVar("loopRes", envIn);
      const afterLoopRaw = transStmts(rest, envIn, afterLoopSctx, outerLoopState);
      const afterLoop = loopThreadsWorld && !outerLoopState ? liftToWorldVal(afterLoopRaw) : afterLoopRaw;
      let afterCode = afterLoop.code;
      for (let i = mutated.length - 1; i >= 0; i--) {
        const v = mutated[i]!;
        const proj = tupleProj(resVar, mutStartIdx + i, stateVars.length);
        afterCode = `(let ${leanIdent(v)} : ${leanTypeCode(envIn.get(v)!)} := ${proj}; ${afterCode})`;
      }
      return {
        code: `(let ${resVar} : ${leanTypeCode(stateType)} := ${foldCode}; ${afterCode})`,
        type: afterLoop.type,
      };
    };

    const savedAbstracts = currentAbstracts ? new Map(currentAbstracts) : undefined;
    const savedWorldUsed = currentWorldUsedRef?.used;
    const savedDtsCalls = currentDtsNonPrimCalls ? [...currentDtsNonPrimCalls] : undefined;
    const savedDtsRetNonPrims = currentDtsReturnedNonPrims ? [...currentDtsReturnedNonPrims] : undefined;
    const savedAllDtsCalls = currentAllDtsCallNodes ? [...currentAllDtsCallNodes] : undefined;
    const savedPureReads = currentPureNonPrimReads ? [...currentPureNonPrimReads] : undefined;
    try {
      return emitGeneralLoop(false);
    } catch (err) {
      if (err instanceof DirectOptionRetry) {
        if (savedAbstracts && currentAbstracts) {
          currentAbstracts.clear();
          for (const [k, v] of savedAbstracts) currentAbstracts.set(k, v);
        }
        if (currentWorldUsedRef && savedWorldUsed !== undefined) currentWorldUsedRef.used = savedWorldUsed;
        if (savedDtsCalls && currentDtsNonPrimCalls) {
          currentDtsNonPrimCalls.length = 0;
          currentDtsNonPrimCalls.push(...savedDtsCalls);
        }
        if (savedDtsRetNonPrims && currentDtsReturnedNonPrims) {
          currentDtsReturnedNonPrims.length = 0;
          currentDtsReturnedNonPrims.push(...savedDtsRetNonPrims);
        }
        if (savedAllDtsCalls && currentAllDtsCallNodes) {
          currentAllDtsCallNodes.length = 0;
          currentAllDtsCallNodes.push(...savedAllDtsCalls);
        }
        if (savedPureReads && currentPureNonPrimReads) {
          currentPureNonPrimReads.length = 0;
          currentPureNonPrimReads.push(...savedPureReads);
        }
        return emitGeneralLoop(true);
      }
      throw err;
    }
  };

  /** Lower an exact-bounded monotonic `while` or prior-init `for (; cond; step)` loop cleanly to `List.foldl`. */
  const emitBoundedPriorLoop = (
    stmt: ts.Statement,
    idxName: string,
    bound: BoundCondInfo,
    dir: LoopDir,
    headerStep: 0 | 1,
    flow: CounterFlowOk,
    bodyStmts: ts.Statement[],
    fullCondExpr: ts.Expression,
    rest: readonly ts.Statement[],
    envIn: Map<string, LeanType>,
    sctx: StmtCtx,
    loopStateVars?: string[],
  ): TypedExpr => {
    const idxType = envIn.get(idxName);
    if (idxType !== "Int") {
      return fail(stmt, `loop counter '${idxName}' must be Int (got ${idxType ? leanTypeCode(idxType) : "unknown"})`);
    }
    if (!sctx.mutVars.has(idxName)) {
      return fail(stmt, `loop counter '${idxName}' must be a mutable 'let' variable or parameter`);
    }
    const endT = transExpr(bound.endNode, envIn, "Int", sctx);
    if (endT.type !== "Int") return fail(bound.endNode, "loop bound must be Int");
    const rangeCode =
      dir === "up"
        ? `(tsRange ${leanIdent(idxName)} ${bound.inclusive ? `(${endT.code} + 1)` : endT.code})`
        : `(tsRangeDown ${leanIdent(idxName)} ${bound.inclusive ? `(${endT.code} - 1)` : endT.code})`;
    const hasEarlyRet =
      (!loopStateVars || Boolean(sctx.earlyReturn)) &&
      !sctx.inAsync &&
      !sctx.tryTarget &&
      !sctx.inVoidEffect &&
      hasReturnStmt(bodyStmts);
    const idxUsedAfter = stmtsReferenceIdent(rest, idxName) || Boolean(loopStateVars?.includes(idxName));

    // Fast-path: unit-step loop where counter is dead after the loop -> identical Lean shape to `for (let i = ...; ...; i++/i--)`.
    if (headerStep === 0 && flow.isTrailingUnitStep && !idxUsedAfter) {
      const effectiveBody = bodyStmts.slice(0, -1);
      const mutated = collectLoopMutations(effectiveBody, envIn, sctx, new Set([idxName]), hasEarlyRet);
      if (!hasEarlyRet && mutated.length === 0) return transStmts(rest, envIn, sctx, loopStateVars);
      return emitLoopFold(rangeCode, "Int", idxName, effectiveBody, mutated, rest, envIn, sctx, {
        outerLoopState: loopStateVars,
        hasEarlyRet,
        hasBreak: hasLoopBreak(effectiveBody),
        guardExprs: bound.extraConds,
        bindElemInBody: true,
      });
    }
    if (headerStep === 1 && !flow.mutatedInBody && !idxUsedAfter) {
      const mutated = collectLoopMutations(bodyStmts, envIn, sctx, new Set([idxName]), hasEarlyRet);
      if (!hasEarlyRet && mutated.length === 0) return transStmts(rest, envIn, sctx, loopStateVars);
      return emitLoopFold(rangeCode, "Int", idxName, bodyStmts, mutated, rest, envIn, sctx, {
        outerLoopState: loopStateVars,
        hasEarlyRet,
        hasBreak: hasLoopBreak(bodyStmts),
        guardExprs: bound.extraConds,
        bindElemInBody: true,
      });
    }

    // General monotonic path: thread `idxName` in loop state over the exact iteration-budget list.
    const mutatedSet = new Set(collectLoopMutations(bodyStmts, envIn, sctx, new Set(), hasEarlyRet));
    if (headerStep === 1 || flow.mutatedInBody) mutatedSet.add(idxName);
    const mutated = [...mutatedSet].sort();
    if (!hasEarlyRet && mutated.length === 0) return transStmts(rest, envIn, sctx, loopStateVars);
    const stepVar = freshVar("step", envIn);
    const continueStep = headerStep === 1 ? { varName: idxName, delta: (dir === "up" ? 1 : -1) as 1 | -1 } : undefined;
    // When every continuing step advances `idxName` by exactly ±1 at the end (no multi-step jumps),
    // the range budget already enforces the bound comparison on every non-broken step, so only `extraConds` need re-checking.
    const exactUnitAligned = (headerStep === 0 && flow.isTrailingUnitStep) || (headerStep === 1 && !flow.mutatedInBody);
    const guardExprs = exactUnitAligned ? bound.extraConds : [fullCondExpr];
    const hasBrk = hasLoopBreak(bodyStmts) || guardExprs.length > 0;
    return emitLoopFold(rangeCode, "Int", stepVar, bodyStmts, mutated, rest, envIn, sctx, {
      outerLoopState: loopStateVars,
      hasEarlyRet,
      hasBreak: hasBrk,
      guardExprs,
      bindElemInBody: false,
      continueStep,
    });
  };

  // ---- translate top-level literal tables (globals) across linked modules ---
  const constRecordAccessType = (e: ts.Expression, mod: LoadedModule, allowed: Set<string>): LeanType | undefined => {
    let cur = e;
    while (
      ts.isParenthesizedExpression(cur) ||
      ts.isAsExpression(cur) ||
      ts.isTypeAssertionExpression(cur) ||
      ts.isNonNullExpression(cur) ||
      ts.isSatisfiesExpression(cur)
    ) {
      cur = cur.expression;
    }
    if (ts.isIdentifier(cur)) {
      const res = resolveIdentInMod(mod, cur.text, cur);
      if (res?.kind === "global" && allowed.has(res.canon)) return globals.get(res.canon)?.type;
      return undefined;
    }
    if (ts.isPropertyAccessExpression(cur) && !cur.questionDotToken) {
      const baseT = constRecordAccessType(cur.expression, mod, allowed);
      if (baseT && isRecordType(baseT)) {
        const field = baseT.fields.find((f) => f.name === cur.name.text);
        if (field) return field.type;
      }
    }
    return undefined;
  };
  const isLiteralish = (e: ts.Expression, mod: LoadedModule, allowed: Set<string>, isConstDecl = true): boolean => {
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e) || ts.isRegularExpressionLiteral(e) || ts.isBigIntLiteral(e)) return true;
    if (ts.isNumericLiteral(e)) {
      const v = Number(e.text);
      return Number.isInteger(v) && Number.isSafeInteger(v);
    }
    if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword || e.kind === ts.SyntaxKind.NullKeyword) return true;
    if (ts.isIdentifier(e)) {
      if (e.text === "undefined") return true;
      const res = resolveIdentInMod(mod, e.text, e);
      return res?.kind === "global" && (allowed.has(res.canon) || regexGlobals.has(res.canon));
    }
    if (ts.isParenthesizedExpression(e)) return isLiteralish(e.expression, mod, allowed, isConstDecl);
    if (ts.isPrefixUnaryExpression(e)) {
      if (e.operator === ts.SyntaxKind.MinusToken || e.operator === ts.SyntaxKind.PlusToken) {
        return isLiteralish(e.operand, mod, allowed, isConstDecl);
      }
      if (isConstDecl && e.operator === ts.SyntaxKind.TildeToken) {
        return isLiteralish(e.operand, mod, allowed, isConstDecl);
      }
      return false;
    }
    if (isConstDecl && ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind;
      if (
        op === ts.SyntaxKind.PlusToken ||
        op === ts.SyntaxKind.MinusToken ||
        op === ts.SyntaxKind.AsteriskToken ||
        op === ts.SyntaxKind.AmpersandToken ||
        op === ts.SyntaxKind.BarToken ||
        op === ts.SyntaxKind.CaretToken ||
        op === ts.SyntaxKind.LessThanLessThanToken ||
        op === ts.SyntaxKind.GreaterThanGreaterThanToken ||
        op === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken
      ) {
        return isLiteralish(e.left, mod, allowed, isConstDecl) && isLiteralish(e.right, mod, allowed, isConstDecl);
      }
      return false;
    }
    if (ts.isArrayLiteralExpression(e)) {
      return e.elements.every((el) =>
        ts.isSpreadElement(el)
          ? isConstDecl && isLiteralish(el.expression, mod, allowed, isConstDecl)
          : !ts.isOmittedExpression(el) && isLiteralish(el, mod, allowed, isConstDecl),
      );
    }
    if (ts.isObjectLiteralExpression(e)) {
      return e.properties.every(
        (p) =>
          (ts.isPropertyAssignment(p) && isLiteralish(p.initializer, mod, allowed, isConstDecl)) ||
          (ts.isShorthandPropertyAssignment(p) && isLiteralish(p.name, mod, allowed, isConstDecl)) ||
          (isConstDecl && ts.isSpreadAssignment(p) && isLiteralish(p.expression, mod, allowed, isConstDecl)),
      );
    }
    if (ts.isTemplateExpression(e)) return e.templateSpans.every((s) => isLiteralish(s.expression, mod, allowed, isConstDecl));
    if (ts.isAsExpression(e) || ts.isTypeAssertionExpression(e) || ts.isNonNullExpression(e) || ts.isSatisfiesExpression(e)) {
      return isLiteralish(e.expression, mod, allowed, isConstDecl);
    }
    if (ts.isPropertyAccessExpression(e) && !e.questionDotToken) {
      if (ts.isIdentifier(e.expression)) {
        const eInfo = mod.enums.get(e.expression.text);
        if (eInfo && eInfo.members.has(e.name.text)) return true;
        const res = resolveIdentInMod(mod, e.expression.text, e.expression);
        if (res?.kind === "enum" && res.info.members.has(e.name.text)) return true;
      }
      if (isConstDecl && constRecordAccessType(e, mod, allowed) !== undefined) return true;
    }
    if (
      isConstDecl &&
      ts.isCallExpression(e) &&
      ts.isPropertyAccessExpression(e.expression) &&
      ts.isIdentifier(e.expression.expression) &&
      e.expression.expression.text === "Object" &&
      (e.expression.name.text === "freeze" || e.expression.name.text === "keys") &&
      e.arguments.length === 1 &&
      isUnshadowedBuiltinInMod(mod, "Object")
    ) {
      return isLiteralish(e.arguments[0]!, mod, allowed, isConstDecl);
    }
    if (ts.isNewExpression(e) && ts.isIdentifier(e.expression) && (e.expression.text === "Set" || e.expression.text === "Map")) {
      const args = e.arguments ?? [];
      if (args.length === 0) return true;
      if (args.length === 1) return isLiteralish(args[0]!, mod, allowed, isConstDecl);
      return false;
    }
    if (isObjectCreateNull(e, mod)) return true;
    const np = unwrapNullProtoLiteral(e, mod);
    if (np && np.obj !== e) return isLiteralish(np.obj, mod, allowed, isConstDecl);
    return false;
  };
  // Collect only top-level consts reachable from `order` and `reachableGenericFns` (transitively across linked modules).
  const usedGlobals = new Set<string>();
  const globalDeps = new Map<string, Set<string>>();
  const collectUsedGlobalIds = (node: ts.Node, mod: LoadedModule, bound: Set<string>, outDeps?: Set<string>): void => {
    withModule(mod, () => {
      const walk = (n: ts.Node): void => {
        if (ts.isTypeNode(n)) return;
        if (
          ts.isIdentifier(n) &&
          !bound.has(n.text) &&
          !(n.parent && ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) &&
          !(n.parent && ts.isPropertyAssignment(n.parent) && n.parent.name === n)
        ) {
          const res = resolveIdentInMod(mod, n.text, n);
          if (res?.kind === "global") {
            usedGlobals.add(res.canon);
            outDeps?.add(res.canon);
          }
        }
        n.forEachChild(walk);
      };
      walk(node);
    });
  };
  const collectPatternDefaultGlobals = (pat: ts.BindingName, mod: LoadedModule, bound: Set<string>): void => {
    if (ts.isIdentifier(pat)) return;
    for (const el of pat.elements) {
      if (ts.isOmittedExpression(el)) continue;
      if (el.initializer) collectUsedGlobalIds(el.initializer, mod, bound);
      collectPatternDefaultGlobals(el.name, mod, bound);
      collectBindingNames(el.name, bound);
    }
  };
  for (const name of [...order, ...reachableGenericFns]) {
    const fn = fnLikes.get(name)!;
    const paramBound = new Set<string>();
    for (const p of fn.params) {
      if (p.initializer) collectUsedGlobalIds(p.initializer, fn.mod, paramBound);
      collectPatternDefaultGlobals(p.name, fn.mod, paramBound);
      collectBindingNames(p.name, paramBound);
    }
    const bound = new Set(paramBound);
    const collectFnBound = (n: ts.Node): void => {
      if (ts.isVariableDeclaration(n)) collectBindingNames(n.name, bound);
      n.forEachChild(collectFnBound);
    };
    collectFnBound(fn.body);
    collectUsedGlobalIds(fn.body, fn.mod, bound);
  }
  const visitedGlobalScan = new Set<string>();
  let grewGlobals = true;
  while (grewGlobals) {
    grewGlobals = false;
    for (const gName of [...usedGlobals]) {
      if (visitedGlobalScan.has(gName)) continue;
      visitedGlobalScan.add(gName);
      const gd = globalDeclMap.get(gName);
      if (!gd) continue;
      const deps = new Set<string>();
      globalDeps.set(gName, deps);
      const beforeSize = usedGlobals.size;
      collectUsedGlobalIds(gd.init, gd.mod, new Set(), deps);
      if (usedGlobals.size > beforeSize) grewGlobals = true;
    }
  }
  // Topological sort of reachable globals (dependency-first) with cycle detection.
  const orderedGlobals: GlobalDeclInfo[] = [];
  const gState = new Map<string, "visiting" | "done">();
  const visitGlobal = (gName: string, path: string[]): void => {
    const st = gState.get(gName);
    if (st === "done") return;
    const gd = globalDeclMap.get(gName);
    if (!gd) return;
    if (st === "visiting") {
      withModule(gd.mod, () =>
        fail(gd.node, `cyclic top-level const initializer (${[...path, gd.localName].join(" -> ")}) is not supported`),
      );
    }
    gState.set(gName, "visiting");
    for (const dep of globalDeps.get(gName) ?? []) {
      if (usedGlobals.has(dep)) visitGlobal(dep, [...path, gd.localName]);
    }
    gState.set(gName, "done");
    orderedGlobals.push(gd);
  };
  for (const gName of globalDeclOrder) {
    if (usedGlobals.has(gName)) visitGlobal(gName, []);
  }
  for (const gName of usedGlobals) visitGlobal(gName, []);

  // Pure static module-init evaluator for top-level `const` lookup tables
  // (e.g. `const table = new Uint8Array(128); for (const [k, v] of Object.entries(src)) { ... }`).
  // Only accepts deterministic, pure startup loops whose target tables are provably
  // never mutated or aliased/escaped outside their startup init loops in the defining
  // module or any linked importing module.
  type StaticTypedArrayKind = "Uint8Array" | "Int8Array" | "Uint16Array" | "Int16Array" | "Uint32Array" | "Int32Array";
  type StaticInitVal =
    | { kind: "int"; value: number }
    | { kind: "string"; value: string }
    | { kind: "bool"; value: boolean }
    | { kind: "array"; elems: StaticInitVal[] }
    | { kind: "typedArray"; ctor: StaticTypedArrayKind; elems: number[] }
    | { kind: "object"; nullProto: boolean; entries: Map<string, StaticInitVal> };
  interface FrozenStaticTable {
    val: Extract<StaticInitVal, { kind: "typedArray" | "object" }>;
    initStmts: Set<ts.Statement>;
    lastInitStmtIdx: number;
    readDeps: Set<string>;
  }
  interface ModuleStaticInitAnalysis {
    frozenTables: Map<string, FrozenStaticTable>;
    consumedInitStmts: Set<ts.Statement>;
  }
  const TYPED_ARRAY_CTORS = new Set<StaticTypedArrayKind>([
    "Uint8Array",
    "Int8Array",
    "Uint16Array",
    "Int16Array",
    "Uint32Array",
    "Int32Array",
  ]);
  const MAX_STATIC_TABLE_LEN = 4096;
  const MAX_STATIC_INIT_STEPS = 10000;
  const clampStaticTypedElem = (ctor: StaticTypedArrayKind, v: number): number => {
    switch (ctor) {
      case "Uint8Array": return v & 0xff;
      case "Int8Array": return (v << 24) >> 24;
      case "Uint16Array": return v & 0xffff;
      case "Int16Array": return (v << 16) >> 16;
      case "Uint32Array": return v >>> 0;
      case "Int32Array": return v | 0;
    }
  };
  const cloneStaticInitVal = (v: StaticInitVal): StaticInitVal => {
    if (v.kind === "array") return { kind: "array", elems: v.elems.map(cloneStaticInitVal) };
    if (v.kind === "typedArray") return { kind: "typedArray", ctor: v.ctor, elems: [...v.elems] };
    if (v.kind === "object") {
      const m = new Map<string, StaticInitVal>();
      for (const [k, ev] of v.entries) m.set(k, cloneStaticInitVal(ev));
      return { kind: "object", nullProto: v.nullProto, entries: m };
    }
    return v;
  };
  const isAssignmentOpKind = (k: ts.SyntaxKind): boolean =>
    k === ts.SyntaxKind.EqualsToken ||
    k === ts.SyntaxKind.PlusEqualsToken ||
    k === ts.SyntaxKind.MinusEqualsToken ||
    k === ts.SyntaxKind.AsteriskEqualsToken ||
    k === ts.SyntaxKind.SlashEqualsToken ||
    k === ts.SyntaxKind.PercentEqualsToken ||
    k === ts.SyntaxKind.AmpersandEqualsToken ||
    k === ts.SyntaxKind.BarEqualsToken ||
    k === ts.SyntaxKind.CaretEqualsToken ||
    k === ts.SyntaxKind.LessThanLessThanEqualsToken ||
    k === ts.SyntaxKind.GreaterThanGreaterThanEqualsToken ||
    k === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken ||
    k === ts.SyntaxKind.AsteriskAsteriskEqualsToken ||
    k === ts.SyntaxKind.BarBarEqualsToken ||
    k === ts.SyntaxKind.AmpersandAmpersandEqualsToken ||
    k === ts.SyntaxKind.QuestionQuestionEqualsToken;

  const isStaticTableReadOnlyInMod = (
    mod: LoadedModule,
    localName: string,
    initStmts: ReadonlySet<ts.Statement>,
    lastInitStmtIdx: number,
  ): boolean => {
    if (mod.hasEval) return false;
    // If class desugaring produced a distinct AST, reject if any skipped class in rawSf references `localName`.
    if (mod.rawSf !== mod.sf) {
      let skippedRef = false;
      for (const st of mod.rawSf.statements) {
        if (ts.isClassDeclaration(st) && st.name && mod.skippedDecls.has(st.name.text)) {
          if (collectReferencedIds(st).has(localName)) skippedRef = true;
        }
      }
      if (skippedRef) return false;
    }
    const topStmtOf = (n: ts.Node): number => {
      let cur: ts.Node | undefined = n;
      while (cur && cur.parent !== mod.sf) cur = cur.parent;
      return cur ? mod.sf.statements.indexOf(cur as ts.Statement) : -1;
    };
    const isMutatedLhs = (exprNode: ts.Node): boolean => {
      let cur: ts.Node = exprNode;
      while (cur.parent && (ts.isParenthesizedExpression(cur.parent) || ts.isNonNullExpression(cur.parent) || ts.isAsExpression(cur.parent))) {
        cur = cur.parent;
      }
      const p = cur.parent;
      if (!p) return false;
      if (ts.isBinaryExpression(p) && p.left === cur && isAssignmentOpKind(p.operatorToken.kind)) return true;
      if (ts.isPrefixUnaryExpression(p) && (p.operator === ts.SyntaxKind.PlusPlusToken || p.operator === ts.SyntaxKind.MinusMinusToken)) return true;
      if (ts.isPostfixUnaryExpression(p) && (p.operator === ts.SyntaxKind.PlusPlusToken || p.operator === ts.SyntaxKind.MinusMinusToken)) return true;
      if (ts.isDeleteExpression(p)) return true;
      return false;
    };
    let ok = true;
    const walk = (n: ts.Node, shadowed: ReadonlySet<string>): void => {
      if (!ok) return;
      if (ts.isTypeNode(n)) return;
      if (initStmts.has(n as ts.Statement)) return;
      if (ts.isWithStatement(n)) {
        ok = false;
        return;
      }
      if (ts.isImportDeclaration(n) || ts.isExportDeclaration(n)) return;
      if (ts.isFunctionLike(n)) {
        const inner = new Set(shadowed);
        if ((ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n)) && n.name) inner.add(n.name.text);
        for (const p of n.parameters) {
          if (p.initializer) walk(p.initializer, inner);
          collectBindingNames(p.name, inner);
        }
        const fnBody = (n as ts.FunctionLikeDeclarationBase).body;
        if (fnBody) walk(fnBody, inner);
        return;
      }
      if (ts.isBlock(n)) {
        const inner = new Set(shadowed);
        for (const st of n.statements) {
          if (ts.isFunctionDeclaration(st) && st.name) inner.add(st.name.text);
        }
        for (const st of n.statements) {
          if (ts.isVariableStatement(st)) {
            for (const d of st.declarationList.declarations) {
              if (d.initializer) walk(d.initializer, inner);
              collectBindingNames(d.name, inner);
            }
          } else {
            walk(st, inner);
          }
        }
        return;
      }
      if (ts.isForStatement(n)) {
        const inner = new Set(shadowed);
        if (n.initializer) {
          if (ts.isVariableDeclarationList(n.initializer)) {
            for (const d of n.initializer.declarations) {
              if (d.initializer) walk(d.initializer, inner);
              collectBindingNames(d.name, inner);
            }
          } else {
            walk(n.initializer, inner);
          }
        }
        if (n.condition) walk(n.condition, inner);
        if (n.incrementor) walk(n.incrementor, inner);
        walk(n.statement, inner);
        return;
      }
      if (ts.isForOfStatement(n) || ts.isForInStatement(n)) {
        walk(n.expression, shadowed);
        const inner = new Set(shadowed);
        if (ts.isVariableDeclarationList(n.initializer)) {
          for (const d of n.initializer.declarations) collectBindingNames(d.name, inner);
        } else {
          walk(n.initializer, inner);
        }
        walk(n.statement, inner);
        return;
      }
      if (ts.isCatchClause(n)) {
        const inner = new Set(shadowed);
        if (n.variableDeclaration) collectBindingNames(n.variableDeclaration.name, inner);
        walk(n.block, inner);
        return;
      }
      if (ts.isIdentifier(n) && n.text === localName && !shadowed.has(localName)) {
        const p = n.parent;
        if (!p) {
          ok = false;
          return;
        }
        // Own top-level declaration binding name
        if (
          ts.isVariableDeclaration(p) &&
          p.name === n &&
          p.parent &&
          ts.isVariableDeclarationList(p.parent) &&
          p.parent.parent &&
          ts.isVariableStatement(p.parent.parent) &&
          p.parent.parent.parent === mod.sf
        ) {
          return;
        }
        // Property/key label positions (not value reads)
        if (ts.isPropertyAccessExpression(p) && p.name === n) return;
        if (ts.isPropertyAssignment(p) && p.name === n) return;
        if (ts.isLabeledStatement(p) && p.label === n) return;
        if (ts.isBreakOrContinueStatement(p) && p.label === n) return;
        // Top-level read before startup init finishes is unsound.
        const stmtIdx = topStmtOf(n);
        if (lastInitStmtIdx >= 0 && stmtIdx >= 0 && stmtIdx < lastInitStmtIdx) {
          // Allow reads inside hoisted function declarations (only execute after module init).
          let inFn = false;
          let cur: ts.Node | undefined = p;
          while (cur && cur !== mod.sf) {
            if (ts.isFunctionLike(cur)) {
              inFn = true;
              break;
            }
            cur = cur.parent;
          }
          if (!inFn) {
            ok = false;
            return;
          }
        }
        // Allow only provably read-only, non-escaping usages:
        // 1. `table[idx]` (not mutated)
        if (ts.isElementAccessExpression(p) && p.expression === n) {
          if (isMutatedLhs(p)) ok = false;
          return;
        }
        // 2. `table.length` (not mutated) or read-only methods `at`/`includes`/`indexOf`
        if (ts.isPropertyAccessExpression(p) && p.expression === n) {
          const prop = p.name.text;
          if (prop === "length") {
            if (isMutatedLhs(p)) ok = false;
            return;
          }
          if (
            (prop === "at" || prop === "includes" || prop === "indexOf") &&
            p.parent &&
            ts.isCallExpression(p.parent) &&
            p.parent.expression === p
          ) {
            return;
          }
          ok = false;
          return;
        }
        // 3. `k in table`
        if (ts.isBinaryExpression(p) && p.operatorToken.kind === ts.SyntaxKind.InKeyword && p.right === n) {
          return;
        }
        // 4. `Object.keys/values/entries/hasOwn(table, ...)`
        if (
          ts.isCallExpression(p) &&
          p.arguments[0] === n &&
          ts.isPropertyAccessExpression(p.expression) &&
          ts.isIdentifier(p.expression.expression) &&
          p.expression.expression.text === "Object" &&
          !shadowed.has("Object") &&
          isUnshadowedBuiltinInMod(mod, "Object") &&
          (p.expression.name.text === "keys" ||
            p.expression.name.text === "values" ||
            p.expression.name.text === "entries" ||
            p.expression.name.text === "hasOwn")
        ) {
          return;
        }
        // Anything else (aliasing, escaping to a call/return/property, or mutation) is rejected.
        ok = false;
        return;
      }
      ts.forEachChild(n, (child) => walk(child, shadowed));
    };
    walk(mod.sf, new Set());
    return ok;
  };

  const moduleStaticInitCache = new Map<LoadedModule, ModuleStaticInitAnalysis>();
  const analyzeModuleStaticInits = (mod: LoadedModule): ModuleStaticInitAnalysis => {
    const cached = moduleStaticInitCache.get(mod);
    if (cached) return cached;
    const empty: ModuleStaticInitAnalysis = { frozenTables: new Map(), consumedInitStmts: new Set() };
    if (mod.hasEval) {
      moduleStaticInitCache.set(mod, empty);
      return empty;
    }
    const staticVals = new Map<string, StaticInitVal>();
    const candidates = new Map<
      string,
      {
        kind: "typedArray" | "object";
        initStmts: Set<ts.Statement>;
        lastInitStmtIdx: number;
        readDeps: Set<string>;
        written: boolean;
      }
    >();
    const consumedInitStmts = new Set<ts.Statement>();
    const ignoredSet = new Set<ts.Statement>(mod.ignoredTopLevelStmts);

    const unwrapInit = (e: ts.Expression): ts.Expression => {
      let cur = e;
      for (;;) {
        if (
          ts.isParenthesizedExpression(cur) ||
          ts.isAsExpression(cur) ||
          ts.isTypeAssertionExpression(cur) ||
          ts.isSatisfiesExpression(cur) ||
          ts.isNonNullExpression(cur)
        ) {
          cur = cur.expression;
          continue;
        }
        if (
          ts.isCallExpression(cur) &&
          ts.isPropertyAccessExpression(cur.expression) &&
          ts.isIdentifier(cur.expression.expression) &&
          cur.expression.expression.text === "Object" &&
          cur.expression.name.text === "freeze" &&
          cur.arguments.length === 1 &&
          isUnshadowedBuiltinInMod(mod, "Object")
        ) {
          cur = cur.arguments[0]!;
          continue;
        }
        break;
      }
      return cur;
    };

    const evalExpr = (
      e: ts.Expression,
      vals: Map<string, StaticInitVal>,
      locals: Map<string, StaticInitVal>,
      readDeps?: Set<string>,
    ): StaticInitVal | undefined => {
      const cur = unwrapInit(e);
      if (ts.isNumericLiteral(cur)) {
        const v = Number(cur.text);
        return Number.isInteger(v) && Number.isSafeInteger(v) ? { kind: "int", value: v } : undefined;
      }
      if (ts.isStringLiteral(cur) || ts.isNoSubstitutionTemplateLiteral(cur)) {
        return { kind: "string", value: cur.text };
      }
      if (cur.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true };
      if (cur.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false };
      if (ts.isIdentifier(cur)) {
        if (locals.has(cur.text)) return locals.get(cur.text);
        if (vals.has(cur.text)) {
          readDeps?.add(cur.text);
          return vals.get(cur.text);
        }
        return undefined;
      }
      if (ts.isPrefixUnaryExpression(cur)) {
        const v = evalExpr(cur.operand, vals, locals, readDeps);
        if (!v) return undefined;
        if (cur.operator === ts.SyntaxKind.MinusToken && v.kind === "int") {
          const r = -v.value;
          return Number.isSafeInteger(r) ? { kind: "int", value: r } : undefined;
        }
        if (cur.operator === ts.SyntaxKind.PlusToken && v.kind === "int") return v;
        if (cur.operator === ts.SyntaxKind.TildeToken && v.kind === "int") return { kind: "int", value: ~v.value };
        if (cur.operator === ts.SyntaxKind.ExclamationToken && v.kind === "bool") return { kind: "bool", value: !v.value };
        return undefined;
      }
      if (ts.isBinaryExpression(cur)) {
        const op = cur.operatorToken.kind;
        if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
          const lv = evalExpr(cur.left, vals, locals, readDeps);
          if (!lv || lv.kind !== "bool") return undefined;
          return lv.value ? evalExpr(cur.right, vals, locals, readDeps) : lv;
        }
        if (op === ts.SyntaxKind.BarBarToken) {
          const lv = evalExpr(cur.left, vals, locals, readDeps);
          if (!lv || lv.kind !== "bool") return undefined;
          return lv.value ? lv : evalExpr(cur.right, vals, locals, readDeps);
        }
        const lv = evalExpr(cur.left, vals, locals, readDeps);
        const rv = evalExpr(cur.right, vals, locals, readDeps);
        if (!lv || !rv) return undefined;
        if (lv.kind === "int" && rv.kind === "int") {
          let r: number | undefined;
          switch (op) {
            case ts.SyntaxKind.PlusToken: r = lv.value + rv.value; break;
            case ts.SyntaxKind.MinusToken: r = lv.value - rv.value; break;
            case ts.SyntaxKind.AsteriskToken: r = lv.value * rv.value; break;
            case ts.SyntaxKind.PercentToken: r = rv.value === 0 ? undefined : lv.value % rv.value; break;
            case ts.SyntaxKind.AmpersandToken: r = lv.value & rv.value; break;
            case ts.SyntaxKind.BarToken: r = lv.value | rv.value; break;
            case ts.SyntaxKind.CaretToken: r = lv.value ^ rv.value; break;
            case ts.SyntaxKind.LessThanLessThanToken: r = lv.value << rv.value; break;
            case ts.SyntaxKind.GreaterThanGreaterThanToken: r = lv.value >> rv.value; break;
            case ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken: r = lv.value >>> rv.value; break;
            case ts.SyntaxKind.LessThanToken: return { kind: "bool", value: lv.value < rv.value };
            case ts.SyntaxKind.LessThanEqualsToken: return { kind: "bool", value: lv.value <= rv.value };
            case ts.SyntaxKind.GreaterThanToken: return { kind: "bool", value: lv.value > rv.value };
            case ts.SyntaxKind.GreaterThanEqualsToken: return { kind: "bool", value: lv.value >= rv.value };
            case ts.SyntaxKind.EqualsEqualsEqualsToken: return { kind: "bool", value: lv.value === rv.value };
            case ts.SyntaxKind.ExclamationEqualsEqualsToken: return { kind: "bool", value: lv.value !== rv.value };
            default: return undefined;
          }
          return r !== undefined && Number.isInteger(r) && Number.isSafeInteger(r) ? { kind: "int", value: r } : undefined;
        }
        if (lv.kind === "string" && rv.kind === "string") {
          if (op === ts.SyntaxKind.PlusToken) return { kind: "string", value: lv.value + rv.value };
          if (op === ts.SyntaxKind.EqualsEqualsEqualsToken) return { kind: "bool", value: lv.value === rv.value };
          if (op === ts.SyntaxKind.ExclamationEqualsEqualsToken) return { kind: "bool", value: lv.value !== rv.value };
          if (op === ts.SyntaxKind.LessThanToken) return { kind: "bool", value: lv.value < rv.value };
          if (op === ts.SyntaxKind.LessThanEqualsToken) return { kind: "bool", value: lv.value <= rv.value };
          if (op === ts.SyntaxKind.GreaterThanToken) return { kind: "bool", value: lv.value > rv.value };
          if (op === ts.SyntaxKind.GreaterThanEqualsToken) return { kind: "bool", value: lv.value >= rv.value };
        }
        if (lv.kind === "bool" && rv.kind === "bool") {
          if (op === ts.SyntaxKind.EqualsEqualsEqualsToken) return { kind: "bool", value: lv.value === rv.value };
          if (op === ts.SyntaxKind.ExclamationEqualsEqualsToken) return { kind: "bool", value: lv.value !== rv.value };
        }
        return undefined;
      }
      if (ts.isConditionalExpression(cur)) {
        const c = evalExpr(cur.condition, vals, locals, readDeps);
        if (!c || c.kind !== "bool") return undefined;
        return evalExpr(c.value ? cur.whenTrue : cur.whenFalse, vals, locals, readDeps);
      }
      if (ts.isArrayLiteralExpression(cur)) {
        const elems: StaticInitVal[] = [];
        for (const el of cur.elements) {
          if (ts.isOmittedExpression(el)) return undefined;
          if (ts.isSpreadElement(el)) {
            const sv = evalExpr(el.expression, vals, locals, readDeps);
            if (!sv || sv.kind !== "array") return undefined;
            elems.push(...sv.elems);
          } else {
            const ev = evalExpr(el, vals, locals, readDeps);
            if (!ev) return undefined;
            elems.push(ev);
          }
        }
        return { kind: "array", elems };
      }
      if (ts.isObjectLiteralExpression(cur)) {
        const entries = new Map<string, StaticInitVal>();
        for (const prop of cur.properties) {
          if (ts.isPropertyAssignment(prop)) {
            let k: string | undefined;
            if (ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name) || ts.isNoSubstitutionTemplateLiteral(prop.name)) {
              k = prop.name.text;
            } else if (ts.isNumericLiteral(prop.name)) {
              const kv = Number(prop.name.text);
              if (!Number.isInteger(kv) || !Number.isSafeInteger(kv)) return undefined;
              k = String(kv);
            }
            if (k === undefined || k === "__proto__") return undefined;
            const v = evalExpr(prop.initializer, vals, locals, readDeps);
            if (!v) return undefined;
            entries.set(k, v);
          } else if (ts.isShorthandPropertyAssignment(prop)) {
            const k = prop.name.text;
            if (k === "__proto__") return undefined;
            const v = evalExpr(prop.name, vals, locals, readDeps);
            if (!v) return undefined;
            entries.set(k, v);
          } else if (ts.isSpreadAssignment(prop)) {
            const sv = evalExpr(prop.expression, vals, locals, readDeps);
            if (!sv || sv.kind !== "object") return undefined;
            for (const [k, v] of sv.entries) entries.set(k, cloneStaticInitVal(v));
          } else {
            return undefined;
          }
        }
        return { kind: "object", nullProto: false, entries };
      }
      if (ts.isPropertyAccessExpression(cur) && !cur.questionDotToken) {
        const recv = evalExpr(cur.expression, vals, locals, readDeps);
        if (!recv) return undefined;
        if (cur.name.text === "length") {
          if (recv.kind === "string") return { kind: "int", value: recv.value.length };
          if (recv.kind === "array") return { kind: "int", value: recv.elems.length };
          if (recv.kind === "typedArray") return { kind: "int", value: recv.elems.length };
        }
        if (recv.kind === "object" && recv.entries.has(cur.name.text)) {
          return recv.entries.get(cur.name.text);
        }
        return undefined;
      }
      if (ts.isElementAccessExpression(cur) && !cur.questionDotToken) {
        const recv = evalExpr(cur.expression, vals, locals, readDeps);
        const idx = evalExpr(cur.argumentExpression, vals, locals, readDeps);
        if (!recv || !idx) return undefined;
        if (recv.kind === "array" && idx.kind === "int" && idx.value >= 0 && idx.value < recv.elems.length) {
          return recv.elems[idx.value];
        }
        if (recv.kind === "typedArray" && idx.kind === "int" && idx.value >= 0 && idx.value < recv.elems.length) {
          return { kind: "int", value: recv.elems[idx.value]! };
        }
        if (recv.kind === "string" && idx.kind === "int" && idx.value >= 0 && idx.value < recv.value.length) {
          return { kind: "string", value: recv.value[idx.value]! };
        }
        if (recv.kind === "object" && (idx.kind === "string" || idx.kind === "int")) {
          const ks = idx.kind === "string" ? idx.value : String(idx.value);
          if (recv.entries.has(ks)) return recv.entries.get(ks);
        }
        return undefined;
      }
      if (ts.isCallExpression(cur) && ts.isPropertyAccessExpression(cur.expression) && !cur.expression.questionDotToken) {
        const prop = cur.expression.name.text;
        if (
          ts.isIdentifier(cur.expression.expression) &&
          cur.expression.expression.text === "String" &&
          !locals.has("String") &&
          isUnshadowedBuiltinInMod(mod, "String") &&
          prop === "fromCharCode" &&
          cur.arguments.length === 1
        ) {
          const a = evalExpr(cur.arguments[0]!, vals, locals, readDeps);
          if (a && a.kind === "int" && a.value >= 0 && a.value <= 0xffff) {
            return { kind: "string", value: String.fromCharCode(a.value) };
          }
          return undefined;
        }
        const recv = evalExpr(cur.expression.expression, vals, locals, readDeps);
        if (recv && recv.kind === "string") {
          if (prop === "charCodeAt" && cur.arguments.length === 1) {
            const a = evalExpr(cur.arguments[0]!, vals, locals, readDeps);
            if (!a || a.kind !== "int" || a.value < 0 || a.value >= recv.value.length) return undefined;
            return { kind: "int", value: recv.value.charCodeAt(a.value) };
          }
          if (prop === "toUpperCase" && cur.arguments.length === 0) {
            return { kind: "string", value: recv.value.toUpperCase() };
          }
          if (prop === "toLowerCase" && cur.arguments.length === 0) {
            return { kind: "string", value: recv.value.toLowerCase() };
          }
        }
      }
      return undefined;
    };

    for (let stmtIdx = 0; stmtIdx < mod.sf.statements.length; stmtIdx++) {
      const stmt = mod.sf.statements[stmtIdx]!;
      if (ts.isVariableStatement(stmt)) {
        const isConst = (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0;
        const isLet = (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0;
        if (!isConst && !isLet) continue;
        for (const decl of stmt.declarationList.declarations) {
          if (!ts.isIdentifier(decl.name) || !decl.initializer) continue;
          const dname = decl.name.text;
          if (isLet && (mod.hasEval || mod.reassignedIds.has(dname))) continue;
          const initU = unwrapInit(decl.initializer);
          if (
            ts.isNewExpression(initU) &&
            ts.isIdentifier(initU.expression) &&
            TYPED_ARRAY_CTORS.has(initU.expression.text as StaticTypedArrayKind) &&
            isUnshadowedBuiltinInMod(mod, initU.expression.text) &&
            (initU.arguments?.length ?? 0) === 1
          ) {
            const lenVal = evalExpr(initU.arguments![0]!, staticVals, new Map());
            if (lenVal && lenVal.kind === "int" && lenVal.value >= 0 && lenVal.value <= MAX_STATIC_TABLE_LEN) {
              const ctor = initU.expression.text as StaticTypedArrayKind;
              staticVals.set(dname, { kind: "typedArray", ctor, elems: new Array<number>(lenVal.value).fill(0) });
              candidates.set(dname, { kind: "typedArray", initStmts: new Set(), lastInitStmtIdx: stmtIdx, readDeps: new Set(), written: false });
              continue;
            }
          }
          if (isObjectCreateNull(initU, mod)) {
            staticVals.set(dname, { kind: "object", nullProto: true, entries: new Map() });
            candidates.set(dname, { kind: "object", initStmts: new Set(), lastInitStmtIdx: stmtIdx, readDeps: new Set(), written: false });
            continue;
          }
          if (ts.isObjectLiteralExpression(initU) && initU.properties.length === 0) {
            staticVals.set(dname, { kind: "object", nullProto: false, entries: new Map() });
            candidates.set(dname, { kind: "object", initStmts: new Set(), lastInitStmtIdx: stmtIdx, readDeps: new Set(), written: false });
            continue;
          }
          const v = evalExpr(decl.initializer, staticVals, new Map());
          if (v) staticVals.set(dname, v);
        }
        continue;
      }
      if (!ignoredSet.has(stmt)) continue;
      if (!ts.isForOfStatement(stmt) && !ts.isForStatement(stmt)) continue;

      // Transactionally execute pure static startup loop on a snapshot of `staticVals`.
      const txVals = new Map<string, StaticInitVal>();
      for (const [k, v] of staticVals) txVals.set(k, cloneStaticInitVal(v));
      const writtenTargets = new Set<string>();
      const loopReadDeps = new Set<string>();
      let steps = 0;

      const execBodyStmt = (s: ts.Statement, locals: Map<string, StaticInitVal>, mutableLocals: Set<string>): boolean => {
        if (++steps > MAX_STATIC_INIT_STEPS) return false;
        if (ts.isEmptyStatement(s)) return true;
        if (ts.isBlock(s)) {
          const innerLocals = new Map(locals);
          const innerMut = new Set(mutableLocals);
          for (const st of s.statements) {
            if (!execBodyStmt(st, innerLocals, innerMut)) return false;
          }
          for (const k of mutableLocals) {
            if (innerLocals.has(k)) locals.set(k, innerLocals.get(k)!);
          }
          return true;
        }
        if (ts.isVariableStatement(s)) {
          const isConst = (s.declarationList.flags & ts.NodeFlags.Const) !== 0;
          const isLet = (s.declarationList.flags & ts.NodeFlags.Let) !== 0;
          if (!isConst && !isLet) return false;
          for (const d of s.declarationList.declarations) {
            if (!d.initializer) return false;
            const v = evalExpr(d.initializer, txVals, locals, loopReadDeps);
            if (!v) return false;
            if (ts.isIdentifier(d.name)) {
              locals.set(d.name.text, v);
              if (isLet) mutableLocals.add(d.name.text);
            } else {
              return false;
            }
          }
          return true;
        }
        if (ts.isIfStatement(s)) {
          const cond = evalExpr(s.expression, txVals, locals, loopReadDeps);
          if (!cond || cond.kind !== "bool") return false;
          if (cond.value) return execBodyStmt(s.thenStatement, locals, mutableLocals);
          if (s.elseStatement) return execBodyStmt(s.elseStatement, locals, mutableLocals);
          return true;
        }
        if (ts.isExpressionStatement(s)) {
          const ex = s.expression;
          if (ts.isBinaryExpression(ex) && ex.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
            if (ts.isIdentifier(ex.left)) {
              if (!mutableLocals.has(ex.left.text)) return false;
              const v = evalExpr(ex.right, txVals, locals, loopReadDeps);
              if (!v) return false;
              locals.set(ex.left.text, v);
              return true;
            }
            if (ts.isElementAccessExpression(ex.left) && !ex.left.questionDotToken && ts.isIdentifier(ex.left.expression)) {
              const tName = ex.left.expression.text;
              if (locals.has(tName) || !candidates.has(tName)) return false;
              const tVal = txVals.get(tName);
              const idxV = evalExpr(ex.left.argumentExpression, txVals, locals, loopReadDeps);
              const rhsV = evalExpr(ex.right, txVals, locals, loopReadDeps);
              if (!tVal || !idxV || !rhsV) return false;
              if (tVal.kind === "typedArray") {
                if (idxV.kind !== "int" || idxV.value < 0 || idxV.value >= tVal.elems.length) return false;
                if (rhsV.kind !== "int") return false;
                tVal.elems[idxV.value] = clampStaticTypedElem(tVal.ctor, rhsV.value);
                writtenTargets.add(tName);
                return true;
              }
              if (tVal.kind === "object") {
                if (idxV.kind !== "string" && idxV.kind !== "int") return false;
                const keyStr = idxV.kind === "string" ? idxV.value : String(idxV.value);
                if (keyStr === "__proto__") return false;
                if (rhsV.kind !== "int" && rhsV.kind !== "string" && rhsV.kind !== "bool") return false;
                tVal.entries.set(keyStr, rhsV);
                writtenTargets.add(tName);
                return true;
              }
            }
          }
          return false;
        }
        return false;
      };

      let loopOk = false;
      if (ts.isForOfStatement(stmt) && !stmt.awaitModifier) {
        if (ts.isVariableDeclarationList(stmt.initializer) && stmt.initializer.declarations.length === 1) {
          const decl = stmt.initializer.declarations[0]!;
          const isConstOrLet =
            (stmt.initializer.flags & ts.NodeFlags.Const) !== 0 ||
            (stmt.initializer.flags & ts.NodeFlags.Let) !== 0;
          const iterU = unwrapInit(stmt.expression);
          let items: StaticInitVal[] | undefined;
          if (
            isConstOrLet &&
            ts.isCallExpression(iterU) &&
            ts.isPropertyAccessExpression(iterU.expression) &&
            ts.isIdentifier(iterU.expression.expression) &&
            iterU.expression.expression.text === "Object" &&
            isUnshadowedBuiltinInMod(mod, "Object") &&
            iterU.arguments.length === 1
          ) {
            const prop = iterU.expression.name.text;
            const srcObj = evalExpr(iterU.arguments[0]!, txVals, new Map(), loopReadDeps);
            if (srcObj && srcObj.kind === "object") {
              if (prop === "entries") {
                items = [...srcObj.entries.entries()].map(([k, v]) => ({
                  kind: "array",
                  elems: [{ kind: "string", value: k }, cloneStaticInitVal(v)],
                }));
              } else if (prop === "keys") {
                items = [...srcObj.entries.keys()].map((k) => ({ kind: "string", value: k }));
              } else if (prop === "values") {
                items = [...srcObj.entries.values()].map(cloneStaticInitVal);
              }
            }
          } else if (isConstOrLet) {
            const srcVal = evalExpr(iterU, txVals, new Map(), loopReadDeps);
            if (srcVal?.kind === "array") {
              items = srcVal.elems.map(cloneStaticInitVal);
            } else if (srcVal?.kind === "typedArray") {
              items = srcVal.elems.map((n) => ({ kind: "int", value: n }));
            } else if (srcVal?.kind === "string") {
              items = [...srcVal.value].map((ch) => ({ kind: "string", value: ch }));
            }
          }
          if (items) {
            loopOk = true;
            for (const item of items) {
              const iterLocals = new Map<string, StaticInitVal>();
              const iterMut = new Set<string>();
              if (ts.isIdentifier(decl.name)) {
                iterLocals.set(decl.name.text, item);
              } else if (ts.isArrayBindingPattern(decl.name)) {
                if (item.kind !== "array" || decl.name.elements.length > item.elems.length) {
                  loopOk = false;
                  break;
                }
                for (let bi = 0; bi < decl.name.elements.length; bi++) {
                  const be = decl.name.elements[bi]!;
                  if (ts.isOmittedExpression(be)) continue;
                  if (!ts.isIdentifier(be.name) || be.dotDotDotToken || be.initializer) {
                    loopOk = false;
                    break;
                  }
                  iterLocals.set(be.name.text, item.elems[bi]!);
                }
                if (!loopOk) break;
              } else {
                loopOk = false;
                break;
              }
              if (!execBodyStmt(stmt.statement, iterLocals, iterMut)) {
                loopOk = false;
                break;
              }
            }
          }
        }
      } else if (ts.isForStatement(stmt)) {
        if (
          stmt.initializer &&
          ts.isVariableDeclarationList(stmt.initializer) &&
          (stmt.initializer.flags & ts.NodeFlags.Let) !== 0 &&
          stmt.initializer.declarations.length === 1 &&
          stmt.condition &&
          stmt.incrementor
        ) {
          const decl = stmt.initializer.declarations[0]!;
          if (ts.isIdentifier(decl.name) && decl.initializer) {
            const iName = decl.name.text;
            const startV = evalExpr(decl.initializer, txVals, new Map(), loopReadDeps);
            if (startV && startV.kind === "int") {
              const loopLocals = new Map<string, StaticInitVal>([[iName, startV]]);
              const loopMut = new Set<string>([iName]);
              loopOk = true;
              for (;;) {
                if (++steps > MAX_STATIC_INIT_STEPS) {
                  loopOk = false;
                  break;
                }
                const cVal = evalExpr(stmt.condition, txVals, loopLocals, loopReadDeps);
                if (!cVal || cVal.kind !== "bool") {
                  loopOk = false;
                  break;
                }
                if (!cVal.value) break;
                if (!execBodyStmt(stmt.statement, loopLocals, loopMut)) {
                  loopOk = false;
                  break;
                }
                const inc = stmt.incrementor;
                const curI = loopLocals.get(iName);
                if (!curI || curI.kind !== "int") {
                  loopOk = false;
                  break;
                }
                let nextI: number | undefined;
                if (
                  (ts.isPostfixUnaryExpression(inc) || ts.isPrefixUnaryExpression(inc)) &&
                  ts.isIdentifier(inc.operand) &&
                  inc.operand.text === iName
                ) {
                  if (inc.operator === ts.SyntaxKind.PlusPlusToken) nextI = curI.value + 1;
                  else if (inc.operator === ts.SyntaxKind.MinusMinusToken) nextI = curI.value - 1;
                } else if (ts.isBinaryExpression(inc) && ts.isIdentifier(inc.left) && inc.left.text === iName) {
                  const rv = evalExpr(inc.right, txVals, loopLocals, loopReadDeps);
                  if (rv && rv.kind === "int") {
                    if (inc.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken) nextI = curI.value + rv.value;
                    else if (inc.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken) nextI = curI.value - rv.value;
                    else if (inc.operatorToken.kind === ts.SyntaxKind.EqualsToken) nextI = rv.value;
                  }
                }
                if (nextI === undefined || !Number.isSafeInteger(nextI)) {
                  loopOk = false;
                  break;
                }
                loopLocals.set(iName, { kind: "int", value: nextI });
              }
            }
          }
        }
      }

      if (loopOk && writtenTargets.size > 0) {
        // Verify no read-only non-table source dependency is mutated anywhere in `mod`.
        let depsImmutable = true;
        for (const dep of loopReadDeps) {
          if (!candidates.has(dep) && mod.mutatedIds.has(dep)) {
            depsImmutable = false;
            break;
          }
        }
        if (depsImmutable) {
          for (const tName of writtenTargets) {
            staticVals.set(tName, txVals.get(tName)!);
            const c = candidates.get(tName)!;
            c.written = true;
            c.initStmts.add(stmt);
            c.lastInitStmtIdx = stmtIdx;
            for (const dep of loopReadDeps) c.readDeps.add(dep);
          }
          consumedInitStmts.add(stmt);
        }
      }
    }

    // Build candidate frozen tables (typedArrays always; objects only when populated by an init loop).
    const frozenTables = new Map<string, FrozenStaticTable>();
    for (const [name, c] of candidates) {
      if (c.kind === "object" && !c.written) continue;
      const val = staticVals.get(name);
      if (!val || (val.kind !== "typedArray" && val.kind !== "object")) continue;
      frozenTables.set(name, {
        val,
        initStmts: new Set(c.initStmts),
        lastInitStmtIdx: c.lastInitStmtIdx,
        readDeps: new Set(c.readDeps),
      });
    }

    // Verify strict post-init read-only & non-escaping invariants in `mod` AND every loaded importing module.
    const invalidateTable = (badName: string): void => {
      const ft = frozenTables.get(badName);
      if (!ft) return;
      frozenTables.delete(badName);
      for (const s of ft.initStmts) consumedInitStmts.delete(s);
      // Cascade invalidation to any other frozen table that depended on `badName` or shared an init statement.
      for (const [otherName, otherFt] of [...frozenTables.entries()]) {
        if (otherFt.readDeps.has(badName) || [...otherFt.initStmts].some((s) => ft.initStmts.has(s))) {
          invalidateTable(otherName);
        }
      }
    };
    for (const [name, ft] of [...frozenTables.entries()]) {
      if (!frozenTables.has(name)) continue;
      if (!isStaticTableReadOnlyInMod(mod, name, ft.initStmts, ft.lastInitStmtIdx)) {
        invalidateTable(name);
        continue;
      }
      const canon = canonName(mod, name);
      let importersOk = true;
      for (const otherMod of loadedModules.values()) {
        if (otherMod === mod) continue;
        for (const localAlias of otherMod.imports.keys()) {
          const res = withModule(otherMod, () => resolveIdentInMod(otherMod, localAlias, otherMod.sf));
          if (res?.kind === "global" && res.canon === canon) {
            if (!isStaticTableReadOnlyInMod(otherMod, localAlias, new Set(), -1)) {
              importersOk = false;
              break;
            }
          }
        }
        if (!importersOk) break;
      }
      if (!importersOk) invalidateTable(name);
    }

    const analysis: ModuleStaticInitAnalysis = { frozenTables, consumedInitStmts };
    moduleStaticInitCache.set(mod, analysis);
    return analysis;
  };

  // Soundness guard: for EVERY module supplying a reachable global binding,
  // reject if it's mutable (reassigned/mutated `let`, any `var`, or module with `eval`),
  // if any linked importing module mutates it, or if any ignored top-level statement
  // in that module references it (e.g. `table.push(...)`).
  const isMutatedInLinkedImporters = (gd: GlobalDeclInfo): boolean => {
    for (const otherMod of loadedModules.values()) {
      if (otherMod === gd.mod) continue;
      for (const [localAlias, imp] of otherMod.imports) {
        if (!otherMod.hasEval && !otherMod.mutatedIds.has(localAlias)) continue;
        const targetMod = loadLinkedModule(otherMod, imp.spec);
        if (!targetMod) continue;
        const exp = resolveModuleExport(targetMod, imp.exportedName, otherMod.sf, new Set());
        if (exp && exp.mod === gd.mod && exp.localName === gd.localName) {
          return true;
        }
      }
    }
    return false;
  };
  const usedLocalGlobalsByMod = new Map<LoadedModule, Set<string>>();
  for (const gd of orderedGlobals) {
    const isFrozenStaticLet =
      gd.isLet &&
      !gd.mod.hasEval &&
      !gd.mod.reassignedIds.has(gd.localName) &&
      analyzeModuleStaticInits(gd.mod).frozenTables.has(gd.localName);
    if ((!isImmutableGlobal(gd) && !isFrozenStaticLet) || isMutatedInLinkedImporters(gd)) {
      withModule(gd.mod, () =>
        fail(
          gd.node,
          `top-level binding '${gd.localName}' in '${gd.mod.filePath}' is mutable ('let'/'var'); only 'const' or unmodified 'let' bindings are supported`,
        ),
      );
    }
    let set = usedLocalGlobalsByMod.get(gd.mod);
    if (!set) {
      set = new Set();
      usedLocalGlobalsByMod.set(gd.mod, set);
    }
    set.add(gd.localName);
  }
  for (const [mod, localNames] of usedLocalGlobalsByMod) {
    if (mod.ignoredTopLevelStmts.length === 0) continue;
    const staticInit = analyzeModuleStaticInits(mod);
    withModule(mod, () => {
      for (const igStmt of mod.ignoredTopLevelStmts) {
        if (staticInit.consumedInitStmts.has(igStmt)) continue;
        for (const ref of collectReferencedIds(igStmt)) {
          if (localNames.has(ref)) {
            fail(
              igStmt,
              `ignored top-level statement references reachable const '${ref}'; cannot prove it is unmodified`,
            );
          }
        }
      }
    });
  }
  const globalDefs: string[] = [];
  const constLeanNames: string[] = [];
  const pointFreeCharCodeSpecs = new Map<string, { leanName: string; type: FunLeanType }>();
  const pointFreeCharCodeActive = new Set<string>();
  specializePointFreeCharCode = (name, at) => {
    const hit = pointFreeCharCodeSpecs.get(name);
    if (hit) return hit;
    if (pointFreeCharCodeActive.has(name)) {
      fail(at, `recursive charCodeAt specialization of '${name}' is not supported`);
    }
    const pf = pointFreeFns.get(name)!;
    const gd = globalDeclMap.get(name);
    pointFreeCharCodeActive.add(name);
    try {
      const target = funType(charCodeType, "Bool") as FunLeanType;
      const specT = withModule(gd?.mod ?? currentMod, () => transExpr(pf.init, new Map(), target));
      if (!sameLeanType(specT.type, target)) {
        fail(at, `could not specialize point-free helper '${name}' for charCodeAt (got ${leanTypeCode(specT.type)})`);
      }
      const leanName = `${pf.leanName}__cc_c`;
      constLeanNames.push(leanName);
      defs.push(`def ${leanName} : ${leanTypeCode(target)} := ${specT.code}`);
      const res = { leanName, type: target };
      pointFreeCharCodeSpecs.set(name, res);
      return res;
    } finally {
      pointFreeCharCodeActive.delete(name);
    }
  };
  for (const gd of orderedGlobals) {
    withModule(gd.mod, () => {
      if (globals.has(gd.name) || pointFreeFns.has(gd.name)) fail(gd.node, `duplicate top-level const '${gd.localName}'`);
      if (gd.mod.fnLikes.has(gd.localName)) fail(gd.node, `'${gd.localName}' is both a function and a top-level const`);
      if (gd.mod.imports.has(gd.localName)) fail(gd.node, `'${gd.localName}' is both imported and a top-level const`);
      const staticInit = analyzeModuleStaticInits(gd.mod);
      const frozenTable = staticInit.frozenTables.get(gd.localName);
      if (frozenTable && (gd.isConst || (gd.isLet && !gd.mod.hasEval && !gd.mod.reassignedIds.has(gd.localName)))) {
        const leanName = `${prefix}${leanIdent(gd.name)}`;
        if (frozenTable.val.kind === "typedArray") {
          const listCode = `[${frozenTable.val.elems.map((n) => (n < 0 ? `(${n})` : `${n}`)).join(", ")}]`;
          const t = listType("Int");
          globals.set(gd.name, { type: t });
          constLeanNames.push(leanName);
          globalDefs.push(`def ${leanName} : ${leanTypeCode(t)} := ${listCode}`);
          return;
        }
        // Statically populated object/Record lookup table.
        const annotated = annotationType(gd.typeNode, `const '${gd.localName}'`, gd.node);
        const funMapAnn = annotated && isFunType(annotated) && (annotated.dom === "String" || annotated.dom === "Int")
          ? annotated
          : undefined;
        const entriesArr = [...frozenTable.val.entries.entries()];
        if (entriesArr.length > 0) {
          const firstValKind = entriesArr[0]![1].kind;
          if (
            (firstValKind === "int" || firstValKind === "string" || firstValKind === "bool") &&
            entriesArr.every(([, v]) => v.kind === firstValKind)
          ) {
            const vt: LeanType = firstValKind === "int" ? "Int" : firstValKind === "string" ? "String" : "Bool";
            const keyType: "Int" | "String" =
              funMapAnn?.dom === "Int" && entriesArr.every(([k]) => /^-?(?:0|[1-9]\d*)$/.test(k))
                ? "Int"
                : "String";
            const wrapOption = Boolean(funMapAnn && isOptionType(funMapAnn.cod));
            const dflt = wrapOption ? "none" : defaultCode(vt);
            if (dflt !== undefined) {
              const kvName = freshVar("objKey", new Map());
              const staticEntries = entriesArr.map(([k, v]) => {
                const keyCode = keyType === "Int" ? (Number(k) < 0 ? `(${Number(k)})` : `${Number(k)}`) : JSON.stringify(k);
                const valCode =
                  v.kind === "int"
                    ? (v.value < 0 ? `(${v.value})` : `${v.value}`)
                    : v.kind === "string"
                    ? JSON.stringify(v.value)
                    : (v.kind === "bool" ? (v.value ? "true" : "false") : "");
                return { rawKey: k, keyCode, valCode };
              });
              let code = dflt;
              for (let i = staticEntries.length - 1; i >= 0; i--) {
                const ent = staticEntries[i]!;
                const vCode = wrapOption ? `(some ${ent.valCode})` : ent.valCode;
                code = `(if (decide (${kvName} = ${ent.keyCode})) then ${vCode} else ${code})`;
              }
              const codType = wrapOption ? optionType(vt) : vt;
              const t = funType(keyType, codType);
              const allValuesProtoFree =
                vt === "String" &&
                entriesArr.every(([, v]) => v.kind === "string" && !OBJECT_PROTO_KEYS.has(v.value));
              globals.set(gd.name, {
                type: t,
                staticMap: {
                  keyType,
                  keyCodes: staticEntries.map((e) => e.keyCode),
                  rawKeys: new Set(staticEntries.map((e) => e.rawKey)),
                  nullProto: frozenTable.val.nullProto,
                  entries: staticEntries.map((e) => ({ keyCode: e.keyCode, valCode: e.valCode })),
                  valType: vt,
                  allValuesProtoFree,
                },
              });
              constLeanNames.push(leanName);
              globalDefs.push(`def ${leanName} : ${leanTypeCode(t)} := (fun (${kvName} : ${keyType}) => ${code})`);
              return;
            }
          }
        }
      }
      let unwrappedReInit: ts.Expression = gd.init;
      while (
        ts.isParenthesizedExpression(unwrappedReInit) ||
        ts.isAsExpression(unwrappedReInit) ||
        ts.isTypeAssertionExpression(unwrappedReInit) ||
        ts.isNonNullExpression(unwrappedReInit)
      ) {
        unwrappedReInit = unwrappedReInit.expression;
      }
      if (ts.isRegularExpressionLiteral(unwrappedReInit) && gd.isConst) {
        const reInfo = parseRegexLiteral(unwrappedReInit);
        let isExported = false;
        for (const target of gd.mod.exports.values()) {
          if (target.kind === "local" && target.localName === gd.localName) {
            isExported = true;
            break;
          }
        }
        if (isExported && (reInfo.hasGlobal || reInfo.hasSticky)) {
          gd.mod.globalDecls.delete(gd.localName);
          gd.mod.skippedDecls.set(
            gd.localName,
            `exported RegExp '${gd.localName}' with '${reInfo.hasSticky ? "y" : "g"}' flag has externally observable mutable lastIndex`,
          );
          return;
        }
        regexGlobals.set(gd.name, reInfo);
        return;
      }
      const newMapGlobal = unwrapNewCtorExpr(gd.init, "Map");
      if (newMapGlobal && isUnshadowedBuiltinCtor("Map", new Map())) {
        if (!gd.isConst) {
          fail(gd.node, `top-level Map '${gd.localName}' must be declared with 'const'`);
        }
        if (!isGlobalCollectionReadOnly(gd.mod, gd.localName, new Set(["get", "has"]), new Set(["size"]))) {
          fail(
            gd.node,
            `top-level Map '${gd.localName}' is exported, mutated, or escapes its module (only private read-only static Maps with .get()/.has()/.size are supported)`,
          );
        }
        if (!isLiteralish(gd.init, gd.mod, new Set(globals.keys()))) {
          fail(gd.node, `top-level static Map '${gd.localName}' must be initialized with literal entries`);
        }
        const mapTypeAnn = gd.typeNode ? extractMapTypeAnnotation(gd.typeNode, gd.mod.typeEnv) : undefined;
        if (gd.typeNode && !mapTypeAnn) {
          fail(gd.typeNode, `top-level static Map '${gd.localName}' type annotation must be Map<K, V> or ReadonlyMap<K, V>`);
        }
        const parsedMap = parseNewMapExpr(newMapGlobal, new Map(), emptyCtx, mapTypeAnn);
        const leanName = `${prefix}${leanIdent(gd.name)}`;
        globalJsMaps.set(gd.name, {
          keyType: parsedMap.keyType,
          valType: parsedMap.valType,
          valUndefOnly: parsedMap.valUndefOnly,
          leanCode: leanName,
        });
        constLeanNames.push(leanName);
        const listTypeCode = `List (${leanTypeCode(parsedMap.keyType)} × ${leanTypeCode(parsedMap.valType)})`;
        globalDefs.push(`def ${leanName} : ${listTypeCode} := ${parsedMap.code}`);
        return;
      }
      const newSetGlobal = unwrapNewCtorExpr(gd.init, "Set");
      if (newSetGlobal && isUnshadowedBuiltinCtor("Set", new Map())) {
        if (!gd.isConst) {
          fail(gd.node, `top-level Set '${gd.localName}' must be declared with 'const'`);
        }
        if (!isGlobalCollectionReadOnly(gd.mod, gd.localName, new Set(["has"]), new Set(["size"]))) {
          fail(
            gd.node,
            `top-level Set '${gd.localName}' is exported, mutated, or escapes its module (only private read-only static Sets with .has()/.size are supported)`,
          );
        }
      }
      const annotated = annotationType(gd.typeNode, `const '${gd.localName}'`, gd.node);
      if (!isLiteralish(gd.init, gd.mod, new Set(globals.keys()), gd.isConst)) {
        let unwrappedInit: ts.Expression = gd.init;
        while (
          ts.isParenthesizedExpression(unwrappedInit) ||
          ts.isAsExpression(unwrappedInit) ||
          ts.isTypeAssertionExpression(unwrappedInit) ||
          ts.isNonNullExpression(unwrappedInit)
        ) {
          unwrappedInit = unwrappedInit.expression;
        }
        const unwrappedRes = ts.isIdentifier(unwrappedInit)
          ? resolveIdentInMod(gd.mod, unwrappedInit.text, unwrappedInit)
          : undefined;
        if (ts.isCallExpression(unwrappedInit) || (unwrappedRes?.kind === "global" && pointFreeFns.has(unwrappedRes.canon))) {
          const initRaw = transExpr(gd.init, new Map(), annotated);
          const initT = annotated ? coerceExpr(initRaw, annotated, gd.node, `const '${gd.localName}'`) : initRaw;
          const t = annotated ?? initT.type;
          if (isFunType(t)) {
            const leanName = `${prefix}${leanIdent(gd.name)}`;
            pointFreeFns.set(gd.name, { name: gd.name, leanName, init: gd.init, type: t, node: gd.node });
            constLeanNames.push(leanName);
            globalDefs.push(`def ${leanName} : ${leanTypeCode(t)} := ${initT.code}`);
            return;
          }
        }
        fail(gd.node, `top-level const '${gd.localName}' must be a literal table (literal arrays/records/strings/numbers, optionally referencing earlier consts) or a pure point-free function expression`);
      }
      const tableAnnotated = annotated && gd.isConst ? mapOpaqueRegExpToStateless(annotated) : annotated;
      const prevAbs = currentAbstracts;
      const prevInConstTable = inConstTableInit;
      const localGlobalAbstracts = new Map<string, ParamMeta>();
      currentAbstracts = localGlobalAbstracts;
      inConstTableInit = gd.isConst;
      let initRaw: TypedExpr;
      let initT: TypedExpr;
      try {
        initRaw = transExpr(gd.init, new Map(), tableAnnotated);
        initT = tableAnnotated ? coerceExpr(initRaw, tableAnnotated, gd.node, `const '${gd.localName}'`) : initRaw;
      } finally {
        currentAbstracts = prevAbs;
        inConstTableInit = prevInConstTable;
      }
      const t = tableAnnotated ?? initT.type;
      if (isFunType(t) && !initRaw.staticMap) {
        fail(gd.node, `top-level const '${gd.localName}' cannot hold a function`);
      }
      const constIntTree = gd.isConst ? evalConstIntTree(gd.init, gd.mod) : undefined;
      const globalAbstracts = [...localGlobalAbstracts.values()].sort((a, b) => a.leanName.localeCompare(b.leanName));
      globals.set(gd.name, {
        type: t,
        staticMap: initRaw.staticMap,
        staticRecord: initRaw.staticRecord,
        ...(globalAbstracts.length ? { abstractParams: globalAbstracts } : {}),
        ...(constIntTree !== undefined ? { constIntTree } : {}),
      });
      if (t === "String" && (isProtoFreeStringType(gd.typeNode) || isProtoFreeStringExpr(gd.init, protoFreeGlobals))) {
        protoFreeGlobals.add(gd.name);
      }
      const leanName = `${prefix}${leanIdent(gd.name)}`;
      constLeanNames.push(leanName);
      const absBinders = globalAbstracts.map((p) => `(${p.leanName} : ${leanTypeCode(p.type)})`).join(" ");
      globalDefs.push(
        absBinders
          ? `def ${leanName} ${absBinders} : ${leanTypeCode(t)} := ${initT.code}`
          : `def ${leanName} : ${leanTypeCode(t)} := ${initT.code}`,
      );
    });
  }

  // ---- translate functions in callee-first order ---------------------------
  const functions: FnMeta[] = [];
  const defs: string[] = [];
  const charCodeSpecs = new Map<string, { leanName: string; params: ParamMeta[]; returnType: LeanType; abstractParams?: ParamMeta[] }>();
  const charCodeSpecActive = new Set<string>();
  const genericSpecs = new Map<string, { leanName: string; params: ParamMeta[]; returnType: LeanType; abstractParams: ParamMeta[] }>();
  const genericSpecActive = new Set<string>();

  const emitFnDef = (
    name: string,
    ccMask?: boolean[],
    leanNameOverride?: string,
    at?: ts.Node,
    tpBindingsOverride?: Map<string, LeanType>,
    sigOverride?: Sig,
  ): { leanName: string; params: ParamMeta[]; returnType: LeanType; abstractParams: ParamMeta[] } => {
    const fn = fnLikes.get(name)!;
    if (!sigOverride && sigErrors.has(name)) {
      throw sigErrors.get(name)!;
    }
    const sig = sigOverride ?? sigs.get(name)!;
    const tpBindings = tpBindingsOverride ?? (name === entryName ? entryTypeParams : new Map<string, LeanType>());
    const prevAbstracts = currentAbstracts;
    const prevWorldUsedRef = currentWorldUsedRef;
    const prevDtsCalls = currentDtsNonPrimCalls;
    const prevDtsRetNonPrims = currentDtsReturnedNonPrims;
    const prevAllDtsCalls = currentAllDtsCallNodes;
    const prevPureReads = currentPureNonPrimReads;
    const localAbstracts = new Map<string, ParamMeta>();
    const localWorldUsedRef = { used: false };
    const localDtsNonPrimCalls: { callNode: ts.Node; argType: LeanType }[] = [];
    const localDtsReturnedNonPrims: { callNode: ts.Node; retType: LeanType }[] = [];
    const localAllDtsCallNodes: ts.Node[] = [];
    const localPureNonPrimReads: { readNode: ts.Node; recvType: LeanType }[] = [];
    currentAbstracts = localAbstracts;
    currentWorldUsedRef = localWorldUsedRef;
    currentDtsNonPrimCalls = localDtsNonPrimCalls;
    currentDtsReturnedNonPrims = localDtsReturnedNonPrims;
    currentAllDtsCallNodes = localAllDtsCallNodes;
    currentPureNonPrimReads = localPureNonPrimReads;
    try {
      if (!sigOverride && deferredImportErrors.has(name)) {
        throw deferredImportErrors.get(name)!;
      }
      return withModule(fn.mod, () =>
        withTypeParams(tpBindings, () => {
          const params: ParamMeta[] = ccMask
            ? sig.params.map((p, i) => (ccMask[i] ? { ...p, type: charCodeType } : p))
            : [...sig.params];
          const env = new Map<string, LeanType>();
          const destructWrappers: ((inner: string) => string)[] = [];
          const destrUndefOnly = new Set<string>();
          const destrNullOnly = new Set<string>();
          for (let pi = 0; pi < sig.paramNodes.length; pi++) {
            const p = params[pi]!;
            const pNode = sig.paramNodes[pi]!;
            const dfltInit = sig.defaultInits[pi];
            if (ts.isIdentifier(pNode.name)) {
              if (dfltInit && isOptionType(p.type)) {
                const innerT = p.type.elem;
                const dfltExpr = transExpr(dfltInit, env, innerT);
                if (
                  isExceptType(dfltExpr.type) ||
                  isWorldValType(dfltExpr.type) ||
                  isWorldExceptType(dfltExpr.type) ||
                  isAsyncType(dfltExpr.type)
                ) {
                  fail(dfltInit, `default value of '${p.tsName}' must be a pure non-throwing expression`);
                }
                const coerced = coerceExpr(dfltExpr, innerT, dfltInit, `default value of '${p.tsName}'`);
                env.set(p.tsName, innerT);
                destructWrappers.push((inner) => `(let ${p.leanName} : ${leanTypeCode(innerT)} := (Option.getD ${p.leanName} ${coerced.code}); ${inner})`);
              } else if (dfltInit && isNullishType(p.type)) {
                const innerT = p.type.elem;
                const dfltExpr = transExpr(dfltInit, env, innerT);
                if (
                  isExceptType(dfltExpr.type) ||
                  isWorldValType(dfltExpr.type) ||
                  isWorldExceptType(dfltExpr.type) ||
                  isAsyncType(dfltExpr.type)
                ) {
                  fail(dfltInit, `default value of '${p.tsName}' must be a pure non-throwing expression`);
                }
                const coerced = coerceExpr(dfltExpr, innerT, dfltInit, `default value of '${p.tsName}'`);
                const v = freshVar("defV", env);
                const optT = optionType(innerT);
                env.set(p.tsName, optT);
                destrNullOnly.add(p.tsName);
                destructWrappers.push((inner) => `(let ${p.leanName} : ${leanTypeCode(optT)} := (match ${p.leanName} with | TsNullish.val ${v} => some ${v} | TsNullish.nullVal => none | TsNullish.undefVal => some ${coerced.code}); ${inner})`);
              } else {
                env.set(p.tsName, p.type);
              }
            } else if (dfltInit && isOptionType(p.type) && isRecordType(p.type.elem)) {
              const innerRec = p.type.elem;
              const dfltExpr = transExpr(dfltInit, env, innerRec);
              const unwrapped = `${p.leanName}_unwrapped`;
              const patWrap = preparePattern(pNode.name, unwrapped, innerRec, env, pNode, emptyCtx, undefined, destrUndefOnly, destrNullOnly);
              destructWrappers.push((inner) => `(let ${unwrapped} : ${leanTypeCode(innerRec)} := (Option.getD ${p.leanName} ${dfltExpr.code}); ${patWrap(inner)})`);
            } else {
              destructWrappers.push(preparePattern(pNode.name, p.leanName, p.type, env, pNode, emptyCtx, undefined, destrUndefOnly, destrNullOnly));
            }
          }
          const canUseWorldState = !sig.isVoidEffect && !fn.isAsync && !ccMask && !tryFns.has(name);
          if (sig.isVoidEffect || canUseWorldState) {
            env.set(WORLD_VAR, WORLD_TYPE);
          }
          const plainFnParams = new Set<string>();
          for (const pNode of sig.paramNodes) {
            collectBindingNames(pNode.name, plainFnParams);
          }
          const reassignedParams = collectReassignedParams(fn.body, plainFnParams);
          const fnUndefOnly = new Set(sig.undefOnlyParams);
          const fnNullOnly = new Set(sig.nullOnlyParams);
          for (const v of destrUndefOnly) if (!reassignedParams.has(v)) fnUndefOnly.add(v);
          for (const v of destrNullOnly) if (!reassignedParams.has(v)) fnNullOnly.add(v);
          const fnCtx: StmtCtx = {
            mutVars: reassignedParams,
            mutArrays: new Set(),
            unaliasedArrays: new Set(),
            inAsync: fn.isAsync,
            inVoidEffect: sig.isVoidEffect,
            canUseWorldState,
            inExcept: sig.inExcept,
            expectedReturn: sig.annotatedReturn,
            ...(fn.returnTypeNode ? { expectedReturnNode: { node: fn.returnTypeNode, env: fn.mod.typeEnv } } : {}),
            protoFreeStrings: new Set([...protoFreeGlobals, ...sig.protoFreeStringParams]),
            closedStringSets: new Map(sig.closedStringParams),
            undefOnlyVars: fnUndefOnly,
            nullOnlyVars: fnNullOnly,
            returnUndefOnly: sig.returnUndefOnly,
          };
          let body = ts.isBlock(fn.body)
            ? transStmts(fn.body.statements, env, fnCtx)
            : (() => {
              const expInner = fn.isAsync && sig.annotatedReturn && isAsyncType(sig.annotatedReturn)
                ? sig.annotatedReturn.elem
                : sig.inExcept && sig.annotatedReturn && isExceptType(sig.annotatedReturn)
                ? sig.annotatedReturn.elem
                : sig.annotatedReturn;
              const e = transExpr(fn.body, env, expInner, fnCtx);
              const eInner = isWorldExceptType(e.type)
                ? (e.type.snd as ExceptLeanType).elem
                : isWorldValType(e.type)
                ? e.type.snd
                : isExceptType(e.type)
                ? e.type.elem
                : e.type;
              recordPureNonPrimRead(fn.body, eInner);
              if (sig.isVoidEffect && isWorldTransformer(e.type)) {
                return { code: `(${e.code} ${WORLD_VAR})`, type: WORLD_TYPE };
              }
              if (sig.inExcept) {
                return sig.annotatedReturn ? coerceExpr(e, sig.annotatedReturn, at ?? fn.node, `return of '${name}'`) : liftToExceptExpr(e);
              }
              if (!fn.isAsync) return sig.annotatedReturn ? coerceExpr(e, sig.annotatedReturn, at ?? fn.node, `return of '${name}'`) : e;
              if (isAsyncType(e.type)) return { code: `(tsWrapPromise ${e.code})`, type: e.type };
              return { code: `(TsAsync.ok ${e.code})`, type: asyncType(e.type) };
            })();
          const usedWorld = localWorldUsedRef.used || isWorldValType(body.type);
          if (usedWorld) {
            body = sig.inExcept ? liftToWorldExcept(body) : liftToWorldVal(body);
          }
          // Soundness guard: verify no pure read of a potentially-aliased non-primitive executes after
          // (a) an external `.d.ts` call that received an overlapping non-primitive argument, or
          // (b) any subsequent external call after a `.d.ts` call returned an overlapping non-primitive
          //     (which may alias mutable external library state).
          if (localDtsNonPrimCalls.length > 0 && localPureNonPrimReads.length > 0) {
            for (const call of localDtsNonPrimCalls) {
              for (const rd of localPureNonPrimReads) {
                if (typesMayAlias(call.argType, rd.recvType) && readCanExecuteAfterCall(fn.body, call.callNode, rd.readNode)) {
                  fail(
                    rd.readNode,
                    `pure read of non-primitive ${leanTypeCode(rd.recvType)} may execute after external .d.ts call taking potentially-aliased ${leanTypeCode(call.argType)} (unsafe against in-place mutation)`,
                  );
                }
              }
            }
          }
          if (localDtsReturnedNonPrims.length > 0 && localAllDtsCallNodes.length > 0 && localPureNonPrimReads.length > 0) {
            for (const ret of localDtsReturnedNonPrims) {
              for (const laterCall of localAllDtsCallNodes) {
                if (!readCanExecuteAfterCall(fn.body, ret.callNode, laterCall)) continue;
                for (const rd of localPureNonPrimReads) {
                  if (typesMayAlias(ret.retType, rd.recvType) && readCanExecuteAfterCall(fn.body, laterCall, rd.readNode)) {
                    fail(
                      rd.readNode,
                      `pure read of non-primitive ${leanTypeCode(rd.recvType)} may execute after subsequent external call following .d.ts return of potentially-aliased ${leanTypeCode(ret.retType)} (unsafe against shared library state mutation)`,
                    );
                  }
                }
              }
            }
          }
          const bodyUnwrappedType = isWorldValType(body.type) ? body.type.snd : body.type;
          if (isNullishLitType(bodyUnwrappedType) || (isExceptType(bodyUnwrappedType) && isNullishLitType(bodyUnwrappedType.elem))) {
            fail(at ?? fn.node, "'null'/'undefined' requires an expected nullable type (e.g. ': number | null')");
          }
          if (sig.annotatedReturn && !sameLeanType(sig.annotatedReturn, bodyUnwrappedType)) {
            if (isExceptType(bodyUnwrappedType) && isNeverType(bodyUnwrappedType.elem) && isExceptType(sig.annotatedReturn)) {
              body.type = usedWorld ? worldValType(sig.annotatedReturn) : sig.annotatedReturn;
            } else {
              fail(at ?? fn.node, `'${name}' is annotated to return ${leanTypeCode(sig.annotatedReturn)} but its body returns ${leanTypeCode(bodyUnwrappedType)}`);
            }
          }
          const isFiniteMapReturn =
            isFunType(bodyUnwrappedType) &&
            (bodyUnwrappedType.dom === "String" || bodyUnwrappedType.dom === "Int") &&
            isOptionType(bodyUnwrappedType.cod) &&
            !(fn.returnTypeNode && ts.isFunctionTypeNode(fn.returnTypeNode));
          if (!ccMask && !sigOverride && name === entryName && isFunType(bodyUnwrappedType) && !isFiniteMapReturn) {
            fail(fn.node, `'${name}' returns a function (partial application); entry functions returning functions are not supported`);
          }
          if (!ccMask && !sigOverride && name === entryName && typeContainsStatelessRegex(bodyUnwrappedType)) {
            fail(fn.node, `'${name}' returns a table-bound RegExp value; returning RegExp values from entry functions is not supported because callers can observe RegExp identity or mutate lastIndex`);
          }
          let bodyCode = body.code;
          for (let i = destructWrappers.length - 1; i >= 0; i--) {
            bodyCode = destructWrappers[i]!(bodyCode);
          }
          if (usedWorld) {
            params.push({ tsName: WORLD_VAR, leanName: WORLD_VAR, type: WORLD_TYPE });
          }
          const returnType = usedWorld
            ? worldValType(sig.annotatedReturn ?? bodyUnwrappedType)
            : (sig.annotatedReturn ?? body.type);
          const abstractParams = [...localAbstracts.values()].sort((a, b) => a.leanName.localeCompare(b.leanName));
          if (!ccMask && !sigOverride) {
            sig.params = params;
            sig.returnType = returnType;
            sig.abstractParams = abstractParams;
            if (usedWorld) sig.usesWorldState = true;
            if (localDtsNonPrimCalls.length > 0) sig.dtsMutatedTypes = localDtsNonPrimCalls.map((c) => c.argType);
            if (localDtsReturnedNonPrims.length > 0) sig.dtsReturnedNonPrimTypes = localDtsReturnedNonPrims.map((r) => r.retType);
            if (localAllDtsCallNodes.length > 0) sig.hasAnyDtsCall = true;
            if (localPureNonPrimReads.length > 0) sig.pureReadTypes = localPureNonPrimReads.map((r) => r.recvType);
          }
          const leanName = leanNameOverride ?? `${prefix}${leanIdent(name)}`;
          const allBinders = [...abstractParams, ...params];
          const paramsCode = allBinders.map((p) => `(${p.leanName} : ${leanTypeCode(p.type)})`).join(" ");
          defs.push(paramsCode ? `def ${leanName} ${paramsCode} : ${leanTypeCode(returnType)} := ${bodyCode}` : `def ${leanName} : ${leanTypeCode(returnType)} := ${bodyCode}`);
          functions.push({
            tsName: name,
            leanName,
            ...(abstractParams.length ? { abstractParams } : {}),
            params,
            returnType,
          });
          return { leanName, params, returnType, abstractParams };
        }),
      );
    } catch (err) {
      // Sound fallback: when an imported local TS helper with explicit Lean-mappable
      // parameter & return types fails body translation (e.g. uses node:crypto), abstract
      // it as a content-hashed, TsWorld-threaded uninterpreted function (zero custom axioms).
      const bodyDirectlyMutatesParam = (targetFn: FnLike): boolean => {
        const paramNames = new Set<string>();
        for (const p of targetFn.params) collectBindingNames(p.name, paramNames);
        if (paramNames.size === 0) return false;
        const rootIdentOf = (e: ts.Expression): string | undefined => {
          let cur = e;
          while (ts.isParenthesizedExpression(cur) || ts.isNonNullExpression(cur) || ts.isAsExpression(cur)) {
            cur = cur.expression;
          }
          while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur)) {
            cur = cur.expression;
            while (ts.isParenthesizedExpression(cur) || ts.isNonNullExpression(cur) || ts.isAsExpression(cur)) {
              cur = cur.expression;
            }
          }
          return ts.isIdentifier(cur) ? cur.text : undefined;
        };
        const MUTATOR_METHODS = new Set([
          "push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin",
          "set", "delete", "clear", "add",
        ]);
        const OBJ_MUTATORS = new Set(["assign", "defineProperty", "defineProperties", "setPrototypeOf"]);
        let mutates = false;
        const scan = (n: ts.Node): void => {
          if (mutates) return;
          if (
            ts.isBinaryExpression(n) &&
            n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
            n.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
            (ts.isPropertyAccessExpression(n.left) || ts.isElementAccessExpression(n.left))
          ) {
            const root = rootIdentOf(n.left);
            if (root && paramNames.has(root)) { mutates = true; return; }
          } else if (
            (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) &&
            (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) &&
            (ts.isPropertyAccessExpression(n.operand) || ts.isElementAccessExpression(n.operand))
          ) {
            const root = rootIdentOf(n.operand);
            if (root && paramNames.has(root)) { mutates = true; return; }
          } else if (
            ts.isDeleteExpression(n) &&
            (ts.isPropertyAccessExpression(n.expression) || ts.isElementAccessExpression(n.expression))
          ) {
            const root = rootIdentOf(n.expression);
            if (root && paramNames.has(root)) { mutates = true; return; }
          } else if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
            const m = n.expression.name.text;
            if (MUTATOR_METHODS.has(m)) {
              const root = rootIdentOf(n.expression.expression);
              if (root && paramNames.has(root)) { mutates = true; return; }
            }
            if (
              ts.isIdentifier(n.expression.expression) &&
              n.expression.expression.text === "Object" &&
              OBJ_MUTATORS.has(m) &&
              n.arguments.length >= 1
            ) {
              const root = rootIdentOf(n.arguments[0]!);
              if (root && paramNames.has(root)) { mutates = true; return; }
            }
          }
          ts.forEachChild(n, scan);
        };
        scan(targetFn.body);
        return mutates;
      };
      if (
        err instanceof TranslateError &&
        !ccMask &&
        !sigOverride &&
        name !== entryName &&
        fn.mod !== rootMod &&
        !fn.isAsync &&
        !fn.typeParameters?.length &&
        !useExceptions &&
        !sig.isVoidEffect &&
        sig.annotatedReturn !== undefined &&
        !isFunType(sig.annotatedReturn) &&
        !isWorldValType(sig.annotatedReturn) &&
        !bodyDirectlyMutatesParam(fn)
      ) {
        const hash = computeImportedHelperHash(fn);
        if (hash) {
          const absName = leanIdent(`__reproof_impfn_${fn.localName}_${hash}`);
          const absType = funTypeOfSig(
            [WORLD_TYPE, ...sig.params.map((p) => p.type)],
            worldValType(sig.annotatedReturn),
          );
          const absParam: ParamMeta = { tsName: absName, leanName: absName, type: absType };
          sig.abstractWorldFn = absName;
          sig.usesWorldState = true;
          sig.returnType = worldValType(sig.annotatedReturn);
          sig.abstractParams = [absParam];
          return {
            leanName: absName,
            params: sig.params,
            returnType: sig.returnType,
            abstractParams: [absParam],
          };
        }
      }
      throw err;
    } finally {
      currentAbstracts = prevAbstracts;
      currentWorldUsedRef = prevWorldUsedRef;
      currentDtsNonPrimCalls = prevDtsCalls;
      currentDtsReturnedNonPrims = prevDtsRetNonPrims;
      currentAllDtsCallNodes = prevAllDtsCalls;
      currentPureNonPrimReads = prevPureReads;
    }
  };

  specializeCharCodeHelper = (name, ccMask, at) => {
    const maskStr = ccMask.map((f) => (f ? "c" : "i")).join("");
    const key = `${name}#${maskStr}`;
    const hit = charCodeSpecs.get(key);
    if (hit) return hit;
    if (charCodeSpecActive.has(key)) {
      fail(at, `recursive charCodeAt specialization of '${name}' is not supported`);
    }
    charCodeSpecActive.add(key);
    try {
      const leanName = `${prefix}${leanIdent(name)}__cc_${maskStr}`;
      const spec = emitFnDef(name, ccMask, leanName, at);
      charCodeSpecs.set(key, spec);
      return spec;
    } finally {
      charCodeSpecActive.delete(key);
    }
  };

  specializeGenericHelper = (canon, tpBindings, at) => {
    const fn = fnLikes.get(canon)!;
    const tps = fn.typeParameters ?? [];
    const typeKeyPart = tps
      .map((tp) => typeKey(tpBindings.get(tp.name.text)!).replace(/[^A-Za-z0-9_]/g, "_"))
      .join("__");
    const key = `${canon}#${typeKeyPart}`;
    const hit = genericSpecs.get(key);
    if (hit) return hit;
    if (genericSpecActive.has(key)) {
      fail(at, `recursive generic specialization of '${fn.localName}' is not supported`);
    }
    genericSpecActive.add(key);
    try {
      const leanName = `${prefix}${leanIdent(`${canon}__spec_${typeKeyPart}`)}`;
      const specSig = buildFnSig(canon, fn, tpBindings);
      const spec = emitFnDef(canon, undefined, leanName, at, tpBindings, specSig);
      genericSpecs.set(key, spec);
      return spec;
    } finally {
      genericSpecActive.delete(key);
    }
  };

  for (const name of order) {
    const fn = fnLikes.get(name)!;
    if (name !== entryName && fn.mod !== rootMod) {
      try {
        emitFnDef(name);
      } catch (e) {
        if (e instanceof TranslateError) {
          failedCalleeErrors.set(name, e);
          continue;
        }
        throw e;
      }
    } else {
      emitFnDef(name);
    }
  }

  return {
    prefix,
    functions,
    consts: constLeanNames,
    entry: functions.find((f) => f.tsName === entryName)!,
    defsCode: [...globalDefs, ...defs].join("\n\n"),
  };
}

export function listTopLevelFunctions(sourceText: string, fileName: string): string[] {
  const sf = ts.createSourceFile(fileName, sourceText, ts.ScriptTarget.Latest, true);
  const names: string[] = [];
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name) names.push(stmt.name.text);
    else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name)) names.push(decl.name.text);
      }
    }
  }
  return names;
}

function register(
  map: Map<string, FnLike>,
  localName: string,
  canonName: string,
  mod: LoadedModule,
  params: readonly ts.ParameterDeclaration[],
  typeParameters: readonly ts.TypeParameterDeclaration[] | undefined,
  body: ts.Block | ts.Expression,
  returnTypeNode: ts.TypeNode | undefined,
  isAsync: boolean,
  node: ts.Node,
  fail: (node: ts.Node, msg: string) => never,
): void {
  if (map.has(localName)) fail(node, `duplicate function '${localName}'`);
  map.set(localName, { name: canonName, localName, mod, params, typeParameters, body, returnTypeNode, isAsync, node });
}
