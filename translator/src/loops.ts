import ts from "typescript";

export type LoopDir = "up" | "down";

export interface BoundCondInfo {
  /** Counter variable identifier (e.g. `i`). */
  idxName: string;
  /** Loop-invariant bound expression (e.g. `end`, `xs.length`). */
  endNode: ts.Expression;
  /** `"up"` for `<` / `<=`, `"down"` for `>` / `>=`. */
  dir: LoopDir;
  /** `true` for `<=` / `>=`, `false` for `<` / `>`. */
  inclusive: boolean;
  /** Additional `&&`-conjoined guard predicates evaluated in order. */
  extraConds: ts.Expression[];
}

export interface StepExprInfo {
  idxName: string;
  dir: LoopDir;
  step: number;
}

export interface CounterFlowOk {
  ok: true;
  /** Minimum progress toward bound across all continuing (`continue`/fallthrough) paths (`Infinity` if all paths break/return). */
  minContinue: number;
  /** Maximum progress toward bound across all continuing paths (`-Infinity` if all paths break/return). */
  maxContinue: number;
  /** Whether the counter is mutated anywhere inside the loop body. */
  mutatedInBody: boolean;
  /** True when the body ends with a single unit step (`i++`/`i--`) in `dir`, does not mutate `i` earlier, and has no earlier `continue`. */
  isTrailingUnitStep: boolean;
}

export type CounterFlowResult = CounterFlowOk | { ok: false; reason: string };

export interface AnalyzedDeclForLoop {
  ok: true;
  kind: "decl";
  decls: readonly ts.VariableDeclaration[];
  idxName: string;
  startNode: ts.Expression;
  bound: BoundCondInfo;
  dir: LoopDir;
  bodyStmts: ts.Statement[];
}

export interface AnalyzedPriorForLoop {
  ok: true;
  kind: "prior";
  idxName: string;
  bound: BoundCondInfo;
  dir: LoopDir;
  headerStep: 0 | 1;
  flow: CounterFlowOk;
  bodyStmts: ts.Statement[];
}

export type AnalyzedForLoop = AnalyzedDeclForLoop | AnalyzedPriorForLoop | { ok: false; reason: string };

export interface AnalyzedWhileLoop {
  ok: true;
  idxName: string;
  bound: BoundCondInfo;
  dir: LoopDir;
  flow: CounterFlowOk;
  bodyStmts: ts.Statement[];
}

export type AnalyzedWhileResult = AnalyzedWhileLoop | { ok: false; reason: string };

const ANY_ASSIGN_OPS = new Set<ts.SyntaxKind>([
  ts.SyntaxKind.EqualsToken,
  ts.SyntaxKind.PlusEqualsToken,
  ts.SyntaxKind.MinusEqualsToken,
  ts.SyntaxKind.AsteriskEqualsToken,
  ts.SyntaxKind.SlashEqualsToken,
  ts.SyntaxKind.PercentEqualsToken,
  ts.SyntaxKind.AsteriskAsteriskEqualsToken,
  ts.SyntaxKind.LessThanLessThanEqualsToken,
  ts.SyntaxKind.GreaterThanGreaterThanEqualsToken,
  ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken,
  ts.SyntaxKind.AmpersandEqualsToken,
  ts.SyntaxKind.BarEqualsToken,
  ts.SyntaxKind.CaretEqualsToken,
  ts.SyntaxKind.BarBarEqualsToken,
  ts.SyntaxKind.AmpersandAmpersandEqualsToken,
  ts.SyntaxKind.QuestionQuestionEqualsToken,
]);

const MUTATING_METHODS = new Set([
  "push",
  "pop",
  "shift",
  "unshift",
  "splice",
  "sort",
  "reverse",
  "fill",
  "copyWithin",
  "set",
  "delete",
  "add",
  "clear",
]);

export function branchStmts(s: ts.Statement): ts.Statement[] {
  return ts.isBlock(s) ? [...s.statements] : [s];
}

export function unwrapParens(e: ts.Expression): ts.Expression {
  let cur = e;
  while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
  return cur;
}

export function literalIntValue(e: ts.Expression): number | undefined {
  const cur = unwrapParens(e);
  if (ts.isNumericLiteral(cur)) {
    const n = Number(cur.text);
    return Number.isSafeInteger(n) ? n : undefined;
  }
  if (ts.isPrefixUnaryExpression(cur) && cur.operator === ts.SyntaxKind.MinusToken) {
    const inner = literalIntValue(cur.operand);
    return inner !== undefined ? -inner : undefined;
  }
  if (ts.isPrefixUnaryExpression(cur) && cur.operator === ts.SyntaxKind.PlusToken) {
    return literalIntValue(cur.operand);
  }
  return undefined;
}

export function collectBindingNames(name: ts.BindingName, out: Set<string>): void {
  if (ts.isIdentifier(name)) {
    out.add(name.text);
  } else if (ts.isObjectBindingPattern(name) || ts.isArrayBindingPattern(name)) {
    for (const el of name.elements) {
      if (ts.isBindingElement(el)) collectBindingNames(el.name, out);
    }
  }
}

function rootIdentifier(expr: ts.Expression): string | undefined {
  let cur = unwrapParens(expr);
  while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur) || ts.isNonNullExpression(cur)) {
    cur = unwrapParens(cur.expression);
  }
  return ts.isIdentifier(cur) ? cur.text : undefined;
}

/** True if `node` references any identifier in `names` (ignoring property names `obj.prop`). */
export function exprReferencesAny(node: ts.Node, names: ReadonlySet<string>): boolean {
  if (names.size === 0) return false;
  let found = false;
  const walk = (n: ts.Node): void => {
    if (found) return;
    if (
      ts.isIdentifier(n) &&
      names.has(n.text) &&
      !(n.parent && ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)
    ) {
      found = true;
      return;
    }
    n.forEachChild(walk);
  };
  walk(node);
  return found;
}

/** True if any statement in `stmts` references any identifier in `names` (respecting local shadowing). */
export function stmtsReferenceIdent(stmts: readonly ts.Statement[], name: string): boolean {
  let found = false;
  const walkExpr = (n: ts.Node, shadowed: ReadonlySet<string>): void => {
    if (found) return;
    if (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) {
      const fnShadow = new Set(shadowed);
      for (const p of n.parameters) collectBindingNames(p.name, fnShadow);
      if (n.body) {
        if (ts.isBlock(n.body)) walkList(n.body.statements, fnShadow);
        else walkExpr(n.body, fnShadow);
      }
      return;
    }
    if (
      ts.isIdentifier(n) &&
      n.text === name &&
      !shadowed.has(name) &&
      !(n.parent && ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)
    ) {
      found = true;
      return;
    }
    n.forEachChild((c) => walkExpr(c, shadowed));
  };
  const walkList = (list: readonly ts.Statement[], outerShadow: ReadonlySet<string>): void => {
    const sh = new Set(outerShadow);
    for (const s of list) {
      if (found) return;
      if (ts.isVariableStatement(s)) {
        for (const d of s.declarationList.declarations) {
          if (d.initializer) walkExpr(d.initializer, sh);
          collectBindingNames(d.name, sh);
        }
      } else if (ts.isBlock(s)) {
        walkList(s.statements, sh);
      } else if (ts.isForStatement(s)) {
        const sub = new Set(sh);
        if (s.initializer) {
          if (ts.isVariableDeclarationList(s.initializer)) {
            for (const d of s.initializer.declarations) {
              if (d.initializer) walkExpr(d.initializer, sub);
              collectBindingNames(d.name, sub);
            }
          } else {
            walkExpr(s.initializer, sub);
          }
        }
        if (s.condition) walkExpr(s.condition, sub);
        if (s.incrementor) walkExpr(s.incrementor, sub);
        walkList(branchStmts(s.statement), sub);
      } else if (ts.isForOfStatement(s) || ts.isForInStatement(s)) {
        walkExpr(s.expression, sh);
        const sub = new Set(sh);
        if (ts.isVariableDeclarationList(s.initializer)) {
          for (const d of s.initializer.declarations) collectBindingNames(d.name, sub);
        } else {
          walkExpr(s.initializer, sub);
        }
        walkList(branchStmts(s.statement), sub);
      } else if (ts.isTryStatement(s)) {
        walkList(s.tryBlock.statements, sh);
        if (s.catchClause) {
          const csh = new Set(sh);
          if (s.catchClause.variableDeclaration) collectBindingNames(s.catchClause.variableDeclaration.name, csh);
          walkList(s.catchClause.block.statements, csh);
        }
        if (s.finallyBlock) walkList(s.finallyBlock.statements, sh);
      } else if (ts.isIfStatement(s)) {
        walkExpr(s.expression, sh);
        walkList(branchStmts(s.thenStatement), sh);
        if (s.elseStatement) walkList(branchStmts(s.elseStatement), sh);
      } else if (ts.isWhileStatement(s) || ts.isDoStatement(s)) {
        walkExpr(s.expression, sh);
        walkList(branchStmts(s.statement), sh);
      } else {
        walkExpr(s, sh);
      }
    }
  };
  walkList(stmts, new Set());
  return found;
}

/** True if `expr` contains any assignment, `++`/`--`, or mutating method call (without crossing nested functions). */
export function exprHasAnyMutation(expr: ts.Node): boolean {
  let found = false;
  const walk = (n: ts.Node): void => {
    if (found) return;
    if (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return;
    if (ts.isBinaryExpression(n) && ANY_ASSIGN_OPS.has(n.operatorToken.kind)) {
      found = true;
      return;
    }
    if (
      (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) &&
      (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      found = true;
      return;
    }
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      MUTATING_METHODS.has(n.expression.name.text)
    ) {
      found = true;
      return;
    }
    n.forEachChild(walk);
  };
  walk(expr);
  return found;
}

/** True if `node` mutates `name` anywhere inside (without crossing nested functions). */
function nodeMutatesIdent(node: ts.Node, name: string): boolean {
  let found = false;
  const walk = (n: ts.Node): void => {
    if (found) return;
    if (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return;
    if (ts.isBinaryExpression(n) && ANY_ASSIGN_OPS.has(n.operatorToken.kind)) {
      if (rootIdentifier(n.left) === name) {
        found = true;
        return;
      }
    }
    if (
      (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) &&
      (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      if (rootIdentifier(n.operand) === name) {
        found = true;
        return;
      }
    }
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      MUTATING_METHODS.has(n.expression.name.text) &&
      rootIdentifier(n.expression.expression) === name
    ) {
      found = true;
      return;
    }
    n.forEachChild(walk);
  };
  walk(node);
  return found;
}

/** Collect all outer (non-shadowed) variables mutated anywhere in `stmts` (not crossing nested functions). */
export function collectMutatedVarsInStmts(
  stmts: readonly ts.Statement[],
  initialShadowed: ReadonlySet<string> = new Set(),
): Set<string> {
  const mutated = new Set<string>();
  const walkExpr = (n: ts.Node, sh: ReadonlySet<string>): void => {
    if (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return;
    if (ts.isBinaryExpression(n) && ANY_ASSIGN_OPS.has(n.operatorToken.kind)) {
      const r = rootIdentifier(n.left);
      if (r && !sh.has(r)) mutated.add(r);
    } else if (
      (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) &&
      (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      const r = rootIdentifier(n.operand);
      if (r && !sh.has(r)) mutated.add(r);
    } else if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      MUTATING_METHODS.has(n.expression.name.text)
    ) {
      const r = rootIdentifier(n.expression.expression);
      if (r && !sh.has(r)) mutated.add(r);
    }
    n.forEachChild((c) => walkExpr(c, sh));
  };
  const walkList = (list: readonly ts.Statement[], outerShadow: ReadonlySet<string>): void => {
    const sh = new Set(outerShadow);
    for (const s of list) {
      if (ts.isVariableStatement(s)) {
        for (const d of s.declarationList.declarations) {
          if (d.initializer) walkExpr(d.initializer, sh);
          collectBindingNames(d.name, sh);
        }
      } else if (ts.isBlock(s)) {
        walkList(s.statements, sh);
      } else if (ts.isIfStatement(s)) {
        walkExpr(s.expression, sh);
        walkList(branchStmts(s.thenStatement), sh);
        if (s.elseStatement) walkList(branchStmts(s.elseStatement), sh);
      } else if (ts.isForStatement(s)) {
        const sub = new Set(sh);
        if (s.initializer) {
          if (ts.isVariableDeclarationList(s.initializer)) {
            for (const d of s.initializer.declarations) {
              if (d.initializer) walkExpr(d.initializer, sub);
              collectBindingNames(d.name, sub);
            }
          } else {
            walkExpr(s.initializer, sub);
          }
        }
        if (s.condition) walkExpr(s.condition, sub);
        if (s.incrementor) walkExpr(s.incrementor, sub);
        walkList(branchStmts(s.statement), sub);
      } else if (ts.isForOfStatement(s) || ts.isForInStatement(s)) {
        walkExpr(s.expression, sh);
        const sub = new Set(sh);
        if (ts.isVariableDeclarationList(s.initializer)) {
          for (const d of s.initializer.declarations) collectBindingNames(d.name, sub);
        } else {
          walkExpr(s.initializer, sub);
        }
        walkList(branchStmts(s.statement), sub);
      } else if (ts.isWhileStatement(s) || ts.isDoStatement(s)) {
        walkExpr(s.expression, sh);
        walkList(branchStmts(s.statement), sh);
      } else if (ts.isSwitchStatement(s)) {
        walkExpr(s.expression, sh);
        for (const cl of s.caseBlock.clauses) {
          if (ts.isCaseClause(cl)) walkExpr(cl.expression, sh);
          walkList(cl.statements, sh);
        }
      } else if (ts.isTryStatement(s)) {
        walkList(s.tryBlock.statements, sh);
        if (s.catchClause) {
          const csh = new Set(sh);
          if (s.catchClause.variableDeclaration) collectBindingNames(s.catchClause.variableDeclaration.name, csh);
          walkList(s.catchClause.block.statements, csh);
        }
        if (s.finallyBlock) walkList(s.finallyBlock.statements, sh);
      } else {
        walkExpr(s, sh);
      }
    }
  };
  walkList(stmts, initialShadowed);
  return mutated;
}

/** Collect parameters (plain identifiers) directly reassigned inside `body` (without crossing nested functions). */
export function collectReassignedParams(body: ts.ConciseBody, paramNames: ReadonlySet<string>): Set<string> {
  if (!ts.isBlock(body) || paramNames.size === 0) return new Set();
  const reassigned = new Set<string>();
  const walkExpr = (n: ts.Node, sh: ReadonlySet<string>): void => {
    if (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return;
    if (ts.isBinaryExpression(n) && ANY_ASSIGN_OPS.has(n.operatorToken.kind)) {
      if (ts.isIdentifier(n.left) && paramNames.has(n.left.text) && !sh.has(n.left.text)) {
        reassigned.add(n.left.text);
      }
    } else if (
      (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) &&
      (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      if (ts.isIdentifier(n.operand) && paramNames.has(n.operand.text) && !sh.has(n.operand.text)) {
        reassigned.add(n.operand.text);
      }
    }
    n.forEachChild((c) => walkExpr(c, sh));
  };
  const walkList = (list: readonly ts.Statement[], outerShadow: ReadonlySet<string>): void => {
    const sh = new Set(outerShadow);
    for (const s of list) {
      if (ts.isVariableStatement(s)) {
        for (const d of s.declarationList.declarations) {
          if (d.initializer) walkExpr(d.initializer, sh);
          collectBindingNames(d.name, sh);
        }
      } else if (ts.isBlock(s)) {
        walkList(s.statements, sh);
      } else if (ts.isIfStatement(s)) {
        walkExpr(s.expression, sh);
        walkList(branchStmts(s.thenStatement), sh);
        if (s.elseStatement) walkList(branchStmts(s.elseStatement), sh);
      } else if (ts.isForStatement(s)) {
        const sub = new Set(sh);
        if (s.initializer) {
          if (ts.isVariableDeclarationList(s.initializer)) {
            for (const d of s.initializer.declarations) {
              if (d.initializer) walkExpr(d.initializer, sub);
              collectBindingNames(d.name, sub);
            }
          } else {
            walkExpr(s.initializer, sub);
          }
        }
        if (s.condition) walkExpr(s.condition, sub);
        if (s.incrementor) walkExpr(s.incrementor, sub);
        walkList(branchStmts(s.statement), sub);
      } else if (ts.isForOfStatement(s) || ts.isForInStatement(s)) {
        walkExpr(s.expression, sh);
        const sub = new Set(sh);
        if (ts.isVariableDeclarationList(s.initializer)) {
          for (const d of s.initializer.declarations) collectBindingNames(d.name, sub);
        } else {
          walkExpr(s.initializer, sub);
        }
        walkList(branchStmts(s.statement), sub);
      } else if (ts.isWhileStatement(s) || ts.isDoStatement(s)) {
        walkExpr(s.expression, sh);
        walkList(branchStmts(s.statement), sh);
      } else if (ts.isSwitchStatement(s)) {
        walkExpr(s.expression, sh);
        for (const cl of s.caseBlock.clauses) {
          if (ts.isCaseClause(cl)) walkExpr(cl.expression, sh);
          walkList(cl.statements, sh);
        }
      } else if (ts.isTryStatement(s)) {
        walkList(s.tryBlock.statements, sh);
        if (s.catchClause) {
          const csh = new Set(sh);
          if (s.catchClause.variableDeclaration) collectBindingNames(s.catchClause.variableDeclaration.name, csh);
          walkList(s.catchClause.block.statements, csh);
        }
        if (s.finallyBlock) walkList(s.finallyBlock.statements, sh);
      } else {
        walkExpr(s, sh);
      }
    }
  };
  walkList(body.statements, new Set());
  return reassigned;
}

/** Parse a strictly positive monotonic step expression (`i++`, `++i`, `i += k`, `i--`, `--i`, `i -= k`, `i = i ± k`). */
export function parseStepExpr(expr: ts.Expression): StepExprInfo | undefined {
  const e = unwrapParens(expr);
  if (ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) {
    if (!ts.isIdentifier(e.operand)) return undefined;
    if (e.operator === ts.SyntaxKind.PlusPlusToken) return { idxName: e.operand.text, dir: "up", step: 1 };
    if (e.operator === ts.SyntaxKind.MinusMinusToken) return { idxName: e.operand.text, dir: "down", step: 1 };
    return undefined;
  }
  if (ts.isBinaryExpression(e) && ts.isIdentifier(e.left)) {
    const idxName = e.left.text;
    const op = e.operatorToken.kind;
    if (op === ts.SyntaxKind.PlusEqualsToken) {
      const k = literalIntValue(e.right);
      if (k !== undefined && k >= 1) return { idxName, dir: "up", step: k };
      return undefined;
    }
    if (op === ts.SyntaxKind.MinusEqualsToken) {
      const k = literalIntValue(e.right);
      if (k !== undefined && k >= 1) return { idxName, dir: "down", step: k };
      return undefined;
    }
    if (op === ts.SyntaxKind.EqualsToken) {
      const rhs = unwrapParens(e.right);
      if (ts.isBinaryExpression(rhs)) {
        if (rhs.operatorToken.kind === ts.SyntaxKind.PlusToken) {
          if (ts.isIdentifier(rhs.left) && rhs.left.text === idxName) {
            const k = literalIntValue(rhs.right);
            if (k !== undefined && k >= 1) return { idxName, dir: "up", step: k };
          }
          if (ts.isIdentifier(rhs.right) && rhs.right.text === idxName) {
            const k = literalIntValue(rhs.left);
            if (k !== undefined && k >= 1) return { idxName, dir: "up", step: k };
          }
        } else if (rhs.operatorToken.kind === ts.SyntaxKind.MinusToken) {
          if (ts.isIdentifier(rhs.left) && rhs.left.text === idxName) {
            const k = literalIntValue(rhs.right);
            if (k !== undefined && k >= 1) return { idxName, dir: "down", step: k };
          }
        }
      }
    }
  }
  return undefined;
}

function flattenAndConjuncts(expr: ts.Expression): ts.Expression[] {
  const e = unwrapParens(expr);
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    return [...flattenAndConjuncts(e.left), ...flattenAndConjuncts(e.right)];
  }
  return [e];
}

/** Extract all candidate monotonic comparison bounds from a loop condition (`a && b && ...`). */
export function parseBoundCondCandidates(expr: ts.Expression, allowedIdx?: string): BoundCondInfo[] {
  const conjuncts = flattenAndConjuncts(expr);
  const out: BoundCondInfo[] = [];
  for (let i = 0; i < conjuncts.length; i++) {
    const c = unwrapParens(conjuncts[i]!);
    if (!ts.isBinaryExpression(c)) continue;
    const op = c.operatorToken.kind;
    if (
      op !== ts.SyntaxKind.LessThanToken &&
      op !== ts.SyntaxKind.LessThanEqualsToken &&
      op !== ts.SyntaxKind.GreaterThanToken &&
      op !== ts.SyntaxKind.GreaterThanEqualsToken
    ) {
      continue;
    }
    const others = conjuncts.filter((_, j) => j !== i);
    const left = unwrapParens(c.left);
    const right = unwrapParens(c.right);

    if (ts.isIdentifier(left) && (!allowedIdx || left.text === allowedIdx) && !exprReferencesAny(right, new Set([left.text]))) {
      const dir: LoopDir =
        op === ts.SyntaxKind.LessThanToken || op === ts.SyntaxKind.LessThanEqualsToken ? "up" : "down";
      const inclusive = op === ts.SyntaxKind.LessThanEqualsToken || op === ts.SyntaxKind.GreaterThanEqualsToken;
      out.push({ idxName: left.text, endNode: right, dir, inclusive, extraConds: others });
    }
    if (ts.isIdentifier(right) && (!allowedIdx || right.text === allowedIdx) && !exprReferencesAny(left, new Set([right.text]))) {
      // Flipped: `end < i` <=> `i > end`, `end <= i` <=> `i >= end`, `end > i` <=> `i < end`, `end >= i` <=> `i <= end`.
      const dir: LoopDir =
        op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.GreaterThanEqualsToken ? "up" : "down";
      const inclusive = op === ts.SyntaxKind.LessThanEqualsToken || op === ts.SyntaxKind.GreaterThanEqualsToken;
      out.push({ idxName: right.text, endNode: left, dir, inclusive, extraConds: others });
    }
  }
  return out;
}

/** True if `stmts` contains an unlabeled `break` targeting the enclosing loop (ignoring nested loops and `switch`). */
export function hasLoopBreak(stmts: readonly ts.Statement[]): boolean {
  for (const s of stmts) {
    if (ts.isBreakStatement(s)) {
      if (!s.label) return true;
      continue;
    }
    if (ts.isBlock(s) && hasLoopBreak(s.statements)) return true;
    if (ts.isIfStatement(s)) {
      if (hasLoopBreak(branchStmts(s.thenStatement))) return true;
      if (s.elseStatement && hasLoopBreak(branchStmts(s.elseStatement))) return true;
    }
    // Do NOT recurse into nested loops or switch statements: their `break` targets them, not us.
  }
  return false;
}

/** True if `stmts` contains an unlabeled `continue` targeting the enclosing loop (ignoring nested loops). */
export function hasLoopContinue(stmts: readonly ts.Statement[]): boolean {
  for (const s of stmts) {
    if (ts.isContinueStatement(s)) {
      if (!s.label) return true;
      continue;
    }
    if (ts.isBlock(s) && hasLoopContinue(s.statements)) return true;
    if (ts.isIfStatement(s)) {
      if (hasLoopContinue(branchStmts(s.thenStatement))) return true;
      if (s.elseStatement && hasLoopContinue(branchStmts(s.elseStatement))) return true;
    }
    if (ts.isSwitchStatement(s)) {
      for (const cl of s.caseBlock.clauses) {
        if (hasLoopContinue(cl.statements)) return true;
      }
    }
  }
  return false;
}

interface InternalFlowOk {
  ok: true;
  fallthrough?: { min: number; max: number };
  minContinue: number;
  maxContinue: number;
  mutatedInBody: boolean;
}

type InternalFlow = InternalFlowOk | { ok: false; reason: string };

/** Soundly verify strict monotonic progress of `counterName` in `dir` across every continuing path. */
export function analyzeCounterFlow(
  bodyStmts: readonly ts.Statement[],
  counterName: string,
  dir: LoopDir,
  headerStep: 0 | 1,
): CounterFlowResult {
  const walk = (
    stmts: readonly ts.Statement[],
    startMin: number,
    startMax: number,
    outerShadow: ReadonlySet<string>,
  ): InternalFlow => {
    const sh = new Set(outerShadow);
    let curMin = startMin;
    let curMax = startMax;
    let live = true;
    let minContinue = Infinity;
    let maxContinue = -Infinity;
    let mutatedInBody = false;

    for (const s of stmts) {
      if (!live) break;
      if (ts.isEmptyStatement(s)) continue;
      if (ts.isBlock(s)) {
        const sub = walk(s.statements, curMin, curMax, sh);
        if (!sub.ok) return sub;
        mutatedInBody = mutatedInBody || sub.mutatedInBody;
        minContinue = Math.min(minContinue, sub.minContinue);
        maxContinue = Math.max(maxContinue, sub.maxContinue);
        if (!sub.fallthrough) {
          live = false;
        } else {
          curMin = sub.fallthrough.min;
          curMax = sub.fallthrough.max;
        }
        continue;
      }
      if (ts.isVariableStatement(s)) {
        for (const d of s.declarationList.declarations) {
          if (d.initializer && !sh.has(counterName) && nodeMutatesIdent(d.initializer, counterName)) {
            return { ok: false, reason: `counter '${counterName}' is mutated inside an initializer expression` };
          }
          collectBindingNames(d.name, sh);
        }
        continue;
      }
      if (ts.isBreakStatement(s)) {
        if (s.label) return { ok: false, reason: "labeled 'break' is not supported" };
        live = false;
        continue;
      }
      if (ts.isReturnStatement(s) || ts.isThrowStatement(s)) {
        if (s.expression && !sh.has(counterName) && nodeMutatesIdent(s.expression, counterName)) {
          return { ok: false, reason: `counter '${counterName}' is mutated inside return/throw expression` };
        }
        live = false;
        continue;
      }
      if (ts.isContinueStatement(s)) {
        if (s.label) return { ok: false, reason: "labeled 'continue' is not supported" };
        const stepMin = curMin + headerStep;
        const stepMax = curMax + headerStep;
        if (stepMin < 1) {
          return { ok: false, reason: `'continue' path does not strictly advance counter '${counterName}'` };
        }
        minContinue = Math.min(minContinue, stepMin);
        maxContinue = Math.max(maxContinue, stepMax);
        live = false;
        continue;
      }
      if (ts.isIfStatement(s)) {
        if (!sh.has(counterName) && nodeMutatesIdent(s.expression, counterName)) {
          return { ok: false, reason: `counter '${counterName}' is mutated inside 'if' condition` };
        }
        const thenRes = walk(branchStmts(s.thenStatement), curMin, curMax, sh);
        if (!thenRes.ok) return thenRes;
        const elseRes = s.elseStatement
          ? walk(branchStmts(s.elseStatement), curMin, curMax, sh)
          : ({ ok: true, fallthrough: { min: curMin, max: curMax }, minContinue: Infinity, maxContinue: -Infinity, mutatedInBody: false } as InternalFlowOk);
        if (!elseRes.ok) return elseRes;
        mutatedInBody = mutatedInBody || thenRes.mutatedInBody || elseRes.mutatedInBody;
        minContinue = Math.min(minContinue, thenRes.minContinue, elseRes.minContinue);
        maxContinue = Math.max(maxContinue, thenRes.maxContinue, elseRes.maxContinue);
        if (!thenRes.fallthrough && !elseRes.fallthrough) {
          live = false;
        } else if (thenRes.fallthrough && !elseRes.fallthrough) {
          curMin = thenRes.fallthrough.min;
          curMax = thenRes.fallthrough.max;
        } else if (!thenRes.fallthrough && elseRes.fallthrough) {
          curMin = elseRes.fallthrough.min;
          curMax = elseRes.fallthrough.max;
        } else {
          curMin = Math.min(thenRes.fallthrough!.min, elseRes.fallthrough!.min);
          curMax = Math.max(thenRes.fallthrough!.max, elseRes.fallthrough!.max);
        }
        continue;
      }
      if (ts.isExpressionStatement(s)) {
        if (!sh.has(counterName)) {
          const step = parseStepExpr(s.expression);
          if (step && step.idxName === counterName) {
            if (step.dir !== dir) {
              return {
                ok: false,
                reason: `counter '${counterName}' moves in the opposite direction of its loop bound`,
              };
            }
            curMin += step.step;
            curMax += step.step;
            mutatedInBody = true;
            continue;
          }
          if (nodeMutatesIdent(s.expression, counterName)) {
            return {
              ok: false,
              reason: `counter '${counterName}' has a non-monotonic mutation inside the loop body`,
            };
          }
        }
        continue;
      }
      if (
        ts.isForStatement(s) ||
        ts.isForOfStatement(s) ||
        ts.isForInStatement(s) ||
        ts.isWhileStatement(s) ||
        ts.isDoStatement(s) ||
        ts.isSwitchStatement(s) ||
        ts.isTryStatement(s)
      ) {
        if (!sh.has(counterName) && nodeMutatesIdent(s, counterName)) {
          return {
            ok: false,
            reason: `counter '${counterName}' is mutated inside a nested loop/switch/try block`,
          };
        }
        continue;
      }
      return { ok: false, reason: "unsupported control-flow statement inside loop body" };
    }

    return {
      ok: true,
      fallthrough: live ? { min: curMin, max: curMax } : undefined,
      minContinue,
      maxContinue,
      mutatedInBody,
    };
  };

  const res = walk(bodyStmts, 0, 0, new Set());
  if (!res.ok) return res;
  let minContinue = res.minContinue;
  let maxContinue = res.maxContinue;
  if (res.fallthrough) {
    minContinue = Math.min(minContinue, res.fallthrough.min + headerStep);
    maxContinue = Math.max(maxContinue, res.fallthrough.max + headerStep);
  }
  if (minContinue < 1) {
    return {
      ok: false,
      reason: `counter '${counterName}' is not guaranteed to strictly advance on every continuing iteration`,
    };
  }

  let isTrailingUnitStep = false;
  if (headerStep === 0 && minContinue === 1 && maxContinue === 1 && bodyStmts.length >= 1) {
    const last = bodyStmts[bodyStmts.length - 1]!;
    if (ts.isExpressionStatement(last)) {
      const step = parseStepExpr(last.expression);
      if (step && step.idxName === counterName && step.dir === dir && step.step === 1) {
        const prefix = bodyStmts.slice(0, -1);
        const prefixMutated = collectMutatedVarsInStmts(prefix);
        if (!prefixMutated.has(counterName) && !hasLoopContinue(prefix)) {
          isTrailingUnitStep = true;
        }
      }
    }
  }

  return {
    ok: true,
    minContinue,
    maxContinue,
    mutatedInBody: res.mutatedInBody,
    isTrailingUnitStep,
  };
}

/** Analyze a `for` loop (`for (let i = s[, ...]; cond; i++/i--)` or prior-init `for (; cond; step)`). */
export function analyzeForLoop(stmt: ts.ForStatement): AnalyzedForLoop {
  if (!stmt.condition) {
    return { ok: false, reason: "`for` loop without a termination condition is unbounded" };
  }
  if (exprHasAnyMutation(stmt.condition)) {
    return { ok: false, reason: "`for` loop condition must be pure (no mutations)" };
  }
  const bodyStmts = branchStmts(stmt.statement);

  // Case 1: `for (let ...; cond; step)`
  if (stmt.initializer) {
    if (!ts.isVariableDeclarationList(stmt.initializer)) {
      return { ok: false, reason: "`for` loop initializer must be a `let` declaration list (or omitted for prior `let`)" };
    }
    if ((stmt.initializer.flags & ts.NodeFlags.Let) === 0) {
      return { ok: false, reason: "`for` loop initializer must use `let` (block-scoped)" };
    }
    const decls = stmt.initializer.declarations;
    if (decls.length === 0) {
      return { ok: false, reason: "`for` loop initializer cannot be empty" };
    }
    const declNames = new Set<string>();
    for (const d of decls) {
      if (!ts.isIdentifier(d.name) || !d.initializer) {
        return { ok: false, reason: "`for` loop initializers must be plain initialized identifiers" };
      }
      if (declNames.has(d.name.text)) {
        return { ok: false, reason: `duplicate initializer '${d.name.text}' in \`for\` header` };
      }
      declNames.add(d.name.text);
    }
    if (!stmt.incrementor) {
      return { ok: false, reason: "`for (let ...)` loop requires a unit step incrementor (`i++` or `i--`)" };
    }
    const step = parseStepExpr(stmt.incrementor);
    if (!step || step.step !== 1) {
      return { ok: false, reason: "`for` loop incrementor must advance the counter by +1 or -1 (`i++`, `++i`, `i += 1`, `i--`, `--i`, `i -= 1`)" };
    }
    const idxDecl = decls.find((d) => ts.isIdentifier(d.name) && d.name.text === step.idxName);
    if (!idxDecl || !idxDecl.initializer) {
      return { ok: false, reason: `incremented variable '${step.idxName}' must be declared in the \`for\` initializer` };
    }
    const candidates = parseBoundCondCandidates(stmt.condition, step.idxName);
    const bound = candidates.find((c) => c.dir === step.dir);
    if (!bound) {
      return {
        ok: false,
        reason: `\`for\` loop condition must compare '${step.idxName}' monotonically in the ${step.dir === "up" ? "ascending (< / <=)" : "descending (> / >=)"} direction`,
      };
    }

    const bodyMutated = collectMutatedVarsInStmts(bodyStmts);
    if (bodyMutated.has(step.idxName)) {
      return { ok: false, reason: `\`for\` loop counter '${step.idxName}' cannot be mutated inside the loop body` };
    }
    for (const d of decls) {
      const name = (d.name as ts.Identifier).text;
      if (name !== step.idxName && bodyMutated.has(name)) {
        return { ok: false, reason: `extra \`for\` loop initializer '${name}' must be loop-invariant (mutated inside loop body)` };
      }
    }
    if (exprReferencesAny(bound.endNode, bodyMutated)) {
      return { ok: false, reason: "`for` loop bound must be loop-invariant (cannot depend on variables mutated inside the loop)" };
    }

    return {
      ok: true,
      kind: "decl",
      decls,
      idxName: step.idxName,
      startNode: idxDecl.initializer,
      bound,
      dir: step.dir,
      bodyStmts,
    };
  }

  // Case 2: Prior-initialized `for (; cond; step)` or `for (; cond;)`
  const bodyMutated = collectMutatedVarsInStmts(bodyStmts);
  if (stmt.incrementor) {
    const step = parseStepExpr(stmt.incrementor);
    if (!step || step.step !== 1) {
      return { ok: false, reason: "`for (; cond; step)` incrementor must advance the counter by +1 or -1" };
    }
    const candidates = parseBoundCondCandidates(stmt.condition, step.idxName);
    const bound = candidates.find((c) => c.dir === step.dir);
    if (!bound) {
      return {
        ok: false,
        reason: `\`for\` loop condition must compare '${step.idxName}' monotonically in the ${step.dir === "up" ? "ascending (< / <=)" : "descending (> / >=)"} direction`,
      };
    }
    if (exprReferencesAny(bound.endNode, bodyMutated) || exprReferencesAny(bound.endNode, new Set([step.idxName]))) {
      return { ok: false, reason: "`for` loop bound must be loop-invariant" };
    }
    const flow = analyzeCounterFlow(bodyStmts, step.idxName, step.dir, 1);
    if (!flow.ok) return flow;
    return {
      ok: true,
      kind: "prior",
      idxName: step.idxName,
      bound,
      dir: step.dir,
      headerStep: 1,
      flow,
      bodyStmts,
    };
  }

  // `for (; cond;)` without incrementor — same monotonicity rules as `while (cond)`
  const candidates = parseBoundCondCandidates(stmt.condition);
  if (candidates.length === 0) {
    return { ok: false, reason: "`for (; cond;)` condition lacks a monotonic comparison bound (<, <=, >, >=)" };
  }
  let bestReason = "`for (; cond;)` loop is not provably bounded and monotonic";
  for (const c of candidates) {
    if (exprReferencesAny(c.endNode, bodyMutated) || exprReferencesAny(c.endNode, new Set([c.idxName]))) {
      bestReason = `loop bound for '${c.idxName}' is not loop-invariant`;
      continue;
    }
    const flow = analyzeCounterFlow(bodyStmts, c.idxName, c.dir, 0);
    if (flow.ok) {
      return { ok: true, kind: "prior", idxName: c.idxName, bound: c, dir: c.dir, headerStep: 0, flow, bodyStmts };
    }
    bestReason = flow.reason;
  }
  return { ok: false, reason: bestReason };
}

/** Analyze a `while (cond) { body }` loop for exact-bounded monotonic termination. */
export function analyzeWhileLoop(stmt: ts.WhileStatement): AnalyzedWhileResult {
  if (exprHasAnyMutation(stmt.expression)) {
    return { ok: false, reason: "`while` loop condition must be pure (no mutations)" };
  }
  const candidates = parseBoundCondCandidates(stmt.expression);
  if (candidates.length === 0) {
    return {
      ok: false,
      reason: "`while` loop condition lacks an exact monotonic bound (<, <=, >, >= toward a loop-invariant end)",
    };
  }
  const bodyStmts = branchStmts(stmt.statement);
  const bodyMutated = collectMutatedVarsInStmts(bodyStmts);
  let bestReason = "`while` loop counter is not strictly monotonic toward a loop-invariant bound";
  let bestScore = 0;
  for (const c of candidates) {
    if (exprReferencesAny(c.endNode, bodyMutated) || exprReferencesAny(c.endNode, new Set([c.idxName]))) {
      const score = bodyMutated.has(c.idxName) ? 2 : 1;
      if (score > bestScore) {
        bestScore = score;
        bestReason = `\`while\` loop bound for '${c.idxName}' is not loop-invariant (mutated inside loop body)`;
      }
      continue;
    }
    const flow = analyzeCounterFlow(bodyStmts, c.idxName, c.dir, 0);
    if (flow.ok) {
      return { ok: true, idxName: c.idxName, bound: c, dir: c.dir, flow, bodyStmts };
    }
    const score = bodyMutated.has(c.idxName) ? 3 : 1;
    if (score > bestScore) {
      bestScore = score;
      bestReason = flow.reason;
    }
  }
  return { ok: false, reason: bestReason };
}
