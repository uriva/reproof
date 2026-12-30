// Official CPython AST bridge (zero external JS dependencies).
// Shells out to `python3` with a tiny deterministic serializer so we get
// 100% exact Python 3.x grammar, line spans, annotations, and type-erased
// AST equivalence checks.
import { spawnSync } from "node:child_process";

export interface PyAstNode {
  _type: string;
  lineno?: number;
  end_lineno?: number;
  [key: string]: unknown;
}

const AST_DUMP_SCRIPT = `
import ast, json, sys

src = sys.stdin.read()
try:
    tree = ast.parse(src)
except SyntaxError as e:
    print(json.dumps({"ok": False, "error": f"SyntaxError: {e.msg} (line {e.lineno})"}))
    sys.exit(0)

def ser(node):
    if isinstance(node, ast.AST):
        d = {"_type": type(node).__name__}
        if hasattr(node, "lineno"):
            d["lineno"] = node.lineno
        if hasattr(node, "end_lineno"):
            d["end_lineno"] = node.end_lineno
        for k, v in ast.iter_fields(node):
            d[k] = ser(v)
        return d
    if isinstance(node, list):
        return [ser(x) for x in node]
    if isinstance(node, (str, int, float, bool)) or node is None:
        return node
    if isinstance(node, bytes):
        return {"_bytes": list(node)}
    if node is Ellipsis:
        return {"_ellipsis": True}
    return {"_repr": repr(node)}

print(json.dumps({"ok": True, "ast": ser(tree)}))
`;

const ERASED_EQUAL_SCRIPT = `
import ast, json, sys

payload = json.loads(sys.stdin.read())
before_src = payload["before"]
after_src = payload["after"]

class StripTypesAndDocs(ast.NodeTransformer):
    def _strip_doc(self, body):
        if (
            body
            and isinstance(body[0], ast.Expr)
            and isinstance(body[0].value, ast.Constant)
            and isinstance(body[0].value.value, str)
        ):
            body = body[1:]
        return body

    def visit_Module(self, node):
        node.body = self._strip_doc(node.body)
        self.generic_visit(node)
        return node

    def visit_FunctionDef(self, node):
        node.returns = None
        node.body = self._strip_doc(node.body)
        self.generic_visit(node)
        return node

    def visit_AsyncFunctionDef(self, node):
        node.returns = None
        node.body = self._strip_doc(node.body)
        self.generic_visit(node)
        return node

    def visit_ClassDef(self, node):
        node.body = self._strip_doc(node.body)
        # Do not strip class-body AnnAssign fields (dataclasses / TypedDict / Pydantic inspect them at runtime)
        new_body = []
        for stmt in node.body:
            if isinstance(stmt, ast.AnnAssign):
                new_body.append(stmt)
            else:
                new_body.append(self.visit(stmt))
        node.body = new_body
        return node

    def visit_arg(self, node):
        node.annotation = None
        return node

    def visit_AnnAssign(self, node):
        if node.value is None:
            return None
        return ast.Assign(targets=[node.target], value=self.visit(node.value))

try:
    t1 = StripTypesAndDocs().visit(ast.parse(before_src))
    t2 = StripTypesAndDocs().visit(ast.parse(after_src))
    ast.fix_missing_locations(t1)
    ast.fix_missing_locations(t2)
    eq = ast.dump(t1, include_attributes=False) == ast.dump(t2, include_attributes=False)
    print(json.dumps({"ok": True, "equal": eq}))
except Exception:
    print(json.dumps({"ok": False, "equal": False}))
`;

export function resolvePythonBinary(): string {
  return process.env.REPROOF_PYTHON || "python3";
}

export function parsePythonAst(source: string): PyAstNode {
  const bin = resolvePythonBinary();
  const res = spawnSync(bin, ["-c", AST_DUMP_SCRIPT], {
    input: source,
    encoding: "utf8",
    maxBuffer: 20 * 1024 * 1024,
  });
  if (res.error) {
    throw new Error(`failed to invoke '${bin}' for Python AST parsing: ${res.error.message}`);
  }
  if (res.status !== 0) {
    throw new Error(`python3 AST parser exited with code ${res.status}: ${res.stderr}`);
  }
  const parsed = JSON.parse(res.stdout) as { ok: boolean; ast?: PyAstNode; error?: string };
  if (!parsed.ok || !parsed.ast) {
    throw new Error(parsed.error ?? "Python AST parse failed");
  }
  return parsed.ast;
}

/** True when `before` and `after` Python files have identical ASTs after stripping
 *  comments, docstrings, and PEP-484 type annotations (0 runtime changes). */
export function erasedPyAstEqual(beforeText: string, afterText: string): boolean {
  const bin = resolvePythonBinary();
  const res = spawnSync(bin, ["-c", ERASED_EQUAL_SCRIPT], {
    input: JSON.stringify({ before: beforeText, after: afterText }),
    encoding: "utf8",
    maxBuffer: 20 * 1024 * 1024,
  });
  if (res.error || res.status !== 0) return false;
  try {
    const parsed = JSON.parse(res.stdout) as { ok?: boolean; equal?: boolean };
    return Boolean(parsed.ok && parsed.equal);
  } catch {
    return false;
  }
}
