// End-to-end verification suite for reproof's Python frontend:
// proves pure Python refactors in Lean 4.36 (0 custom axioms), refutes
// semantic bugs with counterexamples, and runs `reproof diff` on a live git repo.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { auditGitDiff } from "../dist/diff.js";
import { erasedPyAstEqual } from "../dist/frontends/python/py-ast.js";
import { findLeanCwd, provePair } from "../dist/prove.js";

const REPO_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const LEAN_CWD = findLeanCwd(REPO_ROOT);

const PROVE_CASES = [
  {
    name: "merged guards + De Morgan",
    entry: "clamp_score",
    expect: "proven",
    before: `
def clamp_score(x: int) -> int:
    if x < 0:
        return 0
    if x > 100:
        return 0
    return x
`,
    after: `
def clamp_score(x: int) -> int:
    if x < 0 or x > 100:
        return 0
    return x
`,
  },
  {
    name: "for-loop append + filter -> list comprehension",
    entry: "double_positives",
    expect: "proven",
    before: `
def double_positives(xs: list[int]) -> list[int]:
    out: list[int] = []
    for x in xs:
        if x > 0:
            out.append(x * 2)
    return out
`,
    after: `
def double_positives(xs: list[int]) -> list[int]:
    return [x * 2 for x in xs if x > 0]
`,
  },
  {
    name: "early-return for-loop -> any()",
    entry: "has_large",
    expect: "proven",
    before: `
def has_large(xs: list[int], limit: int) -> bool:
    for x in xs:
        if x > limit:
            return True
    return False
`,
    after: `
def has_large(xs: list[int], limit: int) -> bool:
    return any(x > limit for x in xs)
`,
  },
  {
    name: "early-return for-loop -> all()",
    entry: "all_non_negative",
    expect: "proven",
    before: `
def all_non_negative(xs: list[int]) -> bool:
    for x in xs:
        if x < 0:
            return False
    return True
`,
    after: `
def all_non_negative(xs: list[int]) -> bool:
    return all(x >= 0 for x in xs)
`,
  },
  {
    name: "Option narrowing (T | None)",
    entry: "inc_or_default",
    expect: "proven",
    before: `
def inc_or_default(x: int | None, default: int) -> int:
    if x is None:
        return default
    return x + 1
`,
    after: `
def inc_or_default(x: int | None, default: int) -> int:
    if x is not None:
        return x + 1
    return default
`,
  },
  {
    name: "chained comparison desugaring",
    entry: "in_bounds",
    expect: "proven",
    before: `
def in_bounds(x: int, n: int) -> bool:
    if x >= 0 and x < n:
        return True
    return False
`,
    after: `
def in_bounds(x: int, n: int) -> bool:
    return 0 <= x < n
`,
  },
  {
    name: "extracted private helper function",
    entry: "score_total",
    expect: "proven",
    before: `
def score_total(a: int, b: int) -> int:
    if a < 0:
        a = 0
    if b < 0:
        b = 0
    return a + b
`,
    after: `
def _non_neg(v: int) -> int:
    return 0 if v < 0 else v

def score_total(a: int, b: int) -> int:
    return _non_neg(a) + _non_neg(b)
`,
  },
  {
    name: "exception-lifting merged raise guards",
    entry: "validate_port",
    expect: "proven",
    before: `
def validate_port(port: int) -> int:
    if port < 1:
        raise ValueError("invalid port")
    if port > 65535:
        raise ValueError("invalid port")
    return port
`,
    after: `
def validate_port(port: int) -> int:
    if port < 1 or port > 65535:
        raise ValueError("invalid port")
    return port
`,
  },
  {
    name: "Python type-erasure (annotations + docstrings only)",
    entry: "untyped_fn",
    expect: "proven",
    expectMethod: "type-erasure",
    before: `
def untyped_fn(x, y):
    return x + y
`,
    after: `
def untyped_fn(x: object, y: object) -> object:
    """Add two objects."""
    return x + y
`,
  },
  {
    name: "adversarial off-by-one bug -> refuted",
    entry: "is_positive",
    expect: "refuted",
    before: `
def is_positive(x: int) -> bool:
    return x > 0
`,
    after: `
def is_positive(x: int) -> bool:
    return x >= 0
`,
  },
  {
    name: "adversarial signature change -> refuted",
    entry: "double_val",
    expect: "refuted",
    before: `
def double_val(x: int) -> int:
    return x + x
`,
    after: `
def double_val(x: str) -> str:
    return x + x
`,
  },
  {
    name: "nested tuple return and indexing -> Lean proven",
    entry: "swap_inner",
    expect: "proven",
    expectMethod: "lean",
    before: `
def swap_inner(p: tuple[int, tuple[int, int]]) -> tuple[int, tuple[int, int]]:
    a, inner = p
    b, c = inner
    return (a, (c, b))
`,
    after: `
def swap_inner(p: tuple[int, tuple[int, int]]) -> tuple[int, tuple[int, int]]:
    return (p[0], (p[1][1], p[1][0]))
`,
  },
  {
    name: "nested tuple vs flat tuple signature change -> refuted",
    entry: "pack_triple",
    expect: "refuted",
    before: `
def pack_triple(a: int, b: int, c: int) -> tuple[int, tuple[int, int]]:
    return (a, (b, c))
`,
    after: `
def pack_triple(a: int, b: int, c: int) -> tuple[int, int, int]:
    return (a, b, c)
`,
  },
  {
    name: "nested tuple unpack arity mismatch -> unsupported",
    entry: "bad_unpack",
    expect: "unsupported",
    before: `
def bad_unpack(p: tuple[int, tuple[int, int]]) -> int:
    a, b, c = p
    return a + b + c
`,
    after: `
def bad_unpack(p: tuple[int, tuple[int, int]]) -> int:
    return p[0] + p[2]
`,
  },
];

let passed = 0;
for (const tc of PROVE_CASES) {
  const t0 = Date.now();
  const res = provePair(tc.before, tc.after, "before.py", "after.py", tc.entry, {
    timeoutMs: 15_000,
    leanCwd: LEAN_CWD,
    counterexample: true,
  });
  const ms = Date.now() - t0;
  assert.equal(
    res.verdict,
    tc.expect,
    `[${tc.name}] expected verdict '${tc.expect}', got '${res.verdict}' (${res.detail})`,
  );
  if (tc.expect === "proven") {
    assert.equal(res.customAxioms?.length ?? 0, 0, `[${tc.name}] expected 0 custom axioms`);
    if (tc.expectMethod) {
      assert.equal(res.proofMethod, tc.expectMethod, `[${tc.name}] expected method ${tc.expectMethod}`);
    }
  }
  console.log(`  ✓ ${tc.name} [${res.verdict}${res.proofMethod ? `:${res.proofMethod}` : ""}] (${ms}ms)`);
  passed += 1;
}

// End-to-end `reproof diff` on a temporary Python git repository
const gitDir = mkdtempSync(join(tmpdir(), "reproof-py-diff-"));
const git = (args) => {
  const r = spawnSync("git", ["-C", gitDir, ...args], { encoding: "utf8" });
  if (r.status !== 0) throw new Error(`git ${args.join(" ")} failed: ${r.stderr}`);
};

try {
  git(["init", "-q"]);
  git(["config", "user.email", "test@reproof.dev"]);
  git(["config", "user.name", "Reproof Test"]);

  writeFileSync(
    join(gitDir, "utils.py"),
    `def positive_squares(xs: list[int]) -> list[int]:
    res: list[int] = []
    for x in xs:
        if x > 0:
            res.append(x * x)
    return res

def check_non_empty(s: str) -> bool:
    return len(s) > 0

def deprecated_api(x: int) -> int:
    return x + 1
`,
  );
  writeFileSync(
    join(gitDir, "test_utils.py"),
    `def test_smoke():
    assert True
`,
  );
  git(["add", "."]);
  git(["commit", "-q", "-m", "base"]);

  writeFileSync(
    join(gitDir, "utils.py"),
    `def positive_squares(xs: list[int]) -> list[int]:
    """Return squares of positive integers."""
    return [x * x for x in xs if x > 0]

def check_non_empty(s: str) -> bool:
    return len(s) >= 0
`,
  );
  writeFileSync(
    join(gitDir, "test_utils.py"),
    `def test_smoke():
    assert 1 + 1 == 2
`,
  );
  git(["add", "."]);
  git(["commit", "-q", "-m", "refactor + bug + removal + test"]);

  const report = await auditGitDiff({ cwd: gitDir, base: "HEAD~1", head: "HEAD", timeoutSec: 15 });
  const byName = new Map(report.entries.map((e) => [e.name, e]));

  assert.equal(byName.get("positive_squares")?.verdict, "proven", "expected positive_squares proven");
  assert.equal(byName.get("positive_squares")?.fuzz.status, "passed", "expected Python fuzz passed");
  assert.equal(byName.get("check_non_empty")?.verdict, "semantic-change", "expected check_non_empty semantic-change");
  assert.equal(byName.get("deprecated_api")?.verdict, "semantic-change", "expected deprecated_api removed semantic-change");
  assert.equal(report.entries.some((e) => e.file.includes("test_utils.py")), false, "expected test_utils.py skipped");

  console.log(
    `  ✓ reproof diff on Python git repo (${report.counts.proven} proven, ${report.counts.semanticChange} semantic-change, ${report.counts.unverified} unverified)`,
  );
  passed += 1;
} finally {
  rmSync(gitDir, { recursive: true, force: true });
}

// Soundness guard: class-level AnnAssign fields (dataclasses/Pydantic) must NOT pass type-erasure
assert.equal(
  erasedPyAstEqual(
    `class Config:\n    timeout: int\n`,
    `class Config:\n    timeout: str\n`,
  ),
  false,
  "changing class field type annotation must not be erased",
);
console.log("  ✓ dataclass/class field AnnAssign preserved against type-erasure");
passed += 1;

console.log(`\nAll ${passed} Python reproof checks passed!`);
