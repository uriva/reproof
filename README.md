# reproof

**Don't trust the commit message. Re-prove it.**

`reproof` checks whether a TypeScript commit is a *pure refactor* — functionality unchanged — by translating a pure TypeScript subset to [Lean](https://lean-lang.org) and letting the Lean kernel verify that the old and new versions compute the same thing for **all** inputs:

```lean
theorem old_combine_equiv_new_combine :
    ∀ (x y : Int), old_combine x y = new_combine x y := by ...
```

If the commit actually changed behaviour, `reproof` tries to refute it instead, by finding a concrete counterexample input.

## Quick start

Prerequisites: Node ≥ 20, and Lean via [elan](https://lean-lang.org/install):

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
```

Then:

```bash
npm install
npm run prove -- examples/06-reorder-lets/before.ts examples/06-reorder-lets/after.ts --entry combine
```

```
reproof: proving old_combine = new_combine (8 proof attempts, 30s each)
  attempt 1/8 failed: by intro x y; rfl
  attempt 2/8 failed: by intro x y; simp [old_combine, new_combine]

✓ PROVEN pure refactor: ∀ (x : Int) (y : Int), old_combine = new_combine
  proof (attempt 3/8): by intro x y; simp only [old_combine, new_combine]; grind
  generated Lean: /home/you/reproof/generated/CurrentProof.lean
```

And a commit that secretly changes behaviour:

```bash
$ npm run prove -- examples/09-behaviour-change/before.ts examples/09-behaviour-change/after.ts --entry bump

✗ NOT a pure refactor — counterexample found after 1 input(s):
  bump(0): before = 1, after = 2
```

Run the whole example suite (11 cases, ~10 s):

```bash
npm run test:examples
```

## How it works

```
before.ts ─┐                                ┌─▶ generated .lean ─▶ lean ─▶ ✓ proven (exit 0)
           ├─ TS compiler API ─▶ translator ─┤
after.ts  ─┘        (per-file checks)        └─▶ all tactics fail ─▶ run both as JS
                                                            over a small domain ─▶ counterexample (exit 2)
```

1. **Parse** both files with the TypeScript compiler API and extract the entry function (and its in-file helpers) from each.
2. **Translate** the supported subset compositionally to Lean definitions, prefixed `old_` / `new_`. Anything outside the subset is a loud error — never a silent mistranslation.
3. **Prove** `∀ args, old args = new args` in Lean, trying a short list of tactics (`rfl`, `simp`, `grind`, `omega`, `split`, boolean `cases`, …) until the kernel accepts one. The generated file is plain core Lean — no Mathlib dependency.
4. **Refute if unproven**: transpile both versions to JS and evaluate them on a small deterministic domain (small integers first, both booleans). A disagreement is a concrete counterexample.

Example `examples/06-reorder-lets` generates:

```lean
def old_combine (x : Int) (y : Int) : Int := (let a : Int := (x + 1); (let b : Int := (y * 2); (a + b)))
def new_combine (x : Int) (y : Int) : Int := (let b : Int := (y * 2); (let a : Int := (x + 1); (b + a)))

theorem old_combine_equiv_new_combine : ∀ (x : Int) (y : Int), old_combine x y = new_combine x y :=
  by intro x y; simp only [old_combine, new_combine]; grind
```

## Exit codes

| Code | Meaning |
|------|---------|
| `0` | **Proven** pure refactor (for the v1 subset semantics below) |
| `2` | **Refuted**: a counterexample input was found, or the entry signature changed |
| `3` | **Inconclusive**: no proof found and no counterexample in the searched domain |
| `1` | Error: unsupported TS construct, missing Lean, bad arguments |

Exit `3` is deliberately not `0`: absence of a found proof (or of a found counterexample) is not evidence either way. Raise `--timeout` (seconds per proof attempt) before concluding anything.

## CI policy gate: `reproof check`

The single-pair command answers "is *this* change a refactor?". `reproof check` turns that into a **repo policy** enforced in CI — for example: *anyone may land a proven refactor, but only listed authors may land a behaviour change*:

```jsonc
// reproof.config.json
{
  "version": 1,
  "checks": [
    {
      "path": "src/pricing.ts",            // watched file (repo-relative)
      "entry": "price",                    // function that must stay equivalent
      "allowedNonRefactorAuthors": ["uriva", "maintainers-*", "bot@ci.example"]
    }
  ]
}
```

```bash
reproof check --base <pr-base-sha> --author <pr-author-login>
# ✓ src/pricing.ts (price): proven pure refactor — allowed for anyone (...)
# ✓ src/pricing.ts (price): behaviour change by uriva, who is in allowedNonRefactorAuthors. ...
# ✗ src/pricing.ts (price): POLICY VIOLATION — behaviour change by mallory, who is not in ...
```

`--base` is read with `git show <base>:<path>`; unchanged files are skipped, new/deleted files count as behaviour changes, and unproven changes (inconclusive / outside the subset) are treated as non-refactors unless a check sets `"allowInconclusive": true`. Author matching is case-insensitive, supports `*` wildcards, and matches against `--author` and `--author-email`. Exits `0` (all policies satisfied), `2` (policy violated — CI fails), or `1` (config/git error).

Minimal GitHub Actions wiring (full guide: [reproof.uriv.me](https://reproof.uriv.me)):

```yaml
- uses: actions/checkout@v5
  with: { fetch-depth: 0 }
- run: npm ci
- env:
    BASE_SHA: ${{ github.event.pull_request.base.sha }}
    PR_AUTHOR: ${{ github.event.pull_request.user.login }}
  run: npx reproof check --base "$BASE_SHA" --author "$PR_AUTHOR"
```

Tip: protect `reproof.config.json` itself with CODEOWNERS/review — anyone who can edit the policy can add themselves to it. Install in your repo with `npm install -D github:uriva/reproof` and commit the lockfile.

## The v1 subset — and what "proven" means

Proving equivalence of *arbitrary* TypeScript would mean formalising all of JavaScript. `reproof` instead defines a small, honest subset and proves equivalence *for that subset's semantics*:

- Top-level functions only (`function f(...) {...}` or `const f = (x: number) => ...`); no imports or in-file state. Helpers in the same file are supported; the entry function is chosen with `--entry` (or inferred when unambiguous).
- Parameters/returns annotated `: number` → Lean `Int`, `: boolean` → Lean `Bool`. (TS `number` here means *mathematical integer*: no floats, `NaN`, or `2^53` wrap-around. This is the main idealisation — see Limitations.)
- Bodies: `const`/`let` with initialisers, `return`, `if`/`else`, blocks. Statements compile to a single Lean expression (`return` is just the value; an `if` with fallthrough duplicates the continuation into both branches).
- Expressions: integer literals, `true`/`false`, identifiers, `+ - *`, unary `- + !`, `< <= > >=` (→ `decide (...)`), `=== !== == !=` (→ `decide (... = ...)` / `≠`), `&& ||`, ternary `?:`, calls to sibling functions, parentheses, `as`/`!` stripping.
- Rejected loudly: `/`, `%`, `**` (JS vs Lean semantics differ on negatives — roadmap), floats, strings, arrays/objects, mutation/assignment, loops, recursion (call-graph cycles), closures/first-class functions, method calls, expression statements, destructuring, default/rest/optional parameters.

So **✓ PROVEN means**: the Lean kernel checked that the two translations — which mirror the TS subset semantics construction-by-construction — are extensionally equal. It is a proof about the subset, not about full ECMAScript. That boundary is the point: within it, the proof is machine-checked, not "the tests pass".

## Examples

| Directory | Refactor | Closes by |
|-----------|----------|-----------|
| `01-rename-variable` | rename params/locals | `rfl` |
| `02-extract-variable` | `(x+1)*(x+1)` → `const t = x+1; t*t` | `rfl` |
| `03-extract-function` | body part → helper function | `rfl` |
| `04-inline-function` | helper inlined into caller | `rfl` |
| `05-if-to-ternary` | `if/return` → `?:` | `rfl` |
| `06-reorder-lets` | reorder independent lets, commute `+` | `grind` |
| `07-simplify-identities` | drop dead code, `x*1+0` → `x` | `simp` |
| `08-de-morgan` | `!(a && b)` → `!a \|\| !b` | `cases` + `simp` |
| `09-behaviour-change` | `x+1` → `x+2` (**not** a refactor) | counterexample `x=0` |
| `10-expand-square` | `(x+1)*(x+1)` → `x*x+2*x+1` | `grind` |
| `11-unsupported-modulo` | uses `%` | rejected (exit 1) |

## Why Lean?

Definitions in Lean are executable programs, so the same `def`s that get proved about can be evaluated for counterexamples-and-debugging. The tactics (`simp`, `omega`, `grind`, `split`) close most refactor-equivalence goals without hand-written proofs, and the final proof is kernel-checked regardless of which tactic found it. (And yes — Lean is, currently, the new cool kid. It has also earned it.)

## Limitations & roadmap

- **JS numbers are not integers.** `/`, `%`, floats, and overflow need dedicated modelling (e.g. a `jsRem` with lemmas, or `Rat`/`Float` semantics) — planned, deliberately not faked.
- **No state, loops, or recursion yet.** Mutation/assignment, `while`/`for`, and structural recursion (with a termination argument) would extend the subset substantially.
- **One file, no imports, no closures/objects/strings/arrays.** Each is a semantics decision, not just parser work.
- **Proof search is heuristic.** Failure ⇒ exit 3, not "behaviour changed". A Mathlib-backed candidate (`ring`, `nlinarith`) can be added behind the same interface.

## Project layout

```
translator/src/
  translate.ts       TS AST (supported subset) -> Lean defs, with type checking
  proof.ts           Lean file generation + tactic-candidate search via `lean`
  prove.ts           shared core: classify a pair as proven/refuted/inconclusive/unsupported
  counterexample.ts  JS evaluation search for a refuting input
  policy.ts          reproof.config.json parsing + author matching
  check.ts           `reproof check`: the CI policy gate over a git base
  cli.ts             command-line interface and exit codes
examples/            before.ts / after.ts pairs (see table above)
scripts/run-examples.mjs   test runner: asserts each example's exit code
scripts/run-policy-checks.mjs  integration test for `reproof check` (throwaway git repo)
site/                landing page for reproof.uriv.me (Vite + React, noauth-style)
Reproof.lean         tiny hand-written Lean library (the proofs are generated)
generated/           per-run generated .lean files (gitignored)
```

## Development

```bash
npm install
npm run typecheck        # tsc over the translator
npm run build            # compile translator -> dist/ (the `reproof` bin)
npm run test:examples    # Lean proofs + refutations for all examples
npm run test:policy      # `reproof check` policy scenarios in a temp git repo
export PATH="$HOME/.elan/bin:$PATH" && lake build   # checks Reproof.lean
```

Pin: Lean `v4.36.0` (see `lean-toolchain`). Generated proofs use core Lean only — no Mathlib download needed to run `reproof`.

## License

MIT — see `LICENSE`.
