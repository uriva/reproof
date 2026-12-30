# reproof

**Don't trust the commit message. Re-prove it.**

`reproof` checks whether a TypeScript or Python commit is a *pure refactor* — functionality unchanged — by translating a pure subset to [Lean](https://lean-lang.org) and letting the Lean kernel verify that the old and new versions compute the same thing for **all** inputs:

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

Run the whole example suite (32 cases, ~60 s):

```bash
npm run test:examples
npm run test:python
```

### Python support

`reproof` shares the same Lean 4.36 prelude, proof search, and `reproof diff` audit pipeline across TypeScript (`.ts`/`.tsx`) and Python (`.py`) via `translator/src/frontend.ts` + `translator/src/frontends/python/`:

```bash
npm run prove -- before.py after.py --entry double_positives
npm run prove -- diff main..HEAD --markdown
npm run prove -- fuzz before.py after.py --entry double_positives
```

Typed Python functions (`int`, `bool`, `str`, `list[T]`, `tuple[...]`, `T | None`, `dict[K, V]`, `set[T]`, `Callable`, comprehensions, `any`/`all`/`sum`, `for` loops, `if`/`elif`/`else`, `Option` narrowing, `raise`) translate directly to `TranslatedUnit` and reuse all kernel-checked loop/list/string/option lemmas in `proof.ts`. Annotation- and docstring-only edits are proved via Python AST erasure, and semantic bugs are caught by `python3` differential fuzzing.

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
4. **Refute if unproven**: transpile both versions to JS and evaluate them on a small deterministic domain (small integers first, both booleans, a few strings and tuples). A disagreement is a concrete counterexample.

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
| `0` | **Proven** pure refactor (for the subset semantics below) |
| `2` | **Refuted**: a counterexample input was found, or the entry signature changed |
| `3` | **Inconclusive**: no proof found and no counterexample in the searched domain |
| `1` | Error: unsupported TS construct, missing Lean, bad arguments |

Exit `3` is deliberately not `0`: absence of a found proof (or of a found counterexample) is not evidence either way. Raise `--timeout` (seconds per proof attempt) before concluding anything.

## Git-diff assurance mode: `reproof diff`

Audit every changed TypeScript function and class method across a git diff range (or working tree against `HEAD`) and classify each one into three honest verdicts:

- **`proven`** — formally proven equivalent in Lean with **0 custom axioms** + JS differential fuzzing clean (or TypeScript type-erasure with 0 runtime tokens changed).
- **`semantic-change`** — disproven with a concrete counterexample from Lean, adversarial JS differential fuzzing (including nullable/`undefined` callback returns and `throw undefined` error-sentinel probes), signature change, or breaking export change. Exits **`2`**.
- **`unverified`** — lists **ALL** exact blockers across both versions via a multi-diagnostic AST walk (unsupported syntax, runtime built-ins, cross-file/external dependencies, side effects, type-boundary constraints, proof-search/fuzz limits) — never bailing out at the first error. Exits **`0`** by default, or **`3`** with `--strict`.

```bash
reproof diff main..HEAD --markdown
reproof diff --base origin/main --head HEAD --json
reproof diff --strict --out assurance-report.md
```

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

## The supported subset — and what "proven" means

Proving equivalence of *arbitrary* TypeScript would mean formalising all of JavaScript. `reproof` instead defines a small, honest subset and proves equivalence *for that subset's semantics*:

- Top-level functions (`function f(...) {...}` or `const f = (x: number) => ...`) plus literal const tables (`const NAMES: string[] = [...]`, emitted as Lean defs before the functions). Helpers in the same file are supported; the entry function is chosen with `--entry` (or inferred when unambiguous). Imports of installed libraries are supported: reproof resolves the package (node_modules or Deno's npm cache, including `npm:` specifiers) and **infers each imported function's semantics by executing the real library code** with instrumented stub arguments, then differentially verifies the inferred definition against the real function over a probe suite before using it in Lean. Nothing about any specific library is hardcoded; a function reproof cannot infer or verify is rejected loudly. (The library must be installed — reproof executes its code.)
- Parameters/returns annotated `: number` → Lean `Int`, `: boolean` → Lean `Bool`, `: string` → Lean `String`, or tuple types like `[number, string]` → Lean `Prod`. (TS `number` here means *mathematical integer*: no floats, `NaN`, or `2^53` wrap-around. This is the main idealisation — see Limitations.)
- Bodies: `const`/`let` with initialisers, `return`, `if`/`else`, blocks. Statements compile to a single Lean expression (`return` is just the value; an `if` with fallthrough duplicates the continuation into both branches).
- Expressions: integer/string literals, `true`/`false`, identifiers, `+ - *` (with `+` also string concatenation), unary `- + !`, `< <= > >=` (→ `decide (...)`), `=== !== == !=` (→ `decide (... = ...)` / `≠`), `&& ||`, ternary `?:`, calls to sibling functions (including passing sibling functions as values to imported functions), tuple literals and indexing (`[a, b]`, `d[0]`), list literals (`string[]` annotations), template literals (`` `${x}:${y}` ``), `.toString()` on number/boolean/string, `.padStart(len[, fill])` on strings (modelled by a Lean `tsPadStart` definition implementing JS padStart semantics), `.map(fn)` on lists (→ Lean `List.map`; arrow-function callbacks supported, with the parameter type inferred from the element type), `.filter(pred)` on lists (→ Lean `List.filter`; predicate must return boolean — JS truthiness is not modelled), `.find(pred)` on lists (→ `tsListFindD` model: first match, else the element default), `.length` on strings/lists (→ Lean length as Int), `.slice(start[, stop])` on strings/lists (→ `tsSlice`/`tsListSlice` models implementing JS slice semantics), lambdas with annotated parameters, parentheses, `as`/`!` stripping. `%` with a nonzero literal divisor (→ `tsRem`, JS sign-of-dividend semantics), finite-map object literals (`{1: "st"}[k]`, modelled as functions), list indexing (`xs[i]`, out-of-bounds gives the element default — componentwise for tuples/lists — the JS-`undefined` analogue for the supported element types), string `||`/`&&`, and `--bound PARAM=LO..HI` bounded-domain proofs (the theorem gains `LO ≤ param ≤ HI` hypotheses and the range is enumerated case by case). Bounded concrete lists (literal tables and values built from them) compute in the kernel, so e.g. a literal acronym table vs `table.map(m => m.slice(0, 3))` closes by `rfl`.
- Rejected loudly: `/`, `%`, `**` (JS vs Lean semantics differ on negatives — roadmap), floats, general arrays and objects/property access (model records as tuples with index access; `.length` on strings/lists is the one supported property), mutation/assignment, loops, recursion (call-graph cycles), lambdas/closures as values, methods other than `toString()`/`padStart()`/`map()`/`filter()`/`find()`/`slice()`, expression statements, destructuring, default/rest/optional parameters.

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
| `11-unsupported-modulo` | `%` with a variable divisor | rejected loudly (exit 1) |
| `12-string-clock` | `pipe(juxt(...), join(":"))` → template + `pad2` helper | `rfl` |
| `13-pad-behaviour-change` | `padStart(2)` → `padStart(3)` (**not** a refactor) | counterexample `[0, 0]` |
| `14-string-concat` | `a + b` → `` `${a}${b}` `` | `rfl` |
| `15-month-acronyms` | literal list → const table + `map(slice(0, 3))` | `rfl` (closed terms compute) |
| `16-slice-behaviour-change` | `slice(0, 3)` → `slice(0, 2)` (**not** a refactor) | counterexample `monthAcronyms()` |
| `17-next-weekday-delta` | inline wrap-around → adjust-on-delta | `grind` (∀ Int) |
| `18-last-weekday-delta` | inline wrap-around → adjust-on-delta | `grind` (∀ Int) |
| `19-weekday-skeleton` | duplicated weekday skeleton → shared `shiftedWeekday` | `grind`, ∀ `dowOf`/`dayStart` functions (hermetic) |
| `20-ordinal-suffix` | private ordinal copy → shared `getOrdinalSuffix` | bounded `rfl`, ∀ day ∈ 1..31 (`--bound`) |
| `21-end-of-year` | raw `Temporal.from` object → `humanTimeToTimestamp` | `rfl`, ∀ `tzStrOf`/`yearOf`/`fromEpoch` (hermetic); extraction assumes omitted time fields default to 0 (Temporal spec) |
| `22-daystart-reuse` | open-coded `startOfDay` chains → `dayStart` | `rfl`, ∀ `startOfDay`/context-tz (hermetic) |
| `23-night-end-inline` | single-use `nightEnd` const → inlined | `rfl` (∀ Int); extraction models gamla `smaller(d)` as `< d` (verified vs installed gamla) |
| `24-countby-dedup` | triplicated counting loop → `countBy` (silly-nlp) | `rfl`, ∀ count/downstream functions; loop-sharing + dead-store removal by inspection (kernel header) |
| `25-letin-to-consts` | nested `letIn` → plain consts (silly-nlp ×4 sites) | `rfl`, ∀ modelled ops (representative site); same elimination at other sites, target tests cover |
| `26-chord-bumpstat` | inline `{correct,total}` map-bump ×3 → `bumpStat` (chord-ear) | `rfl`, ∀ current stat/correctness; map/key/loop context + field-order by extraction (kernel header) |
| `27-chord-legacy-level` | duplicated legacy-level migration ×2 → `legacyLevel` (chord-ear) | `grind`, ∀ candidates list and level/max/clamp functions; candidate filtering identical text moved |
| `28-chord-storage-helpers` | `saveProgress`/`cacheEvents` extractions + write reordering (chord-ear) | `rfl`, ∀ stringify/store/derived/slice functions, final per-destination values; JSON-spread/empty facts stated |
| `29-chord-rolling-reuse` | inline rolling-points block → `computeRollingAccuracyPoints` delegation (chord-ear) | `rfl`, ∀ rolling function at window 8; loop body moved verbatim by inspection (kernel header) |
| `30-chord-rank-table` | rank if-chain → `RANK_TITLES` table + `.find` (chord-ear) | `simp`+`grind`, ∀ Int; table verbatim, not-found default modelled (kernel header) |
| `31-chord-bonus-getters` | XP bonus if-chain → ternary; matrix const inlined in top-confusion getters (chord-ear) | `rfl`, ∀ streak/derived/compute functions |
| `32-majesty-damage-text` | floating damage-text push ×9 → shared `addDamageText` helper (majesty-game) | `rfl`, ∀ id/argument functions; per-site arguments verbatim (kernel header) |
| `33-gamla-filter-direct` | `pipe(map(pairRight(f)), filter(second), map(head))` → direct loop (gamla `filter`) | list induction + `simp_all`/`grind`, ∀ `xs`/`pred`; async tail + errorBoundry shape stated (kernel header) |
| `34-gamla-pipe-direct` | generic `reduce` fold over stages → direct stage loop (gamla `pipe`) | `rfl`, ∀ `x`/`f`/`g`/`h`; async chaining-before-stage, spread/`this`, errorBoundry stated (kernel header) |
| `35-gamla-mapcat-direct` | `pipe(map(f), reduce(concat))` O(n²) → collect + single flatten (gamla `mapCat`) | `rfl`, ∀ `xs`/`f`/`append` (3-chunk fold); async/holes/spreadable/read-timing stated (kernel header) |
| `36-gamla-map-direct` | push-loop + `results.some(isPromise)` → preallocated indexed loop, deferred promise scan (gamla `map`) | `rfl` (η), ∀ `xs`/`f`; async/mutation/getter-timing stated (kernel header) |
| `37-gamla-stack-direct` | `pipe(zip-pairing, map-apply)` → pair-build phase + direct apply loop (gamla `stack`) | `rfl`, ∀ `a`/`b`/`f`/`g` (2 pairs); truncation/array-like/errorBoundry counts stated (kernel header) |
| `38-gamla-zip-direct` | `range(minLen).map(i => args.map(arr => arr[i]))` → preallocated row loop (gamla `zip`) | `rfl`, ∀ `a`/`b` (2 rows); length/index getter order preserved, `zip([])` hang → `[]` and `Infinity` length hang → `RangeError` flagged deviations (kernel header) |
| `39-gamla-sortkey-direct` | comparator recomputes `key()` per comparison → decorate-once paired sort (gamla `sortKey` sync path) | `rfl`, ∀ `a`/`b` (2 elements, pure key); impure-key call-count change, sort stability, async branch stated (kernel header) |
| `40-gamla-minmax-direct` | `min`/`max` recompute `key(s)`/`key(x)` (sync: 4 calls/step) → cached incumbent key loop (gamla `min`/`max`) | `rfl`, ∀ `a`/`b` (2 elements, pure key); tie rules, lazy first key, async-step reshaping stated (kernel header) |
| `41-gamla-sum-direct` | `sum` via generic `reduce` (`isPromise` + `addition` calls/element) → direct `+=` loop (gamla `sum`) | `simp`, ∀ `a`/`b` (2 elements); operation-sequence identity (float assoc/coercion), indexed-read behaviour stated (kernel header) |
| `42-gamla-range-direct` | push loop → preallocated indexed fill (gamla `range`) | `simp`, ∀ `a` (2 elements); fractional/NaN bounds, infinite-end `RangeError` deviation stated (kernel header) |
| `43-gamla-complement-direct` | `complement` via `pipe(f, not)` stages → direct apply+negate (gamla `complement`) | `rfl`, ∀ `x`/`pred`; async `.then` continuation, single suffix, first-stage `this` preserved (kernel header) |
| `44-gamla-repeat-direct` | push loop → preallocated indexed fill (gamla `repeat`) | `rfl`, ∀ `e` (2 elements); fractional/NaN counts, infinite-count `RangeError` deviation stated (kernel header) |
| `45-prompt2bot-geo-pairs` | nested folder/placemark push loop → gamla `mapCat`+`map` pairing (prompt2bot `geo.ts`) | `rfl`, ∀ `name`/`p0`/`p1`/`pairUp` (2 placemarks); once-per-folder name read, outer flattening, Document branch stated (kernel header) |
| `46-prompt2bot-geo-coords` | triplicated nested coord-parse map → one gamla-`map` helper (prompt2bot `geo.ts`) | `rfl` (helper unfolding), ∀ `tokens`/`num`; per-coordinate `[lng, lat]` destructure, Polygon null rule, Point branch kept verbatim stated (kernel header) |
| `47-supergreen-delete-account` | 7 per-platform account-cleanup loops → one generic helper (gamla `sequentialMap`+`concat`) with per-platform builders (supergreen `deleteUserAccount.ts`) | `rfl` (helper unfolding), ∀ 2 accounts/predicates/builders/`cat`; sequential account order, async deleteOps points, callbacks stated (kernel header) |

## Why Lean?

Definitions in Lean are executable programs, so the same `def`s that get proved about can be evaluated for counterexamples-and-debugging. The tactics (`simp`, `omega`, `grind`, `split`) close most refactor-equivalence goals without hand-written proofs, and the final proof is kernel-checked regardless of which tactic found it. (And yes — Lean is, currently, the new cool kid. It has also earned it.)

## Limitations & roadmap

- **JS numbers are not integers.** `/`, floats, and overflow need dedicated modelling. `%` with a nonzero literal divisor is modelled by `tsRem` (JS sign-of-dividend semantics); `% 0` (NaN) and variable divisors are rejected.
- **No state, loops, or recursion yet.** Mutation/assignment, `while`/`for`, and structural recursion (with a termination argument) would extend the subset substantially.
- **One file; library inference is best-effort by design.** Imported functions are supported only when their behaviour on instrumented stub arguments synthesises to a term over inputs/arguments/literals (direct calls, or one level of currying) *and* that term passes differential verification against the real library; otherwise the kernel is rejected as unsupported. Proofs rest on inferred library definitions — the generated file says so. Objects are modelled as tuples with index access (`d[0]`, `d[1]`); there are no general object types or lambdas/closures as values in kernels. String length/indexing in the `padStart`/`slice` models counts Lean chars, not JS UTF-16 code units (diverges only for astral-plane characters). Each extension is a semantics decision, not just parser work.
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
