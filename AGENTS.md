# AGENTS.md

## Principle: infer library semantics — never hardcode dependencies

Reproof must not hardcode the semantics of library/dependency functions
(e.g. gamla's `pipe`, `juxt`, `join`) one by one in the translator.

- When a kernel imports a library function, reproof should infer its
  meaning from the library's actual code — resolving the installed
  package and executing/translating its real definitions — so a new
  dependency works without editing reproof per library.
- Only **language-level** semantics may be modelled inside reproof
  (`number` → mathematical `Int`, `TsAsync` for algebraic Promises,
  `Option` for `T | null | undefined`, structural records, structured
  `for`/`for-of` loops → `List.foldl`, list/string primitives). Those
  are JavaScript/TypeScript semantics, not dependency semantics.
- Inference and translation must fail loudly (`unsupported`, exit 1)
  with a clear message instead of guessing silently, and any proof that
  rests on inferred library definitions must state that assumption.

## Working pattern (diff-by-diff)

For each proposed refactor / LOC-reduction diff in a target project:

1. **Prove the real logic in Lean first (no toy unrollings).**
   Use reproof's supported subset — including structured `for`/`for-of`
   loops, local `let` accumulators, records/destructuring, `Option`
   (`T | null | undefined`, `??`), array methods (`.reduce`, `.map`,
   `.filter`, `.flatMap`, `.some`, `.every`, `.concat`, `.includes`),
   and algebraic `TsAsync` (`Promise<T>`, `T | Promise<T>`, `async`/`await`,
   `.then`, `Promise.all`, `isPromise`).
   - **Do NOT hand-write 2- or 3-element unrolled `by rfl` kernels** to
     claim you proved an arbitrary-length loop. Either prove the actual
     loop/combinator over `List` in Lean, extend reproof cleanly, or
     honestly label the change "differential-tested only (not Lean-proven)".
2. **Run `reproof fuzz` on the real before/after TS files.**
   `node dist/cli.js fuzz BEFORE.ts AFTER.ts --entry <fn>` runs real JS
   adversarial probes (floats, `-0`, `NaN`, `Infinity`, sparse arrays,
   `Symbol.isConcatSpreadable`, promises/thenables, throws, and timeouts)
   directly against the real implementations. Any discrepancy must be
   fixed or explicitly flagged as an intentional deviation.
3. **Run the target repo's FULL check suite before landing.**
   Always run the target repo's tests, typecheck, linter, formatter, and
   publish dry-run (e.g. `deno test`, `deno check`, `deno lint`,
   `deno fmt --check`, `deno publish --dry-run` for JSR packages —
   missing explicit return types on public exports break `no-slow-types`).
4. **One diff at a time** — label the exact proof basis (Lean-proven
   ∀ inputs / modulo inferred library defs / `reproof fuzz` + target
   tests).

## Contractual vs. accidental behavior

Preserve **contractual** semantics:
- Return values, async resolution/rejection, promise elements vs sync
  elements, falsy values (`0`, `""`, `null`, `undefined`, `false`),
  tie-breaking, mutation isolation, and spec edge cases (e.g.
  `Symbol.isConcatSpreadable = undefined` falls back to `Array.isArray`).

Do **NOT** cargo-cult **accidental implementation artifacts** from old
compositions:
- Never add dead array elements just to match accidental `this` binding
  (e.g. `[f, not]` where `not` is never called).
- Never add duplicate `errorBoundry` layers or dummy builder closures
  solely to replicate unhelpful internal library line numbers in error
  messages; a single `errorBoundry` at the public function boundary is
  faster and reports the actual caller site.

## Degenerate inputs

Check empty/zero/NaN/negative/fractional/`Infinity` lengths and counts
before optimizing. If an optimization turns an old infinite loop (e.g.
`zip([])` or `range(0, Infinity)`) into an immediate `[]` or `RangeError`,
flag that intentional improvement explicitly in the diff summary.

## Comments

Target-source comments: short (≤ ~4 lines), stating only load-bearing
invariants a future refactor must not break.

## Anonymize all examples

`reproof` is a public repository. Any example added under `examples/`
(especially when mined from private or third-party repositories) **must
be fully anonymized**:

- Never include source repository names, author handles, file paths,
  private domain jargon, proprietary error messages, or distinctive
  identifiers from the originating codebase.
- Use generic, self-explanatory directory names (describing the language
  feature or refactor pattern, e.g. `79-indexof-range-selection`) and
  generic identifiers (`items`, `tasks`, `bounds`, `statusMessage`, etc.).

## Continuous Simplification

- **Actively simplify as you go:** Every time you touch a file or fix a bug,
  look for opportunities to delete dead code, collapse duplicated logic into
  shared helpers, flatten nesting, and shrink local complexity rather than
  stacking new layers on top of old ones.
- **Fix the root mechanism, not symptoms:** Prefer removing an unnecessary
  abstraction, branch, or special case over adding another defensive patch or
  flag.
- **Net-simpler diffs:** Leave every module you touch cleaner, smaller, and
  easier to read than you found it, without changing unrelated behavior.
