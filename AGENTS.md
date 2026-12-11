# AGENTS.md

## Principle: infer library semantics — never hardcode dependencies

Reproof must not hardcode the semantics of library/dependency functions
(e.g. gamla's `pipe`, `juxt`, `join`) one by one in the translator.

- When a kernel imports a library function, reproof should infer its
  meaning from the library's actual code — resolving the installed
  package and executing/translating its real definitions — so a new
  dependency works without editing reproof per library.
- Only **language-level** semantics may be modelled inside reproof
  (the `number` → mathematical-`Int` idealisation, the `tsPadStart`
  model of JS `String.padStart`, list/string primitives). Those are
  JavaScript semantics, not dependency semantics.
- Inference must fail loudly (`unsupported`, exit 1) instead of
  guessing silently, and any proof that rests on an inferred library
  definition must state that assumption in its output/docs.

### Current state (principle implemented)

Library semantics are inferred by execution: `translator/src/libload.ts`
resolves installed packages (node_modules / Deno npm cache) and loads
their real JS; `translator/src/inferlib.ts` probes each imported function
with instrumented stubs, synthesises a term, and differentially verifies
it against the real function before the translator uses it. The former
hardcoded `pipe`/`juxt`/`join` definitions are gone. Known limits:
inference covers direct calls and one level of currying whose traces
synthesise to terms over inputs/arguments/literals; anything else is
rejected loudly. Proofs state that they rest on inferred definitions.

## Working pattern (diff-by-diff)

For each proposed change in a target project, in this order:

1. **Reproof first.** Extract the change's kernel and run reproof. If
   reproof cannot prove it yet, improve reproof (subset/inference —
   observing the no-hardcoding principle above) until the kernel proves
   or is rejected loudly with a reason. Never weaken the claim to fit.
2. **Then apply** the diff to the target project and run its tests.
3. **One diff at a time.** Present a single diff with its proof basis
   labelled (Lean-proven ∀ inputs / modulo inferred library definitions
   / exhaustive finite check + tests), and wait for go-ahead before the
   next diff or before committing reproof changes.
4. **Push after each diff** (user preference, 2026-12-11): commit and
   push both repos to `main` after each presented diff; verify the
   remote head afterwards.

## Correspondence audit — the kernel theorem is not the whole claim

A Lean proof shows equivalence *inside the subset* (pure `Int`/`Bool`/
`String`/tuples/lists). Real JS accepts inputs the subset cannot
express, and a checked kernel can still sit next to a broken rewrite
if the kernel↔code correspondence is incompletely stated. (Lesson,
gamla `filter`: the old `juxt(identity, f)` awaited promise-like
*elements*; the first direct loop didn't, and returned raw promises
plus leaked an unhandled rejection. The theorem was true; the
correspondence claim was wrong.)

Before applying any diff, probe the OLD implementation (replica in a
scratch differential script) for reachable JS behaviours outside the
kernel, and enumerate every excluded one in the kernel header:

- promise-like elements/results, then-only vs then/catch/finally
  thenables, nested promises, mixed sync/async returns per element
- call timing/order/count/`this`/argument count of user callbacks,
  incl. values read *before* any callback runs vs interleaved with it
- getters on `.length`/indices/`then` (access count *and* timing),
  sparse/holey inputs, array-like/string/typed-array inputs where the
  type signature says arrays, mutation of inputs during callbacks,
  shared/mutated intermediate structures (read timing across phases)
- sync throw vs async reject at each phase, error-object identity/
  first line, and errorBoundry-style suffix *counts* (locations
  inevitably move with code)
- unhandled-rejection side effects when a sync throw abandons
  earlier promises

Then write the differential old-vs-new checks covering those probes
*before* applying the diff where practical; a green test suite alone
is not evidence (gamla's 132 tests all passed on the buggy filter).

## Degenerate inputs — check before optimising

Audit empty/zero/NaN/negative/fractional/`Infinity` lengths and
counts in the old code. Optimisations must not silently change
nontermination (e.g. gamla `zip([])` looped forever via
`Math.min(...[]) = Infinity`) or other degenerate behaviour:
either preserve it or flag the intentional deviation explicitly in
the kernel header, the diff presentation, and the commit message.

## Comments

Target-source comments: short (≤ ~4 lines), stating only the
load-bearing invariant a future refactor must not break. Detailed
proven-vs-assumed correspondence belongs in reproof kernel headers,
not in target source. Any sentinel/internal marker (e.g. a `Symbol`
for "dropped element") gets a ≤2-line note at its definition saying
why no legitimate value can collide with it.
