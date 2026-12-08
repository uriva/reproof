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
