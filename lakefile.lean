import Lake

open Lake DSL

package reproof where
  version := v!"0.1.0"

@[default_target]
lean_lib Reproof where
  -- The library itself is intentionally tiny: reproof's Lean output is
  -- generated, self-contained files (one equivalence theorem per check),
  -- produced by the translator and checked with `lean`, not built as a lib.
