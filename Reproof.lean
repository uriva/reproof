/-
  reproof — prove a TypeScript commit is a pure refactor.

  This module is a placeholder for the (small) hand-written Lean side of the
  project. The equivalence proofs themselves are generated per-check by the
  TypeScript translator in `translator/` and written to `generated/`.
  See README.md.
-/
namespace Reproof

/-- The version string, for `#eval` demos. -/
def versionString : String := "reproof 0.1.0 (Lean v4.36.0, TS subset: pure Int/Bool)"

end Reproof
