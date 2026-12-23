// Switch statement over string literal union -> flat ternary chain.
// After: flat ternary chain with helper for the shortcut-dependent message.
type ValidationCode =
  | "needs-reset"
  | "already-locked"
  | "missing-input"
  | "unverified"
  | "invalid-order"
  | "source-mismatch";

const resetHint = (shortcutKey: string | null): string =>
  shortcutKey !== null
    ? `Press ${shortcutKey} to start again.`
    : "Start a new selection first.";

export function statusMessage(code: ValidationCode, shortcutKey: string | null): string {
  return code === "needs-reset"
    ? resetHint(shortcutKey)
    : code === "already-locked"
    ? "This item is already locked."
    : code === "missing-input"
    ? "Provide both start and end values."
    : code === "unverified"
    ? "Verify the saved state before continuing."
    : code === "invalid-order"
    ? "End value must not precede start value."
    : code === "source-mismatch"
    ? "Selected values come from different sources."
    : "";
}
