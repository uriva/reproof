// Switch statement over string literal union -> flat ternary chain.
// Before: 6-branch switch statement with template literal.
type ValidationCode =
  | "needs-reset"
  | "already-locked"
  | "missing-input"
  | "unverified"
  | "invalid-order"
  | "source-mismatch";

export function statusMessage(code: ValidationCode, shortcutKey: string | null): string {
  switch (code) {
    case "needs-reset":
      return shortcutKey !== null
        ? `Press ${shortcutKey} to start again.`
        : "Start a new selection first.";
    case "already-locked":
      return "This item is already locked.";
    case "missing-input":
      return "Provide both start and end values.";
    case "unverified":
      return "Verify the saved state before continuing.";
    case "invalid-order":
      return "End value must not precede start value.";
    case "source-mismatch":
      return "Selected values come from different sources.";
    default:
      return "";
  }
}
