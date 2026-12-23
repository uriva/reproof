// for-of loop with early return -> Array.reduce with nullish coalescing.
// Before: imperative for-of loop returning first non-null error.
export function firstError(
  items: number[],
  validate: (item: number) => string | null,
): string | null {
  for (const item of items) {
    const err = validate(item);
    if (err !== null) return err;
  }
  return null;
}
