// for-of loop with early return -> Array.reduce with nullish coalescing.
// After: declarative reduce with nullish coalescing.
export function firstError(
  items: number[],
  validate: (item: number) => string | null,
): string | null {
  return items.reduce<string | null>(
    (acc, item) => acc ?? validate(item),
    null,
  );
}
