// Pure refactor: helper inlined back into its single caller.
export function price(quantity: number): number {
  return quantity * 3 + 5;
}
