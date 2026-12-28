// Negative soundness test: `any` may hold falsy primitives (0, "", false),
// so replacing `if (!x)` with dropping the check or `x == null` must be rejected.
export function unwrapValue<T>(x: any): T {
  if (!x) {
    throw new Error("missing");
  }
  return x as T;
}
