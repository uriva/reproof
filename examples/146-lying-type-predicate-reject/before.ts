// A lying type predicate (`return true`) must NEVER cause unchecked narrowing of `x`.
function claimNonNull(x: string | null): x is string {
  return true;
}

export function unsafeLength(x: string | null): number {
  if (claimNonNull(x)) {
    return x.length;
  }
  return 0;
}
