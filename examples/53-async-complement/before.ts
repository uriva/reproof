// Algebraic TsAsync: sync-or-promise complement equivalence.
export function negateAsync(
  r: boolean | Promise<boolean>,
): boolean | Promise<boolean> {
  if (isPromise(r)) {
    return (r as Promise<boolean>).then((v) => !v);
  }
  return !(r as boolean);
}
