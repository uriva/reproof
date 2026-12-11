export function negateAsync(
  r: boolean | Promise<boolean>,
): boolean | Promise<boolean> {
  return isPromise(r) ? (r as Promise<boolean>).then((v) => !v) : !(r as boolean);
}
