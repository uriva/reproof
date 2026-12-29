export function checkNotArray(s: ReadonlySet<string>): boolean {
  const box = { inner: new Set<string>(["a", "b"]) };
  return Array.isArray(s) || Array.isArray(box.inner);
}
