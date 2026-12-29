export function riskyParse(raw: string): number {
  const re = new RegExp("^\\d+$");
  if (!re.test(raw)) {
    throw new Error("invalid");
  }
  return raw.length;
}
