// Non-tuple List<T> array destructuring with trailing ...rest on .split().
export function parseRecord(raw: string): [string, string[]] {
  const parts = raw.split(",");
  return [parts[0] + ":" + parts[1], parts.slice(2)];
}
