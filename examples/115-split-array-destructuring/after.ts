// Refactored using array destructuring and ...rest directly on .split().
export function parseRecord(raw: string): [string, string[]] {
  const [first, second, ...rest] = raw.split(",");
  return [first + ":" + second, rest];
}
