export function stamp(tag: string, now = Date.now()): string {
  return `${tag}:${String(now)}`;
}
