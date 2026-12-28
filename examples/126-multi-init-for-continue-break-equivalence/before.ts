// Multi-initializer `for (let i = 0, len = text.length; i < len; i++)` with `continue` and `break`.
export function countMatchingBeforeStop(text: string): number {
  let count = 0;
  for (let i = 0, len = text.length; i < len; i++) {
    const ch = text.charCodeAt(i);
    if (ch === 32) continue;
    if (ch === 59) break;
    count++;
  }
  return count;
}
