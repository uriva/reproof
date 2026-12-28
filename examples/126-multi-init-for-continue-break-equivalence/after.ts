export function countMatchingBeforeStop(text: string): number {
  let count = 0;
  for (let i = 0; i < text.length; i++) {
    const ch = text.charCodeAt(i);
    if (ch === 59) break;
    if (ch !== 32) {
      count++;
    }
  }
  return count;
}
