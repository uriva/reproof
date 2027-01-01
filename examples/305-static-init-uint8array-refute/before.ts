const BASE_WEIGHTS = { a: 7, h: 1 };
const weightsByCode = new Uint8Array(128);

for (const [k, v] of Object.entries(BASE_WEIGHTS)) {
  const c = k.charCodeAt(0);
  weightsByCode[c] = v;
  weightsByCode[c - 32] = v;
}

export function readWeight(ch: string): number {
  return weightsByCode[ch.charCodeAt(0)] ?? 0;
}
