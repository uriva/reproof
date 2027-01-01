const BASE_WEIGHTS = { a: 7 };
const weightsByCode = new Uint8Array(16);

for (const [k, v] of Object.entries(BASE_WEIGHTS)) {
  weightsByCode[k.charCodeAt(0)] = v;
}

export function readWeight(i: number): number {
  const v = weightsByCode[i];
  return v !== undefined ? v : 0;
}
