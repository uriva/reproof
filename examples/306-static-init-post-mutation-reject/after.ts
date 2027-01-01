const BASE_WEIGHTS = { a: 7, h: 1 };
const weightsByCode = new Uint8Array(128);

for (const [k, v] of Object.entries(BASE_WEIGHTS)) {
  weightsByCode[k.charCodeAt(0)] = v;
}

export function corrupt(i: number): void {
  weightsByCode[i] = 9;
}

export function readWeight(i: number): number {
  const v = weightsByCode[i];
  return v !== undefined ? v : 0;
}
