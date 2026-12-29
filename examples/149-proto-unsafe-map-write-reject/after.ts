export function setKey(key: string, val: number): Record<string, any> {
  const out: Record<string, any> = Object.create(null);
  out[key] = val;
  return out;
}
