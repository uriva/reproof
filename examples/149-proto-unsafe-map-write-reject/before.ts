// Assigning to a plain `{}` with an unrestricted string key may mutate `__proto__`.
// Reproof must reject this loudly instead of equating it with a pure functional map.
export function setKey(key: string, val: number): Record<string, any> {
  const out: Record<string, any> = {};
  out[key] = val;
  return out;
}
