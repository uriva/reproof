export function pickTag(x: number) {
  if (x > 0) return x === 1 ? null : undefined;
  return "ok";
}
