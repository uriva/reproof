const TABLE = Object.assign(Object.create(null), { a: "1", b: "2" }) as { a: string; b: string };

export function checkKey(k: string): boolean {
  return TABLE[k] === "x" || true;
}
