const TABLE = Object.assign(Object.create(null), { a: "1", b: "2" }) as { a: string; b: string };

export function checkKey(k: string): boolean {
  return typeof TABLE[k] === "string" || TABLE[k] === "x";
}
