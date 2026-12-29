// Imported helper with side effect / throw so it is TsWorld-threaded.
export function checkItem(x: string): boolean {
  if (x === "__boom__") throw new Error("boom");
  return x.length > 0;
}
