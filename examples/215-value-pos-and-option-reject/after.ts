interface FlagBox {
  ok: boolean;
}

export function isNotOk(x: FlagBox | null): boolean {
  return x === null || !x.ok;
}
