enum Kind {
  A = "a",
  B = "b",
}

type Item = { kind: Kind.A; x: number } | { kind: Kind.B; y: string };

export function pickKind(u: Item, Kind: { A: string }): number {
  if (u.kind === Kind.A) return 1;
  return 2;
}
