enum Kind {
  A = "a",
  B = "b",
}

type Item = { kind: Kind.A; x: number } | { kind: Kind.B; y: string };

export function pickKind(u: Item, _Kind: { A: string }): number {
  if (u.kind === "a") return 1;
  return 2;
}
