function keepText<T extends string>(v: T): T {
  return v;
}

export function badConstraintCall(n: number): number {
  return keepText(n);
}
