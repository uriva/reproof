enum MixedEnum {
  A = 0,
  B = "b",
}

export function labelCode(x: MixedEnum): string {
  if (x === MixedEnum.A) return "zero";
  return "bee";
}
