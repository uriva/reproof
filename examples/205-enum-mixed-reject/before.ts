enum MixedEnum {
  A = 0,
  B = "b",
}

export function labelCode(x: MixedEnum): string {
  return x === MixedEnum.A ? "zero" : "bee";
}
