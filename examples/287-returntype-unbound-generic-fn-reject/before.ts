function identity<T extends { value: number }>(x: T): T {
  return x;
}

type UnboundRet = ReturnType<typeof identity>;

export function unwrapBox(box: UnboundRet): number {
  return box.value;
}
