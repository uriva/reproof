function identity<T extends { value: number }>(x: T): T {
  return x;
}

type UnboundRet = ReturnType<typeof identity>;

export function unwrapBox(box: UnboundRet): number {
  const v = box.value;
  return v + 0;
}
