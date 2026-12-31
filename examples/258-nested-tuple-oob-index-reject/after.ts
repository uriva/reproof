export function readThird(pair: [number, [number, number]]): number {
  const [, , third] = pair;
  return third;
}
