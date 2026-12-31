type SpanQuad = [number, number, number, number];

export function splitSpan(
  x1: number,
  y1: number,
  x2: number,
  y2: number,
  x3: number,
  y3: number,
  t: number,
): [SpanQuad, SpanQuad] {
  const step = (a: number, b: number): number => a + (b - a) * t;
  const m0x = step(x1, x2);
  const m0y = step(y1, y2);
  const m1x = step(x2, x3);
  const m1y = step(y2, y3);
  const cx = step(m0x, m1x);
  const cy = step(m0y, m1y);
  const pair: [SpanQuad, SpanQuad] = [
    [x1, y1, m0x, m0y],
    [cx, cy, m1x, m1y],
  ];
  const [[a0, a1, a2, a3], second] = pair;
  return [
    [a0, a1, a2, a3],
    [second[0], second[1], second[2], second[3]],
  ];
}
