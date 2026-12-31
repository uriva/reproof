type Pair = [number, number];
type SpanQuad = [number, number, number, number];

const blendPair = ([ax, ay]: Pair, [bx, by]: Pair, t: number): Pair => {
  return [ax + (bx - ax) * t, ay + (by - ay) * t];
};

export function splitSpan(
  x1: number,
  y1: number,
  x2: number,
  y2: number,
  x3: number,
  y3: number,
  t: number,
): [SpanQuad, SpanQuad] {
  const [m0x, m0y] = blendPair([x1, y1], [x2, y2], t);
  const [m1x, m1y] = blendPair([x2, y2], [x3, y3], t);
  const [cx, cy] = blendPair([m0x, m0y], [m1x, m1y], t);
  return [
    [x1, y1, m0x, m0y],
    [cx, cy, m1x, m1y],
  ];
}
