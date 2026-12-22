interface Box {
  cx: number;
  cy: number;
  halfW: number;
  halfH: number;
  blend: number;
  elevation: number;
}

const MIN_BLEND = 1;

export const boxElevation = (
  x: number,
  y: number,
  { cx, cy, halfW, halfH, blend, elevation }: Box,
): number =>
  Math.max(Math.abs(x - cx) - halfW, 0) >= Math.max(MIN_BLEND, blend) ||
  Math.max(Math.abs(y - cy) - halfH, 0) >= Math.max(MIN_BLEND, blend)
    ? 0
    : elevation;
