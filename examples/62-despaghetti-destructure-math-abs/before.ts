// Rules 004, 008, 012, 017: Math.abs + destructured params + guard (from sampleTerrainHeight).
interface Box {
  cx: number;
  cy: number;
  halfW: number;
  halfH: number;
  blend: number;
  elevation: number;
}

export function boxElevation(x: number, y: number, f: Box): number {
  const dx = Math.max(Math.abs(x - f.cx) - f.halfW, 0);
  const dy = Math.max(Math.abs(y - f.cy) - f.halfH, 0);
  const blend = Math.max(1, f.blend);
  if (dx >= blend || dy >= blend) {
    return 0;
  }
  return f.elevation;
}
