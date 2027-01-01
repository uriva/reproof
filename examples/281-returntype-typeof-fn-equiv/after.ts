function makeBounds(w: number, h: number): { width: number; height: number } {
  return { width: w, height: h };
}

const makeOffset = (dx: number, dy: number): { dx: number; dy: number } => ({ dx, dy });

type BoxBounds = ReturnType<typeof makeBounds>;
type BoxOffset = ReturnType<typeof makeOffset>;
type Padding = ReturnType<() => { padX: number; padY: number }>;

export function summarizeBounds(bounds: BoxBounds, offset: BoxOffset, padding: Padding): number {
  return (bounds.width + bounds.height) + (offset.dx + offset.dy) + (padding.padX + padding.padY);
}
