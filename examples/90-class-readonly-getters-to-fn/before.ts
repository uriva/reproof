// Level 1+ class + getter elimination: readonly constructor fields + private getters -> plain function.
interface Bounds {
  lo: number;
  hi: number;
}

export class ClampedRange {
  constructor(
    private readonly defaultHi: number,
    private readonly ext: Bounds | null,
  ) {}

  private get minBound(): number {
    return this.ext?.lo ?? 0;
  }

  private get maxBound(): number {
    return this.ext?.hi ?? this.defaultHi;
  }

  nearest(value: number): number {
    return Math.min(this.maxBound, Math.max(this.minBound, value));
  }
}
