declare class BaseCounter {
  protected baseOffset: number;
}

export class SubCounter extends BaseCounter {
  private localDelta = 1;

  total(x: number): number {
    return x + this.localDelta + this.baseOffset;
  }
}
