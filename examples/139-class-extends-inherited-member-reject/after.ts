class BaseCounter {
  protected baseOffset = 10;
}

export class SubCounter extends BaseCounter {
  private localDelta = 1;

  total(x: number): number {
    return this.baseOffset + this.localDelta + x;
  }
}
