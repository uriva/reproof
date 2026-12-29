export abstract class BaseMeter<E = unknown> {
  protected baseOffset: number = 10;

  protected applyBase(n: number): number {
    return n + this.baseOffset;
  }
}
