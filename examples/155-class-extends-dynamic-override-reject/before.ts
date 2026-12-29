class BaseProcessor {
  protected weight(n: number): number {
    return n + 1;
  }

  protected run(n: number): number {
    return this.weight(n) * 2;
  }
}

export class CustomProcessor extends BaseProcessor {
  protected weight(n: number): number {
    return n + 5;
  }

  public compute(n: number): number {
    return this.run(n);
  }
}
