class BaseCalc {
  compute(x: number): number {
    return x + 1;
  }
}

export class SubCalc extends BaseCalc {
  compute(x: number): number {
    return super.compute(x) * 2;
  }
}
