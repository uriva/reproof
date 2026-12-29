declare class BaseCalc {
  compute(x: number): number;
}

export class SubCalc extends BaseCalc {
  compute(x: number): number {
    return 2 * super.compute(x);
  }
}
