import { BaseMeter } from "./base-meter.js";

export class StepMeter extends BaseMeter<string> {
  private bonus: number = 2;

  public total(x: number): number {
    return this.bonus + this.baseOffset + x;
  }
}
