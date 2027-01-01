export interface CounterInput {
  base: number;
  delta: number;
}

export function computeTotal(input: CounterInput): number {
  return input.base + input.delta;
}
