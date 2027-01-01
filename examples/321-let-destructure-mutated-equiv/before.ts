export interface CounterInput {
  base: number;
  delta: number;
}

export function computeTotal(input: CounterInput): number {
  let { base, delta } = input;
  base = base + delta;
  return base;
}
