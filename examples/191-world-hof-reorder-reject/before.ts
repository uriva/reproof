import { stepA, stepB } from "./steps";

export function findBothMatch(items: string[]): string | undefined {
  return items.find((item) => stepA(item) && stepB(item));
}
