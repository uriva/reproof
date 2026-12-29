import { stepA, stepB } from "./steps";

// UNSOUND reorder of world-threaded calls inside `.find()`.
export function findBothMatch(items: string[]): string | undefined {
  return items.find((item) => stepB(item) && stepA(item));
}
