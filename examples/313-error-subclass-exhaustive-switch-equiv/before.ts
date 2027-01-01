import { ExhaustiveCaseError } from "./errors";

export type Priority = "low" | "medium" | "high";

export function priorityScore(level: Priority): number {
  switch (level) {
    case "low":
      return 1;
    case "medium":
      return 5;
    case "high":
      return 10;
    default:
      throw new ExhaustiveCaseError(level);
  }
}
