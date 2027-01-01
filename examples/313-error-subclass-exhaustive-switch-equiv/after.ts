import { ExhaustiveCaseError } from "./errors";

export type Priority = "low" | "medium" | "high";

export function priorityScore(level: Priority): number {
  if (level === "low") return 1;
  if (level === "medium") return 5;
  if (level === "high") return 10;
  throw new ExhaustiveCaseError(level);
}
