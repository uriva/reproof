import { tagStrict } from "./helperBefore";

// Transitive dependency change under an abstracted throwing helper must trigger hash mismatch.
export function tagAll(items: string[]): string[] {
  return items.map((item) => tagStrict(item));
}
