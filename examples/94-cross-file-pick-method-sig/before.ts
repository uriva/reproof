// Cross-file Pick<Class, K> + method-signature calls + class-field arrow refactor.
import type { MessageFormatter } from "./types.js";

export class StatusBanner {
  constructor(private readonly fmt: Pick<MessageFormatter, "emptyLabel" | "filteredLabel">) {}

  summary(isFiltered: boolean, itemCount: number): string {
    if (isFiltered) {
      return this.fmt.filteredLabel(itemCount);
    }
    return this.fmt.emptyLabel(itemCount);
  }
}
