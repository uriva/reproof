// Shared types for example 94 (cross-file Pick<Class, K> and interface resolution).
export class MessageFormatter {
  emptyLabel(count: number): string {
    return count === 0 ? "Empty" : `${count} items`;
  }

  filteredLabel(count: number): string {
    return `${count} filtered`;
  }
}

export interface IViewIdentity {
  readonly id: string;
}
