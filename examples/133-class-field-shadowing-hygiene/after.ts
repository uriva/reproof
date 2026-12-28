// Equivalent refactor: reorder conjunction and equality operands while
// parameter `currentId` still shadows `this.currentId`.
export class SessionGuard {
  private currentId: number = 0;
  private active: boolean = false;

  bump(nextId: number): void {
    const currentId = nextId + 1;
    this.currentId = currentId;
    this.active = true;
  }

  isCurrent(currentId: number): boolean {
    return this.active && currentId === this.currentId;
  }
}
