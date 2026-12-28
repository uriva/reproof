// Buggy refactor: accidentally compares parameter `currentId` against itself
// instead of `this.currentId`. Must be refuted as non-equivalent!
export class SessionGuard {
  private currentId: number = 0;
  private active: boolean = false;

  bump(nextId: number): void {
    this.currentId = nextId;
    this.active = true;
  }

  isCurrent(currentId: number): boolean {
    return currentId === currentId && this.active;
  }
}
