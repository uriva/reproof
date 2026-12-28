// Soundness regression test: dropping `this.` when a parameter shadows a field
// name MUST be refuted (before checks `this.currentId === currentId`).
export class SessionGuard {
  private currentId: number = 0;
  private active: boolean = false;

  bump(nextId: number): void {
    this.currentId = nextId;
    this.active = true;
  }

  isCurrent(currentId: number): boolean {
    return this.currentId === currentId && this.active;
  }
}
