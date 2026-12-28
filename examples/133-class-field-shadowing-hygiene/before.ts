// Hygienic class field desugaring: method parameter and local shadowing a field
// name must remain distinct from `this.<field>` in both Lean and JS fuzzing.
export class SessionGuard {
  private currentId: number = 0;
  private active: boolean = false;

  bump(nextId: number): void {
    const currentId = nextId + 1;
    this.currentId = currentId;
    this.active = true;
  }

  isCurrent(currentId: number): boolean {
    return this.currentId === currentId && this.active;
  }
}
