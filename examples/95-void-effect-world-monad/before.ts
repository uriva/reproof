// Effect-trace monad (TsWorld -> TsWorld) proves void-returning control-flow refactors
// preserve exact call order, call count, and arguments for all external handlers.
export interface IHandlers {
  onSave(code: number): void;
  onCancel(): void;
  onCleanup(): void;
}

export class DialogActions {
  constructor(private readonly handlers: IHandlers) {}

  finish(shouldSave: boolean, code: number): void {
    if (shouldSave) {
      this.handlers.onSave(code);
      this.handlers.onCleanup();
      return;
    }
    this.handlers.onCancel();
    this.handlers.onCleanup();
  }
}
