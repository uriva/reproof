// Type-erasure fast-path: inlining single-use interfaces in an effectful/DOM class
// emits byte-for-byte identical JavaScript and is proven without Lean translation.
export interface IConfirmPrompt {
  confirm(message: string): Promise<boolean>;
}

export interface IToastSink {
  show(text: string): void;
}

type SaveDeps = Readonly<{
  prompt: IConfirmPrompt;
  toast: IToastSink;
}>;

export class SaveController {
  constructor(private readonly deps: SaveDeps) {}

  async save(name: string): Promise<boolean> {
    if (!(await this.deps.prompt.confirm(`Save ${name}?`))) return false;
    try {
      this.deps.toast.show(`Saved ${name}`);
      return true;
    } catch {
      return false;
    }
  }
}
