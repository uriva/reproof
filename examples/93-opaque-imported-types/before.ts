// Imported type-only names act as opaque types when passed through containers without field inspection.
import type { PendingItem } from './pending-item.js';

export interface IPanelSession {
  readonly draft: Readonly<{ pending: readonly PendingItem[] }> | null;
}

export interface ITabId {
  readonly id: string;
}

export type EditorPanel = Readonly<{
  id: string;
  session: IPanelSession | null;
}>;

export class PanelLeaveGuard {
  constructor(private readonly options: Readonly<{ panel: EditorPanel }>) {}

  canLeave(currentTab: ITabId): boolean {
    return this.pendingItemsOn(currentTab).length === 0;
  }

  pendingItemsOn(tab: ITabId): readonly PendingItem[] {
    const session = this.sessionOf(tab);
    return session?.draft?.pending ?? [];
  }

  private sessionOf(tab: ITabId): IPanelSession | null {
    return this.options.panel.id === tab.id ? this.options.panel.session : null;
  }
}
