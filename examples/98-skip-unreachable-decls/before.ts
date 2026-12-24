// Unrelated top-level declarations elsewhere in the module should not block
// proving a pure function that does not reference them.
export type Box<T> = { value: T };

export interface Container<T> {
  items: T[];
  size(): number;
}

class BaseWidget {
  id: number;
  constructor(id: number) {
    this.id = id;
  }
}

export class SubWidget extends BaseWidget {
  label: string;
  constructor(id: number, label: string) {
    super(id);
    this.label = label;
  }
}

export function formatItem(value: string): string;
export function formatItem(value: number): string;
export function formatItem(value: string | number): string {
  return String(value);
}

const [firstTag, secondTag] = ["alpha", "beta"];

export function normalizeLabel(name: string, fallback: string): string {
  if (name === "") {
    return fallback;
  }
  return name.toLowerCase();
}

export default { firstTag, secondTag };
