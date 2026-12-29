import type { AstNs, Reader } from "./ast-index";

export interface CommonBag<T> {
  extraTag?: T;
  custom?: unknown;
}

export type RuleConfigs = Partial<
  {
    matchIf: {
      prefix?: string;
    };
    strict: boolean;
  } & CommonBag<string>
>[];

export function extractEntryLabel(
  item: AstNs.EntryNode,
  strict: boolean,
): string {
  const txt = String(item.key);
  return strict ? txt.trim() : txt;
}

export function extractNonRestLabel(
  item: Exclude<AstNs.AnyItem, AstNs.RestNode>,
  reader: Reader,
): string {
  return reader.readText(item);
}

export function checkConfig(
  cfg: { matchIf?: { prefix?: string } },
  labels: string[],
): boolean {
  if (!cfg.matchIf) return true;
  const p = cfg.matchIf.prefix;
  if (!p) return true;
  return labels.every((lbl) => lbl.startsWith(p));
}
