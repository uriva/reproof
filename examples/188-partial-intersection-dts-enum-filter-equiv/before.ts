import type { AstNs, RunnerCtx } from "./ast-index";
import { NodeTag } from "./ast-index";
import type { RuleConfigs } from "./helpers";
import { extractEntryLabel, extractNonRestLabel } from "./helpers";

export function pickActiveConfig<MsgId extends string>(
  ctx: Readonly<RunnerCtx<MsgId, RuleConfigs>>,
  container: AstNs.ContainerNode,
  params: AstNs.AnyItem[],
): RuleConfigs[number] | undefined {
  const paramNames = params
    .filter((item) => item.tag !== NodeTag.Rest)
    .map((item) => extractNonRestLabel(item, ctx.reader));

  return ctx.configs.find((cfg) => matchesLocal(cfg, container, paramNames));
}

function matchesLocal(
  cfg: RuleConfigs[number],
  container: AstNs.ContainerNode,
  paramNames: string[],
): boolean {
  if (!cfg.matchIf) return true;
  const entryNames = container.entries
    .filter((item): item is AstNs.EntryNode => item.tag === NodeTag.Entry)
    .map((item) => extractEntryLabel(item, !!cfg.strict));
  const labels = [...entryNames, ...paramNames];
  const p = cfg.matchIf.prefix;
  if (!p) return true;
  return labels.every((lbl) => lbl.startsWith(p));
}
