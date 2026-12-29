import type { AstNs, RunnerCtx } from "./ast-index";
import { NodeTag } from "./ast-index";
import type { RuleConfigs } from "./helpers";
import { checkConfig, extractEntryLabel, extractNonRestLabel } from "./helpers";

export function pickActiveConfig<MsgId extends string>(
  ctx: Readonly<RunnerCtx<MsgId, RuleConfigs>>,
  container: AstNs.ContainerNode,
  params: AstNs.AnyItem[],
): RuleConfigs[number] | undefined {
  const paramNames = params
    .filter((item) => item.tag !== NodeTag.Rest)
    .map((item) => extractNonRestLabel(item, ctx.reader));

  return ctx.configs.find((cfg) => {
    if (!cfg.matchIf) return true;
    const entryNames = getEntries(container).map((item) =>
      extractEntryLabel(item, !!cfg.strict),
    );
    const labels = [...entryNames, ...paramNames];
    return checkConfig(cfg, labels);
  });
}

function getEntries(container: AstNs.ContainerNode): AstNs.EntryNode[] {
  return container.entries.filter(
    (item): item is AstNs.EntryNode => item.tag === NodeTag.Entry,
  );
}
