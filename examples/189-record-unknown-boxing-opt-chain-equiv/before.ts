import type { NoticeCard, NoticeInput } from "./types";

const makeTextBlock = (body: string): Record<string, unknown> => ({
  tag: "text",
  body,
});

const makeSeparator = (): Record<string, unknown> => ({
  tag: "divider",
});

export function buildNoticeCard(input: NoticeInput): NoticeCard {
  const detail = input.detail;
  const prompt = input.prompt;
  const lines: string[] = [];

  if (input.kind === "alert" && detail?.category) {
    lines.push(`Category: ${detail.category}`);
  }
  if (detail?.summary) {
    lines.push(`Summary: ${detail.summary}`);
  }
  if (input.prompt?.batch) {
    lines.push(`Batch: ${input.prompt.batch.length}`);
  }

  return {
    header: {
      title: {
        tag: "plain",
        body: input.kind === "alert" ? "Alert" : "Prompt",
      },
      urgent: input.kind === "alert",
      priority: input.kind === "alert" ? 1 : 2,
    },
    sections: [
      ...(lines.length ? [makeTextBlock(lines.join("\n"))] : []),
      ...(input.kind === "alert" && detail?.summary?.trim()
        ? [makeSeparator(), makeTextBlock(detail.summary.trim())]
        : []),
      ...(prompt?.choices?.length
        ? [
            makeSeparator(),
            makeTextBlock(
              prompt.choices
                .map((c, idx) =>
                  c.note?.trim()
                    ? `${idx + 1}. ${c.label} - ${c.note.trim()}`
                    : `${idx + 1}. ${c.label}`,
                )
                .join("\n"),
            ),
          ]
        : []),
      makeTextBlock(input.title),
    ],
  };
}
