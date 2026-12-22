// Hermetic proof for judge alice-and-bot.ts & judge-prompt.ts: async attachment upload & section formatting.
export async function sendBrief(
  hasImage: boolean,
  upload: (x: number) => Promise<number>,
  send: (attachments: number[]) => Promise<number>,
): Promise<number> {
  const attachments: number[] = [];
  if (hasImage) {
    const uploaded = await upload(1);
    if (uploaded >= 0) {
      attachments.push(uploaded);
    }
  }
  return await send(attachments);
}
