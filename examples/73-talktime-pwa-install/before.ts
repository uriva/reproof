// Hermetic proof for talktime pwaInstall.ts: triggerInstall inverted guard + TsAsync.
export async function triggerInstallFlow(
  hasPrompt: boolean,
  runPrompt: (x: number) => Promise<string>,
): Promise<string> {
  if (hasPrompt) {
    const outcome = await runPrompt(1);
    return outcome;
  }
  return "manual";
}
