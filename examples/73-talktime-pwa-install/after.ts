export const triggerInstallFlow = async (
  hasPrompt: boolean,
  runPrompt: (x: number) => Promise<string>,
): Promise<string> => {
  if (!hasPrompt) return "manual";
  return await runPrompt(1);
};
