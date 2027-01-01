function getMode(): "light" | "dark" {
  return "light";
}

function makeConfigFactory(): () => { theme: ReturnType<typeof getMode>; scale: number } {
  return () => ({ theme: "light", scale: 1 });
}

type DirectConfig = ReturnType<ReturnType<typeof makeConfigFactory>>;

const MODE_LABELS = {
  light: "L",
  dark: "D",
} as const;

export function formatThemeMode(cfg: DirectConfig): string {
  const theme: DirectConfig["theme"] = cfg.theme;
  return MODE_LABELS[theme];
}
