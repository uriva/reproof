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
  const mode: ReturnType<typeof getMode> = cfg.theme;
  const label = MODE_LABELS[mode];
  return label;
}
