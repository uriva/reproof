const ASSET_RULES = [
  { kind: "image", re: /^img[_-]/i, alt: /\.(?:png|jpg)$/i },
  { kind: "audio", re: /^snd[_-]/i, alt: null },
  { kind: "video", re: /^vid[_-]/i, alt: /\.mp4$/i },
];

export function matchAsset(name: string, ext: string): string {
  return (
    ASSET_RULES.find((rule) => rule.re.test(name) || (rule.alt !== null && rule.alt.test(ext)))
      ?.kind ?? "binary"
  );
}
