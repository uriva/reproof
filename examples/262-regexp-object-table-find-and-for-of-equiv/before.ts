export function matchAsset(name: string, ext: string): string {
  if (/^img[_-]/i.test(name) || /\.(?:png|jpg)$/i.test(ext)) return "image";
  if (/^snd[_-]/i.test(name)) return "audio";
  if (/^vid[_-]/i.test(name) || /\.mp4$/i.test(ext)) return "video";
  return "binary";
}
