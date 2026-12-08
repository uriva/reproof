const RANK_TITLES: [number, string, string][] = [
  [24, "Golden Ear Virtuoso", "👑"],
  [19, "Harmonic Master", "🧙‍♂️"],
  [15, "Studio Producer", "🎛️"],
  [12, "Fretboard Sleuth", "🎸"],
  [8, "Gigging Musician", "⚡"],
  [5, "Harmonic Scout", "🎯"],
  [3, "Acoustic Ear", "🎧"],
];

export function rankTitleBadge(level: number): string[] {
  const found = RANK_TITLES.find((entry) => level >= entry[0]);
  return found[0] > 0 ? [found[1], found[2]] : ["Ear Novice", "🌱"];
}
