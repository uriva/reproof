// Hermetic proof for talktime voiceProfiles.ts: removeVoiceProfileByCentroid + best-match search.
interface Profile {
  id: string;
  len: number;
  sim: number;
}

export function removeAndFindBest(
  profiles: Profile[],
  targetLen: number,
  removeThreshold: number,
): [Profile[], Profile | null] {
  const kept = targetLen === 0
    ? profiles
    : profiles.filter((p) => {
        if (p.len !== targetLen) return true;
        return p.sim < removeThreshold;
      });

  let best: Profile | null = null;
  for (const p of kept) {
    if (p.len === targetLen) {
      if (best === null) {
        best = p;
      } else if (p.sim > best.sim) {
        best = p;
      }
    }
  }
  return [kept, best];
}
