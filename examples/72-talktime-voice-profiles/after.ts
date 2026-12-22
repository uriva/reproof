interface Profile {
  id: string;
  len: number;
  sim: number;
}

const removeMatching = (profiles: Profile[], targetLen: number, threshold: number): Profile[] =>
  targetLen === 0
    ? profiles
    : profiles.filter(({ len, sim }) => len !== targetLen || sim < threshold);

const findBestMatch = (profiles: Profile[], targetLen: number): Profile | null =>
  profiles
    .filter(({ len }) => len === targetLen)
    .reduce<Profile | null>(
      (best: Profile | null, p: Profile): Profile | null =>
        best === null ? p : p.sim > best.sim ? p : best,
      null,
    );

export const removeAndFindBest = (
  profiles: Profile[],
  targetLen: number,
  removeThreshold: number,
): [Profile[], Profile | null] => {
  const kept = removeMatching(profiles, targetLen, removeThreshold);
  return [kept, findBestMatch(kept, targetLen)];
};
