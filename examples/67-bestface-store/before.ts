// Hermetic proof for best-face useFaceStore.ts: mergeRemoteFaces + applyVoteToFaces.
interface Face {
  id: string;
  rating: number;
  wins: number;
  losses: number;
  comparisonsCount: number;
}

export function mergeAndVote(
  prevFaces: Face[],
  lookupRemote: (id: string) => Face | null,
  winnerId: string,
  loserId: string,
  newWinnerRating: number,
  newLoserRating: number,
): Face[] {
  const merged = prevFaces.map((f) => {
    const remote = lookupRemote(f.id);
    if (remote !== null) {
      return {
        ...f,
        rating: remote.rating !== 0 ? remote.rating : f.rating,
        comparisonsCount: remote.comparisonsCount !== 0 ? remote.comparisonsCount : f.comparisonsCount,
        wins: remote.wins !== 0 ? remote.wins : f.wins,
        losses: remote.losses !== 0 ? remote.losses : f.losses,
      };
    }
    return f;
  });

  return merged.map((f) => {
    if (f.id === winnerId) {
      return {
        ...f,
        rating: newWinnerRating,
        wins: f.wins + 1,
        comparisonsCount: f.comparisonsCount + 1,
      };
    }
    if (f.id === loserId) {
      return {
        ...f,
        rating: newLoserRating,
        losses: f.losses + 1,
        comparisonsCount: f.comparisonsCount + 1,
      };
    }
    return f;
  });
}
