interface Face {
  id: string;
  rating: number;
  wins: number;
  losses: number;
  comparisonsCount: number;
}

const mergeRemoteFaces = (
  prevFaces: Face[],
  lookupRemote: (id: string) => Face | null,
): Face[] =>
  prevFaces.map((f) => {
    const remote = lookupRemote(f.id);
    return remote !== null
      ? {
          ...f,
          rating: remote.rating !== 0 ? remote.rating : f.rating,
          comparisonsCount: remote.comparisonsCount !== 0 ? remote.comparisonsCount : f.comparisonsCount,
          wins: remote.wins !== 0 ? remote.wins : f.wins,
          losses: remote.losses !== 0 ? remote.losses : f.losses,
        }
      : f;
  });

const applyVoteToFaces = (
  prev: Face[],
  winnerId: string,
  loserId: string,
  newWinnerRating: number,
  newLoserRating: number,
): Face[] =>
  prev.map((f) =>
    f.id === winnerId
      ? { ...f, rating: newWinnerRating, wins: f.wins + 1, comparisonsCount: f.comparisonsCount + 1 }
      : f.id === loserId
        ? { ...f, rating: newLoserRating, losses: f.losses + 1, comparisonsCount: f.comparisonsCount + 1 }
        : f,
  );

export const mergeAndVote = (
  prevFaces: Face[],
  lookupRemote: (id: string) => Face | null,
  winnerId: string,
  loserId: string,
  newWinnerRating: number,
  newLoserRating: number,
): Face[] =>
  applyVoteToFaces(
    mergeRemoteFaces(prevFaces, lookupRemote),
    winnerId,
    loserId,
    newWinnerRating,
    newLoserRating,
  );
