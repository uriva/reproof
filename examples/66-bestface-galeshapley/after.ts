const rankIn = (idx: number): number => Math.max(1, idx + 1);

const prefersNewProposer = (currentRank: number, newRank: number): boolean =>
  newRank !== -1 && (currentRank === -1 || newRank < currentRank);

export const galeShapleyDecisions = (
  currentRank: number,
  newRank: number,
  userMatched: boolean,
  rawUserIdx: number,
  rawPartnerIdx: number,
): [boolean, number, number] => [
  prefersNewProposer(currentRank, newRank),
  userMatched ? rankIn(Math.max(-1, rawUserIdx)) : 1,
  userMatched ? rankIn(Math.max(-1, rawPartnerIdx)) : 1,
];
