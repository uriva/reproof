// Hermetic proof for best-face galeShapley.ts: rank calculation (indexOf >= -1) & partner preference.
export function galeShapleyDecisions(
  currentRank: number,
  newRank: number,
  userMatched: boolean,
  rawUserIdx: number,
  rawPartnerIdx: number,
): [boolean, number, number] {
  const uIdx = Math.max(-1, rawUserIdx);
  const pIdx = Math.max(-1, rawPartnerIdx);
  const prefers = newRank !== -1 && (currentRank === -1 || newRank < currentRank);

  let userRankForPartner = 1;
  let partnerRankForUser = 1;
  if (userMatched) {
    userRankForPartner = uIdx + 1;
    partnerRankForUser = pIdx + 1;
    if (userRankForPartner === 0) userRankForPartner = 1;
    if (partnerRankForUser === 0) partnerRankForUser = 1;
  }

  return [prefers, userRankForPartner, partnerRankForUser];
}
