const MAX_STORED_CASES = 50;
const CONV_KEY_SUFFIX_LEN = 24;

const convKey = (caseId: string, publicSignKey: string): string =>
  `${caseId}:${publicSignKey.slice(-CONV_KEY_SUFFIX_LEN)}`;

export const saveCaseIdList = (existing: string[], caseId: string): string[] => {
  if (caseId === "" || existing.includes(caseId)) return existing;
  return [caseId, ...existing].slice(0, MAX_STORED_CASES);
};

export const lookupConversation = (
  caseId: string,
  publicSignKey: string,
  getMapVal: (k: string) => string | null,
): string | null =>
  caseId !== "" && publicSignKey !== "" ? getMapVal(convKey(caseId, publicSignKey)) : null;
