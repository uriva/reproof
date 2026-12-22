// Hermetic proof for judge case-storage.ts: storage key, deduplicated id insert, and conversation lookup.
export function saveCaseIdList(existing: string[], caseId: string): string[] {
  if (caseId === "") return existing;
  if (!existing.includes(caseId)) {
    return [caseId, ...existing].slice(0, 50);
  }
  return existing;
}

export function lookupConversation(
  caseId: string,
  publicSignKey: string,
  getMapVal: (k: string) => string | null,
): string | null {
  if (caseId === "" || publicSignKey === "") return null;
  const k = `${caseId}:${publicSignKey.slice(-24)}`;
  const val = getMapVal(k);
  return val !== null ? val : null;
}
