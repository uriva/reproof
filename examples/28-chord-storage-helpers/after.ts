export function saveProgress(
  next: string,
  strOf: (s: string) => string,
  setStored: (raw: string) => string,
): string[] {
  const raw = strOf(next);
  const stored = setStored(raw);
  return [stored, raw, next];
}

export function cacheEvents(
  storedId: string,
  derivedFrom: string,
  strOf: (s: string) => string,
  setStored: (raw: string) => string,
  computeDerived: (events: string) => string,
): string[] {
  const raw = strOf(storedId);
  const stored = setStored(raw);
  return [stored, raw, computeDerived(derivedFrom)];
}

export function storageShapes(
  next: string,
  fullEvents: string,
  emptyEvents: string,
  strOf: (s: string) => string,
  setStored: (raw: string) => string,
  computeDerived: (events: string) => string,
  sliceStored: (events: string) => string,
): string[][] {
  const saveShape = saveProgress(next, strOf, setStored);

  const savedReset = saveProgress(next, strOf, setStored);
  const resetShape = [savedReset[0], setStored("0"), savedReset[1], savedReset[2]];

  const savedMig = saveProgress(next, strOf, setStored);
  const evMig = cacheEvents(emptyEvents, emptyEvents, strOf, setStored, computeDerived);
  const migrateShape = [
    savedMig[0],
    setStored("0"),
    evMig[0],
    savedMig[1],
    savedMig[2],
    evMig[1],
    evMig[2],
  ];

  const recordShape = cacheEvents(fullEvents, fullEvents, strOf, setStored, computeDerived);
  const hydrateShape = cacheEvents(sliceStored(fullEvents), fullEvents, strOf, setStored, computeDerived);
  const clearShape = cacheEvents(emptyEvents, emptyEvents, strOf, setStored, computeDerived);

  return [saveShape, resetShape, migrateShape, recordShape, hydrateShape, clearShape];
}
