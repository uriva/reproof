// Hermetic kernel for the saveProgress/cacheEvents extractions in chord-ear
// local-stats. Storage and cache mutation are modelled functionally: each
// shape returns the list of per-destination final values (stored progress,
// stored legacy-best, progress cache raw/value, stored events, events cache
// raw, derived state), so the kernel proves final-component equality for
// arbitrary strOf (= JSON.stringify), setStored (the value setStorageItem
// stores; its quota-error swallowing is the same helper in both versions),
// sliceStored (= events.slice(-MAX_STORED_EVENTS), universally quantified)
// and computeDerived (= computeDerivedState, universally quantified).
// Shapes: save (markComboLearned/saveLevel/hydrate progress writes),
// resetProgress (progress write + legacy-best "0"), migrateProgressionIfNeeded
// (fresh progress + legacy-best + empty events), recordAttempt events write,
// hydrateFromCloud events write, resetProgress(clearHistory) events write.
// Extraction assumptions, stated:
// - Components are final values per destination, not write order: reset and
//   migrate move the legacy-best/events writes after the cache assignments
//   in the new code. The writes touch distinct keys/fields, nothing reads
//   between them, and the unchanged notify() calls sit outside these
//   sequences, so the reorder is unobservable (the ∀ proof below is exactly
//   this final-component equality).
// - migrate wrote the literal "[]" and stringified DEFAULT_PROGRESS while
//   caching a {...DEFAULT_PROGRESS} copy; modelled here as strOf(emptyEvents)
//   and the same `next` id. JSON.stringify([]) === "[]" and
//   JSON.stringify({...x}) === JSON.stringify(x) are JS semantics (verified
//   by execution), and the copy's distinct identity is unobservable because
//   the cached value is only read by field.
// - cacheEvents' derivedFrom default (= stored) is modelled by passing the
//   same id at the record/clear/migrate sites; hydrate's distinct pair
//   (sliced stored, full derived) is preserved explicitly.
export function storageShapes(
  next: string,
  fullEvents: string,
  emptyEvents: string,
  strOf: (s: string) => string,
  setStored: (raw: string) => string,
  computeDerived: (events: string) => string,
  sliceStored: (events: string) => string,
): string[][] {
  const raw1 = strOf(next);
  const stored1 = setStored(raw1);
  const saveShape = [stored1, raw1, next];

  const raw2 = strOf(next);
  const storedP2 = setStored(raw2);
  const storedB2 = setStored("0");
  const resetShape = [storedP2, storedB2, raw2, next];

  const raw3 = strOf(next);
  const storedP3 = setStored(raw3);
  const storedB3 = setStored("0");
  const storedE3 = setStored(strOf(emptyEvents));
  const migrateShape = [
    storedP3,
    storedB3,
    storedE3,
    raw3,
    next,
    strOf(emptyEvents),
    computeDerived(emptyEvents),
  ];

  const raw4 = strOf(fullEvents);
  const stored4 = setStored(raw4);
  const recordShape = [stored4, raw4, computeDerived(fullEvents)];

  const sliced = sliceStored(fullEvents);
  const raw5 = strOf(sliced);
  const stored5 = setStored(raw5);
  const hydrateShape = [stored5, raw5, computeDerived(fullEvents)];

  const raw6 = strOf(emptyEvents);
  const stored6 = setStored(raw6);
  const clearShape = [stored6, raw6, computeDerived(emptyEvents)];

  return [saveShape, resetShape, migrateShape, recordShape, hydrateShape, clearShape];
}
