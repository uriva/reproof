// Hermetic kernel for the gamla `min`/`max` key-caching rewrite
// (uriva/gamlajs, src/reduce.ts). The new loop caches the incumbent's
// key (bestKey) and the challenger's key from single key() calls, then
// compares the stored keys -- for two elements the `after` body.
// Stated assumptions, by inspection of the real diff: key is pure --
// for pure keys stored == recomputed in every comparison (the sync
// path drops from 4 calls/step to 1 challenger call/step after the
// first; the async path from 2/step to 1/step by caching the winner's
// resolved key). For impure/stateful keys call counts and therefore
// compared values observably change -- the intended cleanup, flagged.
// Tie rules preserved exactly: min replaces unless bestKey < challengerKey
// (ties -> challenger), max replaces iff bestKey < challengerKey
// (ties -> incumbent). Empty/singleton inputs call key zero times
// (incumbent key computed lazily inside the first step). Async keys:
// per-step Promise.all([bestKey, challengerKey]) then the remaining
// loop continues with resolved keys in .then (one fewer .then hop per
// async step than the old reduceHelper chaining; values/rejections
// identical). All of that plus xs mutation during key() is outside
// this 2-element pure kernel and covered by gamla differential checks.
export function smaller2(a: number, b: number): number {
  const ks = 0 - a;
  const kx = 0 - b;
  return (ks < kx) ? a : b;
}
