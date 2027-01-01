type NullableFactory<T, Tag = string> = (tag: Tag) => T | undefined;
type SwapPairFactory<A, B> = () => [B, A];

interface CallableSelector<S> {
  (seed: number): S;
}

declare const makeCount: NullableFactory<number>;
declare const makePair: SwapPairFactory<string, number>;
declare const pickInfo: CallableSelector<{ weight: number }>;

type MaybeCount = ReturnType<typeof makeCount>;
type SwappedPair = ReturnType<typeof makePair>;
type WeightInfo = ReturnType<typeof pickInfo>;

export function readItemOrDefault(count: MaybeCount, pair: SwappedPair, info: WeightInfo): number {
  const first = pair[0];
  const bonus = info.weight;
  return (count !== undefined ? count : 0) + first + bonus;
}
