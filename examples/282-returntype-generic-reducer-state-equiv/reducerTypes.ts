export type GenericAction = { type: string };

export type StateReducer<S = any, A extends GenericAction = GenericAction> = (
  state: S | undefined,
  action: A,
) => S;
