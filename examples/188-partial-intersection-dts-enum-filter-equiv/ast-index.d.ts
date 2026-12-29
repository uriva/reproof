export { NodeTag } from "./ast-spec";
export * as AstNs from "./ast-spec";

export declare interface Reader {
  readText(node: unknown): string;
}

export declare interface RunnerCtx<M extends string, O extends readonly unknown[]> {
  id: M;
  configs: O;
  reader: Readonly<Reader>;
}
