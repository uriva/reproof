export declare enum NodeTag {
  Entry = "Entry",
  Rest = "Rest",
  Container = "Container",
}

export declare interface BaseNode {
  tag: NodeTag;
  [meta: string]: unknown;
}

export declare interface EntryNode extends BaseNode {
  tag: NodeTag.Entry;
  key: string;
  [meta: string]: unknown;
}

export declare interface RestNode extends BaseNode {
  tag: NodeTag.Rest;
  restName: string;
  [meta: string]: unknown;
}

export declare type AnyItem = EntryNode | RestNode;

export declare interface ContainerWithEntries extends BaseNode {
  tag: NodeTag.Container;
  entries: EntryNode[];
}

export declare interface ContainerWithMixed extends BaseNode {
  tag: NodeTag.Container;
  entries: AnyItem[];
}

export declare type ContainerNode = ContainerWithEntries | ContainerWithMixed;
