export type CmpCode = -1 | 0 | 1;

export interface ParsedTag {
  major: number;
  minor: number;
}

export type TagInput = ParsedTag | string;

export interface BoxState {
  count: number;
}

export declare function normalizeTag(raw: string): string | null;
export declare function parseTag(raw: string): ParsedTag | null;
export declare function compareTag(a: TagInput, b: TagInput): CmpCode;
export declare function touchBox(box: BoxState): number;
export declare function touchInlineBox(box: { count: number }): number;
export declare function touchArr(arr: number[]): number;
