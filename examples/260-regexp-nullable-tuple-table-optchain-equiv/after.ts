type Category =
  | "signal"
  | "mask"
  | "paste"
  | "silk"
  | "outline"
  | "drill"
  | "notes"
  | "mesh"
  | "keepout"
  | "thermal"
  | "zone"
  | "guide"
  | "other";

const CATEGORY_RULES: readonly (readonly [Category, RegExp | null, RegExp | null])[] = [
  ["signal", /^sig[_-]/i, /\.sig$/i],
  ["mask", null, /\.msk$/i],
  ["paste", /^pst[_-]/i, null],
  ["silk", /^slk[_-]/i, /\.slk$/i],
  ["outline", null, /\.out$/i],
  ["drill", /^drl[_-]/i, null],
  ["notes", /^doc[_-]/i, /\.txt$/i],
  ["mesh", null, /\.msh$/i],
  ["keepout", /^ko[_-]/i, null],
  ["thermal", /^thm[_-]/i, /\.thm$/i],
  ["zone", null, /\.zn$/i],
  ["guide", /^gd[_-]/i, null],
];

export function detectCategory(name: string, ext: string): Category {
  for (const [category, nameRe, extRe] of CATEGORY_RULES) {
    if (nameRe?.test(name) || extRe?.test(ext)) return category;
  }
  return "other";
}
