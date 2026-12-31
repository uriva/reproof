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

export function detectCategory(name: string, ext: string): Category {
  if (/^sig[_-]/i.test(name) || /\.sig$/i.test(ext)) return "signal";
  if (/\.msk$/i.test(ext)) return "mask";
  if (/^pst[_-]/i.test(name)) return "paste";
  if (/^slk[_-]/i.test(name) || /\.slk$/i.test(ext)) return "silk";
  if (/\.out$/i.test(ext)) return "outline";
  if (/^drl[_-]/i.test(name)) return "drill";
  if (/^doc[_-]/i.test(name) || /\.txt$/i.test(ext)) return "notes";
  if (/\.msh$/i.test(ext)) return "mesh";
  if (/^ko[_-]/i.test(name)) return "keepout";
  if (/^thm[_-]/i.test(name) || /\.thm$/i.test(ext)) return "thermal";
  if (/\.zn$/i.test(ext)) return "zone";
  if (/^gd[_-]/i.test(name)) return "guide";
  return "other";
}
