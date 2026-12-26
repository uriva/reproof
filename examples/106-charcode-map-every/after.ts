// Inline charCodeAt loops -> library predicate combinators + slice/split/map/every + direct boolean return.
// After: Lean proof rests on inferred definitions of the imported library combinators.
import { anyjuxt, between, equals } from "gamla";

const isAlpha = anyjuxt(between(65, 91), between(97, 123));
const isDigit = between(48, 58);
const isIdentStart = anyjuxt(isAlpha, equals(95), equals(36));
const isIdentChar = anyjuxt(isIdentStart, isDigit);

export const isValidIdentifier = (name: string): boolean =>
  name !== "default" &&
  name.length > 0 &&
  isIdentStart(name.charCodeAt(0)) &&
  name.slice(1).split("").map((c) => c.charCodeAt(0)).every(isIdentChar);
