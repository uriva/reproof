export function isObj(x: EventListener | string): boolean {
  return typeof x === "object";
}
