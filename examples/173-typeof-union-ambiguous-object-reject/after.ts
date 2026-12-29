interface Box {
  label: string;
}

export function checkInput(input: Box | string[]): boolean {
  const isObj = typeof input === "object";
  return isObj;
}
