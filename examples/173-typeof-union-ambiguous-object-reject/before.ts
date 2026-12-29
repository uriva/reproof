interface Box {
  label: string;
}

export function checkInput(input: Box | string[]): boolean {
  return typeof input === "object";
}
