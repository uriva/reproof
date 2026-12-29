export let sharedLimit = 10;

export function bumpLimit(delta: number): void {
  sharedLimit += delta;
}
