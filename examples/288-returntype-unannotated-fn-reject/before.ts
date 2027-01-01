const makeBox = (x: number) => ({ value: x });

type InferredBox = ReturnType<typeof makeBox>;

export function readField(box: InferredBox): number {
  return box.value;
}
