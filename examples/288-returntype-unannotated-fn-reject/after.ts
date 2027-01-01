const makeBox = (x: number) => ({ value: x });

type InferredBox = ReturnType<typeof makeBox>;

export function readField(box: InferredBox): number {
  const v = box.value;
  return v + 0;
}
