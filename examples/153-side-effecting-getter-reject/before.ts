let readCount = 0;

export class StatefulBox {
  private value = 1;

  public get nextValue(): number {
    readCount += 1;
    return this.value + readCount;
  }
}

export function readTwice(box: StatefulBox): number {
  return box.nextValue + box.nextValue;
}
