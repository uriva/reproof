const Object = {
  freeze: (x: { a: number }) => ({ a: x.a + 1 }),
};

const TABLE = Object.freeze({ a: 1 });

export function readFrozen(): number {
  return TABLE.a;
}
