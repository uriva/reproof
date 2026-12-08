export function damageText(
  id: string,
  x: number,
  y: number,
  damage: number,
  color: string,
  fontSize: number,
  life: number,
): [string, string, number, number, string, number, number, number, number] {
  return [id, `-${damage}`, x, y, color, fontSize, life, life, -25];
}

export function damageTexts(
  makeId: (site: number) => string,
  argOf: (site: number) => [number, number, number, string, number, number],
): [string, string, number, number, string, number, number, number, number][] {
  const a0 = argOf(0);
  const a1 = argOf(1);
  const a2 = argOf(2);
  const a3 = argOf(3);
  const a4 = argOf(4);
  const a5 = argOf(5);
  const a6 = argOf(6);
  const a7 = argOf(7);
  const a8 = argOf(8);
  return [
    damageText(makeId(0), a0[0], a0[1], a0[2], a0[3], a0[4], a0[5]),
    damageText(makeId(1), a1[0], a1[1], a1[2], a1[3], a1[4], a1[5]),
    damageText(makeId(2), a2[0], a2[1], a2[2], a2[3], a2[4], a2[5]),
    damageText(makeId(3), a3[0], a3[1], a3[2], a3[3], a3[4], a3[5]),
    damageText(makeId(4), a4[0], a4[1], a4[2], a4[3], a4[4], a4[5]),
    damageText(makeId(5), a5[0], a5[1], a5[2], a5[3], a5[4], a5[5]),
    damageText(makeId(6), a6[0], a6[1], a6[2], a6[3], a6[4], a6[5]),
    damageText(makeId(7), a7[0], a7[1], a7[2], a7[3], a7[4], a7[5]),
    damageText(makeId(8), a8[0], a8[1], a8[2], a8[3], a8[4], a8[5]),
  ];
}
