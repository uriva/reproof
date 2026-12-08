// Hermetic kernel for the floating damage-text extraction in majesty-game
// Combat.ts (handleProjectileImpact). Nine sites push a FloatingText with
// the same field shape: a fresh id (`ft_${Date.now()}_${Math.random()}`),
// text `-${damage}`, x, y, color, fontSize, life, maxLife = life, vy = -25.
// The diff replaces each inline push with a call to one shared helper,
// addDamageText(floatingTexts, x, y, damage, color, fontSize, life), whose
// body is that same object literal (id expression included, evaluated once
// per call at the same point in the site's sequence as the inline push).
//
// Modelled here as tuples [id, text, x, y, color, fontSize, life, maxLife, vy]:
// - Id generation is universally quantified (makeId, tagged by site): the
//   real expression moves into the helper unchanged.
// - Each site's arguments (x, y, damage, color, fontSize, life) come from
//   the universally quantified argOf(site). In the target diff each call
//   passes the expressions originally written at that site, verbatim:
//   monster AoE (m.x, m.y-15, actualDamage, '#f97316', 13, 0.9);
//   single monster (targetMonster.x, targetMonster.y-12, actualDamage,
//   holy_bolt ? '#fde047' : '#ffffff', 12, 0.8); lair (p.currentX,
//   p.currentY-12, dmg, '#fbbf24', 12, 0.8); dragon heroes (h.x, h.y-15,
//   actualDamage, '#ef4444', 14, 1.0); dragon buildings (p.currentX,
//   p.currentY-12, dmg, '#f97316', 14, 0.9);
//   hero (targetHero.x, targetHero.y-12, actualDamage, '#ef4444', 12, 0.8);
//   building (p.currentX, p.currentY-12, dmg, '#f97316', 13, 0.9);
//   tax collector and peasant (t.x, t.y-12, dmg, '#f87171', 12, 0.8).
// - Numbers are modelled as Int (life as an opaque component; the real
//   0.9/0.8/1.0 literals pass through unchanged at each site) and the
//   push onto the shared array is modelled by returning the list of texts
//   in call order. Damage computation, targeting and control flow around
//   each site are outside this kernel and unchanged by the diff.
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
    [makeId(0), `-${a0[2]}`, a0[0], a0[1], a0[3], a0[4], a0[5], a0[5], -25],
    [makeId(1), `-${a1[2]}`, a1[0], a1[1], a1[3], a1[4], a1[5], a1[5], -25],
    [makeId(2), `-${a2[2]}`, a2[0], a2[1], a2[3], a2[4], a2[5], a2[5], -25],
    [makeId(3), `-${a3[2]}`, a3[0], a3[1], a3[3], a3[4], a3[5], a3[5], -25],
    [makeId(4), `-${a4[2]}`, a4[0], a4[1], a4[3], a4[4], a4[5], a4[5], -25],
    [makeId(5), `-${a5[2]}`, a5[0], a5[1], a5[3], a5[4], a5[5], a5[5], -25],
    [makeId(6), `-${a6[2]}`, a6[0], a6[1], a6[3], a6[4], a6[5], a6[5], -25],
    [makeId(7), `-${a7[2]}`, a7[0], a7[1], a7[3], a7[4], a7[5], a7[5], -25],
    [makeId(8), `-${a8[2]}`, a8[0], a8[1], a8[3], a8[4], a8[5], a8[5], -25],
  ];
}
