export const tokenArities = {
  a: 7,
  c: 6,
  h: 1,
  l: 2,
  m: 2,
  z: 0,
};

export const tokenAritiesByCode = new Uint8Array(128);

for (const [token, arity] of Object.entries(tokenArities)) {
  const code = token.charCodeAt(0);
  tokenAritiesByCode[code] = arity;
  tokenAritiesByCode[code - 32] = arity;
}

export function lookupArity(text: string, index: number): number {
  const code = text.charCodeAt(index);
  const count = tokenAritiesByCode[code];
  if (!count) {
    return 0;
  }
  return count;
}
