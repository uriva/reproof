function subtotal(quantity: number): number {
  return quantity * 3;
}

export function price(quantity: number): number {
  return subtotal(quantity) + 5;
}
