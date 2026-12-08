const monthNamesEn: string[] = [
  "January", "February", "March", "April", "May", "June",
  "July", "August", "September", "October", "November", "December",
];

export function monthAcronyms(): string[] {
  return monthNamesEn.map((month) => month.slice(0, 2));
}
