export const isAllowed = (slug: string): boolean =>
  slug.length !== 0 && slug !== "admin";
