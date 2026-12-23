export class SlugPolicy {
  isAllowed(slug: string): boolean {
    if (slug.length === 0) return false;
    return slug !== "admin";
  }
}
