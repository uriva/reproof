export function resolveNode(root: any, dottedPath: string): any {
  let current = root;
  if (dottedPath) {
    for (const part of dottedPath.split(/\./)) {
      if (!current) {
        break;
      }
      current = current[part];
    }
  }
  return current;
}
