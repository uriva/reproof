function lookupNested(root: any, dottedPath: string): any {
  let current = root;
  if (!dottedPath) {
    return current;
  }
  for (const part of dottedPath.split(".")) {
    if (!current) {
      break;
    }
    current = current[part];
  }
  return current;
}

export function resolveNode(root: any, dottedPath: string): any {
  return lookupNested(root, dottedPath);
}
