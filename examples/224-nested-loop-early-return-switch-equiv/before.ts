export function trimBalancedTail(text: string, count: number): string | undefined {
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    switch (text[i]) {
      case "(":
      case "[": {
        depth++;
        break;
      }
      case ")":
      case "]": {
        if (depth > 0) {
          depth--;
          break;
        }
        let rest = text.slice(i + 1);
        for (let left = count - 1; left > 0; left--) {
          rest = rest.trimStart();
          if (!rest.startsWith(")")) {
            return;
          }
          rest = rest.slice(1);
        }
        return rest;
      }
      case ",": {
        if (depth === 0) {
          return;
        }
        break;
      }
      case "/": {
        return;
      }
    }
  }
}
