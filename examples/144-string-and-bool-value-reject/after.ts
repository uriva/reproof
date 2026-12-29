export function hasGroupPrefix(topic: string): boolean {
  return topic !== "" && topic.startsWith("group/");
}
