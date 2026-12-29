export function stripGroupPrefix(topic: string): string {
  if (topic === "") {
    return topic;
  }
  if (topic.startsWith("group/")) {
    return topic.split("/").slice(2).join("/");
  }
  return topic;
}
