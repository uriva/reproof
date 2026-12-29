export function stripGroupPrefix(topic: string): string {
  return topic && topic.startsWith("group/")
    ? topic.split("/").slice(2).join("/")
    : topic;
}
