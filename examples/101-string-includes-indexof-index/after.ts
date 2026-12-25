export const classifyInput = (text: string, marker: string): string => {
  if (!text.includes(marker)) {
    return "missing";
  }
  const first = text.indexOf(marker);
  const hasSecond = text.indexOf(marker, first + 1) >= 0;
  const lead = text[0];
  if (lead === undefined || lead === "") {
    return "empty";
  }
  if (lead === "/") {
    return hasSecond ? "rooted-multi" : "rooted-single";
  }
  return hasSecond ? "multi" : "single";
};
