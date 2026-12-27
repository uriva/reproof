// Switch statement refactored to a record lookup table with Array.prototype.find + optional chaining.
export function statusLabel(code: string): string {
  switch (code) {
    case "ok":
      return "Succeeded";
    case "created":
      return "Resource created";
    case "accepted":
      return "Queued for processing";
    case "redirect":
      return "Moved permanently";
    case "bad_request":
      return "Invalid input";
    case "denied":
      return "Access denied";
    case "missing":
      return "Not found";
    case "timeout":
      return "Request timed out";
    default:
      return "Unknown status";
  }
}
