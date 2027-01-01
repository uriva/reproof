class AppError extends Error {
  constructor(msg: string) {
    super(msg);
    this.name = "AppError";
  }
}

class ValidationError extends AppError {
  constructor(field: string) {
    super(`invalid:${field}`);
    this.name = "ValidationError";
  }
}

function validate(raw: string): string {
  if (raw.length === 0) throw new ValidationError("empty");
  if (raw === "bad") throw new AppError("rejected");
  return raw;
}

export function classifyInput(raw: string): string {
  try {
    return validate(raw);
  } catch (e) {
    if (e instanceof ValidationError) {
      return `${e.name}:${e.message}`;
    }
    if (e instanceof AppError) {
      return `app:${e.message}`;
    }
    return "other";
  }
}
