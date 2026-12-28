type ChannelHandle = any;

abstract class BaseAdapter<E> {
  protected abstract channel: ChannelHandle | null;
  public abstract emit(event: E): void;
  public abstract unwrap<T>(): T;
}

export class WorkerAdapter<E> extends BaseAdapter<E> {
  protected channel: ChannelHandle | null = null;

  public emit(_event: E): void {
    // unrelated method using class type param E
  }

  public unwrap<T>(): T {
    if (!this.channel) {
      throw new Error("Client not initialized.");
    }
    return this.channel as T;
  }
}
