import { assertReady, CLIENT_NOT_READY } from "./shared-guard.js";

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
    return assertReady(this.channel, CLIENT_NOT_READY);
  }
}
