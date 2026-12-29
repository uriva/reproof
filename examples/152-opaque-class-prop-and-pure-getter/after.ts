import { ChannelWrapper, NOT_READY, requirePresent } from "./channel.js";

abstract class BaseAdapter {
  public abstract unwrap<T>(): T;
}

export class StreamAdapter extends BaseAdapter {
  private channel: ChannelWrapper | null = null;

  public unwrap<T>(): T {
    return requirePresent(this.channel, NOT_READY).rawHandle as T;
  }
}
