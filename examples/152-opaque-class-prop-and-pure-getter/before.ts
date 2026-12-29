import { ChannelWrapper } from "./channel.js";

abstract class BaseAdapter {
  public abstract unwrap<T>(): T;
}

export class StreamAdapter extends BaseAdapter {
  private channel: ChannelWrapper | null = null;

  public unwrap<T>(): T {
    if (!this.channel) {
      throw new Error("channel not initialized");
    }
    return this.channel.rawHandle as T;
  }
}
