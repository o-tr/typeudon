import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class OpaqueUnknown extends TypeUdonBehaviour {
  held: unknown = 7;
  Echo(input: unknown): unknown { return input; }
  Store(input: unknown): unknown { this.held = input; return this.held; }
  Describe(input: unknown): void {
    Debug.Log(input === undefined);
    Debug.Log(input === null);
    Debug.Log(input != null);
  }
  Recur(depth: number, input: unknown): unknown {
    if (depth <= 0) return input;
    const saved = input;
    this.Recur(depth - 1, undefined);
    return saved;
  }
  Start(): void {
    this.Describe(this.held);
    this.Describe(this.Echo(0));
    this.Describe(this.Echo(false));
    this.Describe(this.Echo(""));
    this.Describe(this.Echo(null));
    this.Describe(this.Echo(undefined));
    let local: unknown = 1;
    const snapshot = this.Echo(local);
    local = null;
    this.Describe(snapshot);
    this.Describe(local);
    local = "changed";
    this.Describe(local);
    this.Describe(this.Store(undefined));
    this.Describe(this.Store(false));
    this.Describe(this.Store(null));
    this.Describe(this.Store("again"));
    const record: { value: unknown } = { value: undefined };
    record.value = "record";
    const saved = this.Echo(record.value);
    record.value = null;
    this.Describe(saved);
    this.Describe(record.value);
    record.value = undefined;
    this.Describe(record.value);
    const original = { count: 3 };
    this.Describe(this.Echo(original));
    const alias = original;
    alias.count = 9;
    Debug.Log(original.count);
    const elements = [1, 2];
    this.Describe(this.Echo(elements));
    this.Describe(this.Recur(2, "outer"));
    this.Describe(this.Recur(1, null));
    this.Describe(this.Recur(1, undefined));
    const specialized: unknown = 4;
    Debug.Log(specialized);
  }
}
