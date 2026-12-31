import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class MapUnknown extends TypeUdonBehaviour {
  Read(entries: Map<string, unknown>, key: string): unknown { return entries.get(key); }
  Observe(value: unknown): void {
    Debug.Log(value === undefined);
    Debug.Log(value === null);
    Debug.Log(value != null);
  }
  Key(entries: Map<string, unknown>): string {
    Debug.Log("key");
    entries.set("side", null);
    return "ordered";
  }
  Value(entries: Map<string, unknown>): unknown {
    Debug.Log("value");
    return entries.get("side");
  }
  Start(): void {
    const entries = new Map<string, unknown>();
    Debug.Log(entries.has("empty"));
    this.Observe(this.Read(entries, "empty"));
    entries.set("empty", undefined);
    Debug.Log(entries.has("empty"));
    this.Observe(this.Read(entries, "empty"));
    entries.set("nil", null);
    Debug.Log(entries.has("nil"));
    this.Observe(this.Read(entries, "nil"));
    entries.set("zero", 0).set("false", false).set("text", "");
    this.Observe(this.Read(entries, "zero"));
    this.Observe(this.Read(entries, "false"));
    this.Observe(this.Read(entries, "text"));
    const saved = this.Read(entries, "nil");
    entries.set("nil", "changed");
    this.Observe(saved);
    this.Observe(this.Read(entries, "nil"));
    entries.set("copied", this.Read(entries, "nil"));
    this.Observe(this.Read(entries, "copied"));
    Debug.Log(entries.keys().next().value ?? "none");
    entries.delete("empty");
    entries.set("empty", undefined);
    Debug.Log(entries.keys().next().value ?? "none");
    for (const key of Array.from(entries.keys())) Debug.Log(key);
    const original = { count: 1 };
    const array = [2, 3];
    entries.set("object", original);
    entries.set("array", array);
    this.Observe(this.Read(entries, "object"));
    this.Observe(this.Read(entries, "array"));
    entries.set(this.Key(entries), this.Value(entries));
    this.Observe(this.Read(entries, "ordered"));
    const beforeClear = this.Read(entries, "zero");
    entries.clear();
    Debug.Log(entries.size);
    Debug.Log(entries.has("empty"));
    this.Observe(beforeClear);
    this.Observe(this.Read(entries, "zero"));
    Debug.Log(entries.keys().next().value === undefined);
    entries.set("first", false);
    Debug.Log(entries.delete("first"));
    Debug.Log(entries.delete("first"));
    this.Observe(this.Read(entries, "first"));
  }
}
