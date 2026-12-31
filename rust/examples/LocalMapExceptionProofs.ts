import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function createStorage(): Map<string, string> {
  Debug.Log("field");
  return new Map<string, string>();
}
function defaultLimit(): number {
  Debug.Log("default");
  return 2;
}
class Store {
  private data = createStorage();
  private limit: number;
  constructor(limit = defaultLimit()) {
    if (limit <= 0) throw new Error("invalid limit");
    this.limit = limit;
  }
  put(key: string, value: string): void {
    if (this.data.has(key)) this.data.delete(key);
    this.data.set(key, value);
    if (this.data.size > this.limit) {
      const oldest = this.data.keys().next().value;
      if (oldest !== undefined) this.data.delete(oldest);
    }
  }
  read(key: string): string {
    const value = this.data.get(key);
    if (value === undefined) throw new Error("missing");
    this.data.delete(key);
    this.data.set(key, value);
    return value;
  }
  clear(): void { this.data.clear(); }
}
@UdonBehaviour()
class LocalMapExceptionProofs extends TypeUdonBehaviour {
  Start(): void {
    const first = new Store();
    const alias = first;
    first.put("a", "old");
    alias.put("a", "new");
    first.put("b", "second");
    Debug.Log(alias.read("a"));
    first.put("c", "third");
    Debug.Log(first.read("a"));
    Debug.Log(first.read("c"));
    alias.clear();
    first.put("a", "after-clear");
    Debug.Log(first.read("a"));
    let other = new Store(1);
    other.put("x", "independent");
    Debug.Log(other.read("x"));
    other = first;
    Debug.Log(other.read("a"));
  }
}
