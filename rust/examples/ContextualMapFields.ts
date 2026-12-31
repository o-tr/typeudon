import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Cache {
  numbers: Map<string, number> = new Map();
  values: Map<string, unknown>;
  constructor() { this.values = new Map(); }
  ResetNumbers(): void { this.numbers = new Map(); }
  Reset(): void { this.values = new Map(); }
}
@UdonBehaviour()
class ContextualMapFields extends TypeUdonBehaviour {
  cache = new Cache();
  Start(): void {
    this.cache.numbers.set("first", 7);
    Debug.Log(this.cache.numbers.get("first") ?? -1);
    this.cache.ResetNumbers();
    Debug.Log(this.cache.numbers.has("first"));
    this.cache.values.set("saved", "text");
    const alias = this.cache.values;
    this.cache.Reset();
    Debug.Log(this.cache.values.has("saved"));
    Debug.Log(alias.has("saved"));
    const saved = alias.get("saved");
    if (typeof saved === "string") Debug.Log(saved);
  }
}
