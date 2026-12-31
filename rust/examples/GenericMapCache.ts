import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
function defaultLabel(): string { Debug.Log("default"); return "created"; }
class Store<T> {
  private cache: Map<string, T>;
  constructor(label: string = defaultLabel()) {
    Debug.Log(label);
    this.cache = new Map<string, T>();
  }
  put(key: string, value: T): void { this.cache.set(key, value); }
  get(key: string): T | undefined { return this.cache.get(key); }
}
type Text = string;
@UdonBehaviour()
class GenericMapCache extends TypeUdonBehaviour {
  read(store: Store<Text>): void {
    const value = store.get("x");
    if (value !== undefined) Debug.Log(value);
  }
  Start(): void {
    const text = new Store<string>();
    const alias: Store<Text> = text;
    alias.put("x", "first");
    Debug.Log(alias === text);
    this.read(text);
    const other = new Store<string>("second");
    other.put("x", "other");
    this.read(other);
    Debug.Log(text === other);
    const numbers = new Store<number>("number");
    numbers.put("x", 17);
    const number = numbers.get("x");
    if (number !== undefined) Debug.Log(number);
    const missing = text.get("missing");
    Debug.Log(missing === undefined);
    this.read(alias);
  }
}
