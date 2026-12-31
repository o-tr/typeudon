import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item {
  value = 1;
}
class Registry {
  items = new Map<string, Item>();
  all(): Item[] { return Array.from(this.items.values()); }
}
@UdonBehaviour()
class MapArrays extends TypeUdonBehaviour {
  Numbers(map: Map<number, number>): void {
    for (const key of Array.from(map.keys())) {
      Debug.Log(key);
      if (key === 0) Debug.Log(1 / key);
    }
    for (const value of Array.from(map.values())) Debug.Log(value);
  }
  Words(map: Map<string, number>): string[] {
    return Array.from(map.keys());
  }
  Once(map: Map<string, number>): Map<string, number> {
    Debug.Log("receiver");
    map.set("last", 5);
    return map;
  }
  Start(): void {
    const empty = new Map<string, number>();
    Debug.Log(Array.from(empty.keys()).length);
    Debug.Log(Array.from(empty.values()).length);
    const words = new Map<string, number>();
    words.set("a", 1).set("b", 2).set("c", 3);
    words.set("b", 20);
    const before = Array.from(words.values());
    words.delete("a");
    words.set("a", 4);
    for (const key of this.Words(words)) Debug.Log(key);
    for (const value of Array.from(words.values())) Debug.Log(value);
    words.delete("missing");
    for (const key of Array.from(this.Once(words).keys())) Debug.Log(key);
    words.clear();
    Debug.Log(Array.from(words.keys()).length);
    words.set("z", 9);
    for (const key of this.Words(words)) Debug.Log(key);
    for (const value of before) Debug.Log(value);
    const numbers = new Map<number, number>();
    const negativeZero = -0;
    const nan = 0 / 0;
    numbers.set(negativeZero, 1).set(0, 2).set(nan, 3).set(nan, 4).set(2, 5);
    Debug.Log(1 / negativeZero);
    this.Numbers(numbers);
    Debug.Log(numbers.delete(nan));
    numbers.set(nan, 6);
    Debug.Log(numbers.delete(0));
    numbers.set(-0, 7);
    this.Numbers(numbers);
    const booleans = new Map<boolean, string>();
    booleans.set(false, "no").set(true, "yes").set(false, "updated");
    for (const key of Array.from(booleans.keys())) Debug.Log(key);
    for (const value of Array.from(booleans.values())) Debug.Log(value);
    const registry = new Registry();
    const item = new Item();
    registry.items.set("item", item);
    const saved = registry.all();
    for (const same of saved) { Debug.Log(same === item); same.value = 8; }
    Debug.Log(item.value);
    registry.items.clear();
    Debug.Log(registry.all().length);
    for (const same of saved) Debug.Log(same.value);
    const separate = new Registry();
    separate.items.set("new", new Item());
    Debug.Log(registry.all().length);
    for (const same of separate.all()) Debug.Log(same.value);
  }
}
