import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
type Item = { count: number };
@UdonBehaviour()
class MapValuesLoop extends TypeUdonBehaviour {
  receiver(map: Map<string, Item>): Map<string, Item> { Debug.Log("receiver"); map.set("c", { count: 3 }); return map; }
  observe(item: Item): void { item.count += 10; Debug.Log(item.count); }
  Start(): void {
    const first: Item = { count: 1 };
    const second: Item = { count: 2 };
    let map = new Map<string, Item>();
    map.set("a", first);
    map.set("b", second);
    const alias = map;
    const replacement = new Map<string, Item>();
    replacement.set("c", { count: 99 });
    for (const item of this.receiver(map).values()) {
      Debug.Log(item === first);
      this.observe(item);
      map = replacement;
    }
    Debug.Log(first.count);
    Debug.Log(second.count);
    Debug.Log(map.size);
    for (const item of alias.values()) { Debug.Log(item.count); break; }
    for (const item of alias.values()) { if (item === first) continue; Debug.Log(item.count); }
  }
}
