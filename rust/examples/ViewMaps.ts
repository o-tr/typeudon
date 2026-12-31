import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface ItemView {
  value: number;
  label(): string;
  add(amount: number): void;
}
class Low implements ItemView {
  padding = 91;
  value = 1;
  label(): string { return "low"; }
  add(amount: number): void { this.value += amount; }
}
class High implements ItemView {
  value = 10;
  padding = 82;
  label(): string { return "high"; }
  add(amount: number): void { this.value += amount * 2; }
}
function retain(map: Map<string, ItemView>): Map<string, ItemView> { return map; }
class Registry {
  values: Map<string, ItemView> = new Map<string, ItemView>();
}
@UdonBehaviour()
class ViewMaps extends TypeUdonBehaviour {
  receiver(map: Map<string, ItemView>): Map<string, ItemView> { Debug.Log("receiver"); return map; }
  key(map: Map<string, ItemView>): string { Debug.Log("key"); map.set("during-key", new Low()); return "chosen"; }
  argument(map: Map<string, ItemView>): ItemView { Debug.Log("value"); map.set("during-value", new High()); return new Low(); }
  Start(): void {
    const low = new Low();
    const high = new High();
    const registry = new Registry();
    const map = retain(registry.values);
    map.set("low", low).set("high", high);
    Debug.Log(map.get("absent") === undefined);
    const found = map.get("low");
    if (found !== undefined) { found.add(4); Debug.Log(found.label()); }
    Debug.Log(low.value);
    Debug.Log(low.padding);
    Debug.Log(high.padding);
    const snapshot = Array.from(map.values());
    map.set("low", high);
    for (const saved of snapshot) { Debug.Log(saved.label()); saved.add(1); }
    Debug.Log(low.value);
    Debug.Log(high.value);
    map.delete("high");
    map.set("high", low);
    for (const current of Array.from(map.values())) Debug.Log(current.label());
    Debug.Log(this.receiver(map).set(this.key(map), this.argument(map)).size);
    for (const name of Array.from(map.keys())) Debug.Log(name);
    map.clear();
    Debug.Log(map.size);
    for (const saved of snapshot) Debug.Log(saved.value);
  }
}
