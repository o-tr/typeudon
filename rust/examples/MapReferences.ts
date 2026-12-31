import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Empty {}
class Link {
  links = new Map<string, Link>();
  Remember(): void { this.links.set("self", this); }
}
class Item { value = 1; Add(n: number): number { this.value += n; return this.value; } }
interface Entry { value: number; }
class Registry {
  items: Map<string, Item> = new Map<string, Item>();
  Put(key: string, item: Item): void { this.items.set(key, item); }
  Get(key: string): Item | undefined { return this.items.get(key); }
}
@UdonBehaviour()
class MapReferences extends TypeUdonBehaviour {
  Read(m: Map<string, Item>, key: string): Item | undefined { return m.get(key); }
  Start() {
    const empty = new Map<string, Empty>(); const one = new Empty(); const two = new Empty();
    empty.set("one", one); Debug.Log(empty.get("one") === one); Debug.Log(empty.get("one") === two);
    const link = new Link(); link.Remember(); Debug.Log(link.links.get("self") === link);
    const m = new Map<string, Item>();
    const a = new Item(); const b = new Item();
    m.set("a", a); m.set("b", b);
    Debug.Log(this.Read(m, "a") === a); Debug.Log(this.Read(m, "a") === b);
    Debug.Log(this.Read(m, "missing") === undefined);
    const found = this.Read(m, "a") ?? new Item();
    Debug.Log(found.Add(4)); Debug.Log(a.value); Debug.Log(b.value);
    m.set("a", b); Debug.Log(found === a);
    Debug.Log(this.Read(m, "a") === b); Debug.Log(found.value);
    m.clear(); Debug.Log(this.Read(m, "a") === undefined); Debug.Log(found.value);
    const registry = new Registry(); registry.Put("shared", a);
    const fromField = registry.Get("shared") ?? new Item();
    fromField.value = 9; Debug.Log(a.value);
    const records = new Map<string, Entry>();
    const record: Entry = { value: 2 }; records.set("key", record);
    const same: Entry = records.get("key") ?? { value: 0 };
    same.value = 7; Debug.Log(record.value); Debug.Log(same === record);
    Debug.Log(records.delete("key")); Debug.Log(records.get("key") === undefined);
    const literal = new Map<string, {n:number}>(); literal.set("a", {n:1});
    Debug.Log((literal.get("a") ?? {n:0}).n);
  }
}
