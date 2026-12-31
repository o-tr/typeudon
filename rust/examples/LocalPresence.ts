import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value = 2; }
@UdonBehaviour()
class LocalPresence extends TypeUdonBehaviour {
  Mutate(item: Item): void { item.value += 1; }
  Check(item: Item | null | undefined): void {
    if (item !== undefined) {
      if (item !== null) { this.Mutate(item); Debug.Log(item.value); }
      else { Debug.Log("null"); }
    } else { Debug.Log("undefined"); }
    if (null != item) { Debug.Log(item.value); } else { Debug.Log("nullish"); }
    if (!item) { Debug.Log("absent"); } else { Debug.Log(item.value); }
  }
  Map(m: Map<string, Item> | undefined): void {
    if (m) {
      const item = m.get("x");
      if (undefined !== item) { Debug.Log(item.value); }
      const missing = m.get("missing");
      if (missing) { Debug.Log(missing.value); } else { Debug.Log("missing"); }
    } else { Debug.Log("no map"); }
  }
  Number(n: number | undefined): void {
    if (n) { Debug.Log(n + 1); } else { Debug.Log(n); }
    if (n !== undefined) { Debug.Log(n + 2); }
  }
  Text(s: string | null): void { if (s) { Debug.Log(s.length); } else { Debug.Log(s); } }
  Array(a: number[] | undefined): void { if (a !== undefined) { Debug.Log(a.length); Debug.Log(a[0]); } }
  Early(item: Item | undefined): number { if (!item) return -1; return item.value; }
  Conditional(item: Item | undefined): number { return item !== undefined ? item.value : -2; }
  Restore(m: Map<string, Item>): void {
    let item = m.get("x");
    if (item) {
      const saved = item;
      item = m.get("missing");
      Debug.Log(saved.value);
      if (item === undefined) Debug.Log("reset");
    }
  }
  Start() {
    const item = new Item();
    this.Check(item); this.Check(null); this.Check(undefined);
    const map = new Map<string, Item>(); map.set("x", item);
    this.Map(map); this.Map(undefined); this.Restore(map);
    Debug.Log(this.Early(item)); Debug.Log(this.Early(undefined));
    Debug.Log(this.Conditional(item)); Debug.Log(this.Conditional(undefined));
    this.Number(0); this.Number(2); this.Number(undefined); this.Number(0 / 0);
    this.Text(""); this.Text("ok"); this.Text(null);
    this.Array([7]); this.Array(undefined);
    let current: Item | undefined = map.get("x");
    if (current) {
      const current = map.get("missing");
      if (current) { Debug.Log(current.value); } else { Debug.Log("shadowed"); }
    }
    if (current) { this.Mutate(current); Debug.Log(current.value); }
  }
}
