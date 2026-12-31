import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value = 1; }
class Bucket {
  private items: Item[];
  constructor(items: Item[]) { this.items = items; }
  get values(): Item[] { return this.items; }
  head(): Item { const item = this.items[0]; if (item === undefined) throw new Error("missing element"); return item; }
  replace(items: Item[]): Item[] { const old = this.items; this.items = items; return old; }
}
class Initialized {
  items = [new Item(), new Item()];
  constructor() {}
  second(): Item { const item = this.items[1]; if (item === undefined) throw new Error("missing element"); return item; }
}
@UdonBehaviour()
class ConstructorArrayBounds extends TypeUdonBehaviour {
  Start(): void {
    const first = new Bucket([new Item()]);
    const second = new Bucket([new Item(), new Item()]);
    Debug.Log(first.head().value);
    Debug.Log(second.head().value);
    const alias = first.values;
    const head = alias[0];
      if (head === undefined) throw new Error("missing element");
      head.value = 7;
    Debug.Log(first.head().value);
    const old = first.replace([new Item(), new Item()]);
    Debug.Log(old === alias);
    Debug.Log(old[0]?.value ?? 0);
    Debug.Log(first.head().value);
    Debug.Log(first.values.length);
    Debug.Log(new Initialized().second().value);
  }
}
