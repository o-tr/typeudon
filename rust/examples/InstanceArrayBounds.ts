import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { constructor(public readonly n: number) {} }
class Box {
  private values: Item[];
  constructor(values: readonly Item[] = [], copied: boolean = false) {
    this.values = copied ? [...values] : Box.copy(values);
  }
  static copy(values: readonly Item[]): Item[] {
    const result = [...values];
    for (let i = 0; i < result.length; i += 1) { const item = result[i]; if (item === undefined) throw new Error("missing element"); result[i] = item; }
    return result;
  }
  get items(): readonly Item[] { return this.values; }
  clone(): Box { return new Box([...this.values], true); }
  add(item: Item): Box {
    let at = 0;
    while (at < this.values.length) { at += 1; }
    this.values.splice(at, 0, item);
    return this;
  }
}
@UdonBehaviour()
export class InstanceArrayBounds extends TypeUdonBehaviour {
  Start(): void {
    const first = new Box([new Item(5), new Item(9)]);
    Debug.Log(first.items[0]?.n ?? 0);
    const second = first.clone();
    second.add(new Item(17));
    Debug.Log(second.items[2]?.n ?? 0);
    Debug.Log(first.items.length);
    const empty = new Box();
    Debug.Log(empty.items.length);
    const alias = second;
    alias.add(new Item(23));
    Debug.Log(second.items[3]?.n ?? 0);
  }
}
