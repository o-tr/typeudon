import { Debug } from "@ootr/typeudon/stubs/UnityTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

class Item {
  constructor(public readonly value: number) {}
}
class Box {
  private readonly item?: Item;
  private cache?: string;
  constructor(item?: Item) { this.item = item; }
  read(): number { return this.item === undefined ? -1 : this.item.value; }
  remember(): string { this.cache = "cached"; return this.cache; }
}
class Option {
  constructor(public readonly kind?: "small" | "large") {}
  read(): string { return this.kind ?? "absent"; }
}
class List {
  constructor(public readonly items: readonly Item[] = []) {}
  count(): number { return this.items.length; }
}
function read(item: Item = new Item(12)): number { return item.value; }
@UdonBehaviour()
export class OptionalConstructorFields extends TypeUdonBehaviour {
  Start(): void {
    Debug.Log(new Box().read());
    Debug.Log(new Box(new Item(9)).read());
    Debug.Log(new Box().remember());
    Debug.Log(new Option().read());
    Debug.Log(new Option("large").read());
    Debug.Log(new Option(undefined).read());
    Debug.Log(new List().count());
    Debug.Log(new List([new Item(4)]).count());
    Debug.Log(read());
    Debug.Log(read(new Item(23)));
  }
}
