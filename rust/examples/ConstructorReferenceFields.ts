import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item {
  value: number;
  constructor(value: number) { this.value = value; }
}
class Holder {
  private child: Item;
  constructor(child: Item) { this.child = child; }
  get item(): Item { return this.child; }
  replace(child: Item): Item { const old = this.child; this.child = child; return old; }
}
class Initialized {
  readonly child: Item = new Item(3);
  constructor() { Debug.Log(this.child.value); }
  get item(): Item { return this.child; }
}
@UdonBehaviour()
class ConstructorReferenceFields extends TypeUdonBehaviour {
  Start(): void {
    const item = new Item(7);
    const holder = new Holder(item);
    const other = new Holder(item);
    Debug.Log(holder.item === item);
    holder.item.value = 9;
    Debug.Log(item.value);
    Debug.Log(other.item.value);
    const previous = holder.replace(new Item(20));
    Debug.Log(previous === item);
    Debug.Log(holder.item.value);
    Debug.Log(other.item.value);
    Debug.Log(new Holder(new Item(42)).item.value);
    const initialized = new Initialized();
    Debug.Log(initialized.item.value);
    const second = new Initialized();
    Debug.Log(initialized.item === second.item);
  }
}
