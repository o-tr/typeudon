import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value: number; constructor(value: number) { this.value = value; } }
@UdonBehaviour()
class ArrayLoopReturns extends TypeUdonBehaviour {
  Copy(source: Item[]): Item[] {
    const copied: Item[] = [];
    const alias = copied;
    for (let i = 0; i < source.length; i++) { const item = source[i]; if (item === undefined) throw new Error("missing element"); alias.push(item); }
    return copied;
  }
  Prefix(source: Item[]): Item[] {
    const copied = [new Item(0)];
    for (let i = 0; i < source.length; i += 1) { const item = source[i]; if (item === undefined) throw new Error("missing element"); copied.push(item); }
    return copied;
  }
  Empty(source: Item[]): Item[] {
    const copied: Item[] = [];
    for (let i = 0; i < source.length; i++) { const item = source[i]; if (item === undefined) throw new Error("missing element"); copied.push(item); }
    return copied;
  }
  Start(): void {
    const first = [new Item(2)];
    const copied = this.Copy(first);
    Debug.Log(copied[0] === first[0]);
    const head = copied[0];
    if (head === undefined) throw new Error("missing element");
    head.value = 7;
    Debug.Log(first[0]?.value ?? 0);
    Debug.Log(this.Copy([new Item(3), new Item(4)])[0]?.value ?? 0);
    const prefixed = this.Prefix(first);
    Debug.Log(prefixed[0]?.value ?? 0);
    Debug.Log(prefixed[1]?.value ?? 0);
    Debug.Log(prefixed.length);
    Debug.Log(this.Empty([]).length);
    Debug.Log(this.Empty([new Item(8)]).length);
  }
}
