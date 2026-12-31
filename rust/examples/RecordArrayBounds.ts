import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value = 1; }
interface Group { items: Item[]; }
interface Sparse { items: number[]; }
@UdonBehaviour()
class RecordArrayBounds extends TypeUdonBehaviour {
  Read(group: Group): number { return group.items[0]?.value ?? 0; }
  Replace(group: Group): void { group.items = [new Item(), new Item()]; }
  Start(): void {
    const first: Group = { items: [new Item()] };
    const second: Group = { items: [new Item(), new Item()] };
    Debug.Log(this.Read(first));
    Debug.Log(this.Read(second));
    const alias = first;
    this.Replace(alias);
    const head = alias.items[0];
    if (head === undefined) throw new Error("missing element");
    head.value = 7;
    Debug.Log(this.Read(first));
    Debug.Log(first.items.length);
    const nested: Group[] = [{ items: [new Item()] }];
    Debug.Log(nested[0]?.items[0]?.value ?? 0);
    const sparse: Sparse = { items: new Array<number>(1) };
    sparse.items.push(3);
    Debug.Log(sparse.items[0]);
    Debug.Log(sparse.items[1]);
  }
}
