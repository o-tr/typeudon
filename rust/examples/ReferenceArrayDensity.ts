import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
interface Row { value: number; }
interface Reader { read(): number; }
class Item implements Reader {
  constructor(public value: number) {}
  read(): number { return this.value; }
}
class Store {
  rows: Row[] = [{ value: 3 }];
  items: Item[] = [new Item(5)];
  readers: Reader[] = [new Item(7)];
  nested: number[][] = [[11], [13]];
}
@UdonBehaviour()
class ReferenceArrayDensity extends TypeUdonBehaviour {
  Start(): void {
    const store = new Store();
    let rows: Row[] = [];
    rows = store.rows;
    for (const row of rows) row.value += 1;
    for (const row of store.rows) Debug.Log(row.value);
    rows = [];
    Debug.Log(rows.length);
    let items: Item[] = [];
    items = store.items;
    for (const item of items) Debug.Log(item.read());
    let readers: Reader[] = [];
    readers = store.readers;
    for (const reader of readers) Debug.Log(reader.read());
    let nested: number[][] = [];
    nested = store.nested;
    for (const child of nested) for (const value of child) Debug.Log(value);
  }
}
