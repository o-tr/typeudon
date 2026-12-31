import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value = 1; }
interface Row { n: number | undefined; value: number; item: Item; }
@UdonBehaviour()
class ArraySlice extends TypeUdonBehaviour {
  View(array: number[], start?: number, end?: number): void {
    const copy = array.slice(start, end);
    Debug.Log(copy.length);
    for (const value of copy) Debug.Log(value);
    Debug.Log(copy === array);
  }
  Text(start?: number, end?: number): void { Debug.Log("abcdef".slice(start, end)); }
  Receiver(array: number[]): number[] { Debug.Log("receiver"); return array; }
  Begin(array: number[]): number { Debug.Log("begin"); array.push(9); return -2; }
  End(array: number[]): number { Debug.Log("end"); array.pop(); return 99; }
  Grow(rows: Row[]): number {
    Debug.Log("default");
    if (rows.length === 1) rows.push({ n: 7, value: 2, item: new Item() });
    return 3;
  }
  Start(): void {
    const array = [1, 2, 3, 4];
    this.View(array);
    this.View(array, 1, 3);
    this.View(array, -3, -1);
    this.View(array, 1.9, 3.9);
    this.View(array, -99, 99);
    this.View(array, 3, 1);
    this.View(array, 0 / 0, 1 / 0);
    this.View(array, -1 / 0, -1 / 0);
    this.View(array, 1 / 0);
    this.View(array, undefined, 2);
    this.View(array, 0, undefined);
    this.View(array, -0, 0 / 0);
    this.View([]);
    const sparse: number[] = new Array(4);
    sparse[1] = 8;
    this.View(sparse);
    this.View(sparse, 1, 3);
    const saved = array.slice(1);
    array.pop();
    saved.push(5);
    this.View(saved);
    this.View(array);
    for (const value of this.Receiver(array).slice(this.Begin(array), this.End(array))) Debug.Log(value);
    this.Text(); this.Text(1, undefined); this.Text(-2); this.Text(0 / 0, 1 / 0); this.Text(undefined, 2);
    const _item = 77, _destructure = 88, _property = 99;
    const rows: Row[] = [{ n: undefined, value: 1, item: new Item() }];
    for (const { n = this.Grow(rows), value, item: alias } of rows) {
      Debug.Log(n); Debug.Log(value);
      alias.value += n;
      if (value === 1) continue;
      { const value = 9; Debug.Log(value); }
      break;
    }
    const copied = rows.slice(-2);
    Debug.Log(copied === rows);
    for (const { value } of copied) Debug.Log(value);
    for (let { n = 1, item } of copied) { n += 1; Debug.Log(n); item.value += 1; }
    for (const { item } of rows) Debug.Log(item.value);
    for (const { value } of copied) {
      for (const { value } of copied) Debug.Log(value);
      Debug.Log(value);
    }
    Debug.Log(_item); Debug.Log(_destructure);
    for (const { n = _property } of copied) Debug.Log(n);
    const empty: Row[] = [];
    for (const { n = this.Grow(rows) } of empty) Debug.Log(n);
  }
}
