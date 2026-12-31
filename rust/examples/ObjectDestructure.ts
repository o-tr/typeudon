import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item { value = 5; }
interface Values {
  n: number | undefined;
  nullable: number | null;
  item: Item;
  array: number[];
  map: Map<string, number>;
}
interface Pair { first: number | undefined; second: number; }
@UdonBehaviour()
class ObjectDestructure extends TypeUdonBehaviour {
  Default(): number { Debug.Log("default"); return 7; }
  Source(pair: Pair): Pair { Debug.Log("source"); return pair; }
  Change(pair: Pair): number {
    Debug.Log("change"); pair.first = 5; pair.second = 44; return 33;
  }
  Mark(value: number): number { Debug.Log(value); return value; }
  Check(values: Values): void {
    const undefined = 99;
    const { n = this.Default(), nullable = this.Default(), item: alias, array, map } = values;
    Debug.Log(n + 1);
    Debug.Log(nullable ?? 20);
    Debug.Log(undefined);
    alias.value += 1;
    Debug.Log(values.item.value);
    array.push(9);
    Debug.Log(values.array.length);
    map.set("saved", n);
    Debug.Log(values.map.get("saved") ?? 0);
    let { n: mutable = 2 } = values;
    mutable += 3;
    Debug.Log(mutable);
  }
  Start(): void {
    const item = new Item();
    const values: Values = { n: void 0, nullable: null, item, array: [], map: new Map<string, number>() };
    this.Check(values);
    values.n = 0;
    values.nullable = 0;
    this.Check(values);
    const pair: Pair = { first: void 0, second: 1 };
    const head = this.Mark(1), { first: one = this.Change(pair), first: again = 99, second: two } = this.Source(pair), tail = this.Mark(2);
    Debug.Log(head + tail);
    Debug.Log(one);
    Debug.Log(again);
    Debug.Log(two);
    const { text = "fallback", flag = true } = { text: "", flag: false };
    Debug.Log(text);
    Debug.Log(flag);
    const { n } = { n: 9 };
    { const { n } = { n: 8 }; Debug.Log(n); }
    Debug.Log(n);
    for (let { n: cursor } = { n: 1 }; cursor < 3; cursor++) Debug.Log(cursor);
  }
}
