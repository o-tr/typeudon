import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item {
    constructor(public value: number) {}
    add(value: number): void { this.value += value; }
}
class Box {
    constructor(private items: Item[]) {}
    get values(): Item[] { return this.items; }
    replace(items: Item[]): void { this.items = items; }
}
function copy(items: Item[]): Item[] {
    const result: Item[] = [];
    for (const item of items) result.push(item);
    return result;
}
@UdonBehaviour()
class ReferenceArrays extends TypeUdonBehaviour {
    Start(): void {
        const first = new Item(1);
        const items: Item[] = [first, new Item(2)];
        const alias = items;
        const box = new Box(items);
        const copied = copy(box.values);
        const separate = copy([new Item(50)]);
        for (const item of separate) Debug.Log(item.value === 50);
        first.add(10);
        for (const item of copied) Debug.Log(item.value === 11 || item.value === 2);
        items.push(new Item(3), new Item(4), new Item(5), new Item(6));
        Debug.Log(alias.length);
        const spread: Item[] = [new Item(0), ...box.values, first];
        Debug.Log(spread.length);
        for (const item of spread) item.add(1);
        Debug.Log(first.value === 13);
        const old = box.values;
        box.replace([new Item(20)]);
        Debug.Log(old === items);
        Debug.Log(box.values === items);
        for (const item of box.values) Debug.Log(item.value === 20);
        const pair: Item[] = [new Item(30), new Item(40)];
        pair[0] = first;
        Debug.Log(pair[0] === first);
        Debug.Log((pair[1]?.value ?? 0) === 40);
        Debug.Log(pair[0] !== pair[1]);
        const empty = new Array<Item>(0);
        empty.push(first);
        for (const item of empty) Debug.Log(item === first);
    }
}
