import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Item {
    score: number;
    constructor(score: number) { this.score = score; }
}
class Box {
    items: Item[] = [];
    drop(): void { this.items.pop(); }
    replace(items: Item[]): void { this.items = items; }
}
function sumAfterDrop(box: Box): number {
    let total = 0;
    for (let i = 0; i < box.items.length; i += 1) {
        box.drop();
        const item = box.items[i];
        if (item === undefined) throw new TypeError("missing element");
        total += item.score;
    }
    return total;
}
function sumAfterReplace(box: Box): number {
    let total = 0;
    for (let i = 0; i < box.items.length; i += 1) {
        box.replace([new Item(100)]);
        total += (box.items[i]?.score ?? 0);
    }
    return total;
}
function sumPlain(box: Box): number {
    let total = 0;
    for (let i = 0; i < box.items.length; i += 1) {
        total += (box.items[i]?.score ?? 0);
    }
    return total;
}
@UdonBehaviour()
class ElementDereferenceChecks extends TypeUdonBehaviour {
    Start() {
        const box = new Box();
        box.items.push(new Item(1));
        box.items.push(new Item(2));
        box.items.push(new Item(3));
        Debug.Log(sumPlain(box));
        try {
            Debug.Log(sumAfterDrop(box));
        } catch (error) {
            Debug.Log(error instanceof TypeError);
        }
        Debug.Log(box.items.length);
        try {
            Debug.Log(sumAfterReplace(box));
        } catch (error) {
            Debug.Log(error instanceof TypeError);
        }
        Debug.Log(box.items.length);
    }
}
